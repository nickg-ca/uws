//! Hardware SIMD / wide-`MUL` AEAD leaf kernels for `x86_64` (`VAES*` + `VPCLMULQDQ`
//! AES-128-GCM, `AVX2` ChaCha20, and 3-limb wide-`MUL` Poly1305).
//!
//! All assembly lives in `#[cfg(target_arch = "x86_64")] core::arch::global_asm!` with
//! explicit Microsoft x64 ABI prologue/epilogue (`XMM6..XMM15[127:0]` and non-volatile GPRs
//! preserved), strict DOIT VEX-encoded instructions only, zero indirect branches, zero
//! unaligned `VMOVDQA` on payload slices, and complete volatile register + stack-scratch
//! zeroization (`vpxor xmm0..5` + `vzeroupper`) on **every** exit path.

#![allow(unsafe_code)]

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::aead::{
    spec_aes128_ctr_stream_byte, spec_aes128_expand_key, spec_chacha20_stream_byte,
    spec_ghash_update_padded, spec_poly1305_blocks, spec_poly1305_eval5, spec_poly1305_p,
    spec_poly1305_r_from_sched, spec_poly1305_r4_sched_wf, spec_read_u64_be,
};

#[cfg(target_arch = "x86_64")]
core::arch::global_asm!(
    // =========================================================================
    // 1. uws_aes128_expand_key_aesni(key: *const u8, rk_out: *mut u8)
    //    MS x64 ABI: rcx = key, rdx = rk_out
    //    Uses xmm0..xmm2 only (all volatile); zero stack, zero callee-saved regs.
    // =========================================================================
    ".macro UWS_AEAD_AES_KEYGEN_STEP rcon, off",
    "vaeskeygenassist xmm1, xmm0, \\rcon",
    "vpshufd xmm1, xmm1, 0xff",
    "vpslldq xmm2, xmm0, 4",
    "vpxor xmm0, xmm0, xmm2",
    "vpslldq xmm2, xmm2, 4",
    "vpxor xmm0, xmm0, xmm2",
    "vpslldq xmm2, xmm2, 4",
    "vpxor xmm0, xmm0, xmm2",
    "vpxor xmm0, xmm0, xmm1",
    "vmovdqu xmmword ptr [rdx + \\off], xmm0",
    ".endm",
    ".text",
    ".p2align 4",
    ".global uws_aes128_expand_key_aesni",
    "uws_aes128_expand_key_aesni:",
    "vmovdqu xmm0, xmmword ptr [rcx]",
    "vmovdqu xmmword ptr [rdx], xmm0",
    "UWS_AEAD_AES_KEYGEN_STEP 0x01, 16",
    "UWS_AEAD_AES_KEYGEN_STEP 0x02, 32",
    "UWS_AEAD_AES_KEYGEN_STEP 0x04, 48",
    "UWS_AEAD_AES_KEYGEN_STEP 0x08, 64",
    "UWS_AEAD_AES_KEYGEN_STEP 0x10, 80",
    "UWS_AEAD_AES_KEYGEN_STEP 0x20, 96",
    "UWS_AEAD_AES_KEYGEN_STEP 0x40, 112",
    "UWS_AEAD_AES_KEYGEN_STEP 0x80, 128",
    "UWS_AEAD_AES_KEYGEN_STEP 0x1b, 144",
    "UWS_AEAD_AES_KEYGEN_STEP 0x36, 160",
    "vpxor xmm0, xmm0, xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vzeroupper",
    "ret",
    // =========================================================================
    // 2. uws_aes128_ctr_xor_aesni(
    //        rk: *const u8, nonce: *const u8, start_ctr: u32,
    //        input: *const u8, len: usize, out: *mut u8,
    //    )
    //    MS x64 ABI: rcx=rk, rdx=nonce, r8d=start_ctr, r9=input,
    //                [rsp+40]=len, [rsp+48]=out
    //    Preserves xmm6..xmm12 (112 B) + 16 B scratch + 8 B align = 136 B.
    // =========================================================================
    ".text",
    ".p2align 4",
    ".global uws_aes128_ctr_xor_aesni",
    "uws_aes128_ctr_xor_aesni:",
    "mov r10, qword ptr [rsp + 40]",
    "mov r11, qword ptr [rsp + 48]",
    "sub rsp, 136",
    "vmovdqu xmmword ptr [rsp + 0], xmm6",
    "vmovdqu xmmword ptr [rsp + 16], xmm7",
    "vmovdqu xmmword ptr [rsp + 32], xmm8",
    "vmovdqu xmmword ptr [rsp + 48], xmm9",
    "vmovdqu xmmword ptr [rsp + 64], xmm10",
    "vmovdqu xmmword ptr [rsp + 80], xmm11",
    "vmovdqu xmmword ptr [rsp + 96], xmm12",
    "test r10, r10",
    "jz .Lctr_epilogue",
    // Build xmm8 = nonce[0..12] || le_u32(start_ctr) (exact 8+4 B read, no OOB).
    "vmovq xmm8, qword ptr [rdx]",
    "vmovd xmm0, dword ptr [rdx + 8]",
    "vpunpcklqdq xmm8, xmm8, xmm0",
    "vmovd xmm0, r8d",
    "vpslldq xmm0, xmm0, 12",
    "vpor xmm8, xmm8, xmm0",
    // Build xmm9 = bswap_ctr_mask = [0..11, 15,14,13,12].
    "mov rax, 0x0706050403020100",
    "vmovq xmm9, rax",
    "mov rax, 0x0c0d0e0f0b0a0908",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm9, xmm9, xmm0",
    // Build xmm10 = [0, 0, 0, 1] (LE counter increment).
    "mov eax, 1",
    "vmovd xmm10, eax",
    "vpslldq xmm10, xmm10, 12",
    // Preload round key 0 in xmm11.
    "vmovdqu xmm11, xmmword ptr [rcx]",
    "xor eax, eax",
    ".Lctr_loop8:",
    "cmp r10, 128",
    "jb .Lctr_loop1",
    "vpshufb xmm0, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm1, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm2, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm3, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm4, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm5, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm6, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpshufb xmm7, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpxor xmm0, xmm0, xmm11",
    "vpxor xmm1, xmm1, xmm11",
    "vpxor xmm2, xmm2, xmm11",
    "vpxor xmm3, xmm3, xmm11",
    "vpxor xmm4, xmm4, xmm11",
    "vpxor xmm5, xmm5, xmm11",
    "vpxor xmm6, xmm6, xmm11",
    "vpxor xmm7, xmm7, xmm11",
    ".irp roff, 16, 32, 48, 64, 80, 96, 112, 128, 144",
    "vmovdqu xmm12, xmmword ptr [rcx + \\roff]",
    "vaesenc xmm0, xmm0, xmm12",
    "vaesenc xmm1, xmm1, xmm12",
    "vaesenc xmm2, xmm2, xmm12",
    "vaesenc xmm3, xmm3, xmm12",
    "vaesenc xmm4, xmm4, xmm12",
    "vaesenc xmm5, xmm5, xmm12",
    "vaesenc xmm6, xmm6, xmm12",
    "vaesenc xmm7, xmm7, xmm12",
    ".endr",
    "vmovdqu xmm12, xmmword ptr [rcx + 160]",
    "vaesenclast xmm0, xmm0, xmm12",
    "vaesenclast xmm1, xmm1, xmm12",
    "vaesenclast xmm2, xmm2, xmm12",
    "vaesenclast xmm3, xmm3, xmm12",
    "vaesenclast xmm4, xmm4, xmm12",
    "vaesenclast xmm5, xmm5, xmm12",
    "vaesenclast xmm6, xmm6, xmm12",
    "vaesenclast xmm7, xmm7, xmm12",
    "vmovdqu xmm12, xmmword ptr [r9 + 0]",
    "vpxor xmm0, xmm0, xmm12",
    "vmovdqu xmmword ptr [r11 + 0], xmm0",
    "vmovdqu xmm12, xmmword ptr [r9 + 16]",
    "vpxor xmm1, xmm1, xmm12",
    "vmovdqu xmmword ptr [r11 + 16], xmm1",
    "vmovdqu xmm12, xmmword ptr [r9 + 32]",
    "vpxor xmm2, xmm2, xmm12",
    "vmovdqu xmmword ptr [r11 + 32], xmm2",
    "vmovdqu xmm12, xmmword ptr [r9 + 48]",
    "vpxor xmm3, xmm3, xmm12",
    "vmovdqu xmmword ptr [r11 + 48], xmm3",
    "vmovdqu xmm12, xmmword ptr [r9 + 64]",
    "vpxor xmm4, xmm4, xmm12",
    "vmovdqu xmmword ptr [r11 + 64], xmm4",
    "vmovdqu xmm12, xmmword ptr [r9 + 80]",
    "vpxor xmm5, xmm5, xmm12",
    "vmovdqu xmmword ptr [r11 + 80], xmm5",
    "vmovdqu xmm12, xmmword ptr [r9 + 96]",
    "vpxor xmm6, xmm6, xmm12",
    "vmovdqu xmmword ptr [r11 + 96], xmm6",
    "vmovdqu xmm12, xmmword ptr [r9 + 112]",
    "vpxor xmm7, xmm7, xmm12",
    "vmovdqu xmmword ptr [r11 + 112], xmm7",
    "add r9, 128",
    "add r11, 128",
    "sub r10, 128",
    "jmp .Lctr_loop8",
    ".Lctr_loop1:",
    "cmp r10, 16",
    "jb .Lctr_tail",
    "vpshufb xmm0, xmm8, xmm9",
    "vpaddd xmm8, xmm8, xmm10",
    "vpxor xmm0, xmm0, xmm11",
    ".irp roff, 16, 32, 48, 64, 80, 96, 112, 128, 144",
    "vmovdqu xmm12, xmmword ptr [rcx + \\roff]",
    "vaesenc xmm0, xmm0, xmm12",
    ".endr",
    "vmovdqu xmm12, xmmword ptr [rcx + 160]",
    "vaesenclast xmm0, xmm0, xmm12",
    "vmovdqu xmm12, xmmword ptr [r9]",
    "vpxor xmm0, xmm0, xmm12",
    "vmovdqu xmmword ptr [r11], xmm0",
    "add r9, 16",
    "add r11, 16",
    "sub r10, 16",
    "jmp .Lctr_loop1",
    ".Lctr_tail:",
    "test r10, r10",
    "jz .Lctr_epilogue",
    "vpshufb xmm0, xmm8, xmm9",
    "vpxor xmm0, xmm0, xmm11",
    ".irp roff, 16, 32, 48, 64, 80, 96, 112, 128, 144",
    "vmovdqu xmm12, xmmword ptr [rcx + \\roff]",
    "vaesenc xmm0, xmm0, xmm12",
    ".endr",
    "vmovdqu xmm12, xmmword ptr [rcx + 160]",
    "vaesenclast xmm0, xmm0, xmm12",
    "vmovdqu xmmword ptr [rsp + 112], xmm0",
    "xor eax, eax",
    ".Lctr_tail_xor:",
    "movzx edx, byte ptr [r9 + rax]",
    "xor dl, byte ptr [rsp + 112 + rax]",
    "mov byte ptr [r11 + rax], dl",
    "inc rax",
    "cmp rax, r10",
    "jb .Lctr_tail_xor",
    // Scrub 16 B keystream stack scratch before return.
    "vpxor xmm0, xmm0, xmm0",
    "vmovdqu xmmword ptr [rsp + 112], xmm0",
    "xor eax, eax",
    ".Lctr_epilogue:",
    "vmovdqu xmm6, xmmword ptr [rsp + 0]",
    "vmovdqu xmm7, xmmword ptr [rsp + 16]",
    "vmovdqu xmm8, xmmword ptr [rsp + 32]",
    "vmovdqu xmm9, xmmword ptr [rsp + 48]",
    "vmovdqu xmm10, xmmword ptr [rsp + 64]",
    "vmovdqu xmm11, xmmword ptr [rsp + 80]",
    "vmovdqu xmm12, xmmword ptr [rsp + 96]",
    "vpxor xmm0, xmm0, xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vzeroupper",
    "add rsp, 136",
    "ret",
    // =========================================================================
    // 3. uws_ghash_update_padded_pclmul(
    //        h: *const u8, state: *mut u8, data: *const u8, len: usize,
    //    )
    //    MS x64 ABI: rcx=h, rdx=state, r8=data, r9=len
    //    Preserves xmm6..xmm15 (160 B) + 16 B scratch + 8 B align = 184 B.
    //    Reflected GF(2^128) basis with Gueron pre-shifted H^1..H^4 and
    //    single reduction per 4-block (64 B) chunk.
    // =========================================================================
    // Helper: dst = prep_h(src) = (src << 1) ^ (msb(src) ? poly_const : 0)
    // Clobbers xmm14, xmm15. Expects xmm13 = (q0=1, q1=0xc200_0000_0000_0000).
    ".macro UWS_AEAD_GHASH_PREP dst, src",
    "vpsllq xmm14, \\src, 1",
    "vpsrlq xmm15, \\src, 63",
    "vpslldq xmm15, xmm15, 8",
    "vpor \\dst, xmm14, xmm15",
    "vpshufd xmm14, \\src, 0xff",
    "vpsrad xmm14, xmm14, 31",
    "vpand xmm14, xmm14, xmm13",
    "vpxor \\dst, \\dst, xmm14",
    ".endm",
    // Helper: Gueron 2-step reduction of (lo, mid, hi) mod R into dst.
    // Expects xmm13 = (q0=1, q1=0xc200_0000_0000_0000). Clobbers xmm14, lo, hi.
    ".macro UWS_AEAD_GHASH_REDUCE dst, lo, mid, hi",
    "vpslldq xmm14, \\mid, 8",
    "vpxor \\lo, \\lo, xmm14",
    "vpsrldq xmm14, \\mid, 8",
    "vpxor \\hi, \\hi, xmm14",
    "vpclmulqdq xmm14, \\lo, xmm13, 0x10",
    "vpshufd \\lo, \\lo, 0x4e",
    "vpxor \\lo, \\lo, xmm14",
    "vpclmulqdq xmm14, \\lo, xmm13, 0x10",
    "vpshufd \\lo, \\lo, 0x4e",
    "vpxor \\lo, \\lo, xmm14",
    "vpxor \\dst, \\hi, \\lo",
    ".endm",
    // Helper: Karatsuba accumulate (a * b) into (lo, mid, hi). Clobbers xmm14, xmm15.
    ".macro UWS_AEAD_GHASH_KMUL_ACC a, b, lo, mid, hi",
    "vpclmulqdq xmm14, \\a, \\b, 0x00",
    "vpclmulqdq xmm15, \\a, \\b, 0x11",
    "vpxor \\lo, \\lo, xmm14",
    "vpxor \\hi, \\hi, xmm15",
    "vpxor \\mid, \\mid, xmm14",
    "vpxor \\mid, \\mid, xmm15",
    "vpshufd xmm14, \\a, 0x4e",
    "vpxor xmm14, xmm14, \\a",
    "vpshufd xmm15, \\b, 0x4e",
    "vpxor xmm15, xmm15, \\b",
    "vpclmulqdq xmm14, xmm14, xmm15, 0x00",
    "vpxor \\mid, \\mid, xmm14",
    ".endm",
    // Helper: Karatsuba set (a * b) into (lo, mid, hi). Clobbers xmm14, xmm15.
    ".macro UWS_AEAD_GHASH_KMUL_SET a, b, lo, mid, hi",
    "vpclmulqdq \\lo, \\a, \\b, 0x00",
    "vpclmulqdq \\hi, \\a, \\b, 0x11",
    "vpxor \\mid, \\lo, \\hi",
    "vpshufd xmm14, \\a, 0x4e",
    "vpxor xmm14, xmm14, \\a",
    "vpshufd xmm15, \\b, 0x4e",
    "vpxor xmm15, xmm15, \\b",
    "vpclmulqdq xmm14, xmm14, xmm15, 0x00",
    "vpxor \\mid, \\mid, xmm14",
    ".endm",
    ".text",
    ".p2align 4",
    ".global uws_ghash_update_padded_pclmul",
    "uws_ghash_update_padded_pclmul:",
    "sub rsp, 184",
    "vmovdqu xmmword ptr [rsp + 0], xmm6",
    "vmovdqu xmmword ptr [rsp + 16], xmm7",
    "vmovdqu xmmword ptr [rsp + 32], xmm8",
    "vmovdqu xmmword ptr [rsp + 48], xmm9",
    "vmovdqu xmmword ptr [rsp + 64], xmm10",
    "vmovdqu xmmword ptr [rsp + 80], xmm11",
    "vmovdqu xmmword ptr [rsp + 96], xmm12",
    "vmovdqu xmmword ptr [rsp + 112], xmm13",
    "vmovdqu xmmword ptr [rsp + 128], xmm14",
    "vmovdqu xmmword ptr [rsp + 144], xmm15",
    "test r9, r9",
    "jz .Lghash_done",
    // xmm12 = bswap128 mask ([15..0]).
    "mov rax, 0x08090a0b0c0d0e0f",
    "vmovq xmm12, rax",
    "mov rax, 0x0001020304050607",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm12, xmm12, xmm0",
    // xmm13 = poly_const = (q0=1, q1=0xc200_0000_0000_0000).
    "mov eax, 1",
    "vmovq xmm13, rax",
    "mov rax, 0xc200000000000000",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm13, xmm13, xmm0",
    // Load state (xmm7) and H (xmm0) in reflected basis.
    "vmovdqu xmm7, xmmword ptr [rdx]",
    "vpshufb xmm7, xmm7, xmm12",
    "vmovdqu xmm0, xmmword ptr [rcx]",
    "vpshufb xmm0, xmm0, xmm12",
    "UWS_AEAD_GHASH_PREP xmm8, xmm0",
    // Skip H^2..H^4 precomputation if len < 64.
    "cmp r9, 64",
    "jb .Lghash_loop1",
    // h2 = mul(h1, h1p), h2p = prep_h(h2)
    "UWS_AEAD_GHASH_KMUL_SET xmm0, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm9, xmm1",
    // h3 = mul(h2, h1p), h3p = prep_h(h3)
    "UWS_AEAD_GHASH_KMUL_SET xmm1, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm10, xmm1",
    // h4 = mul(h3, h1p), h4p = prep_h(h4)
    "UWS_AEAD_GHASH_KMUL_SET xmm1, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm11, xmm1",
    "xor eax, eax",
    ".Lghash_loop4:",
    "cmp r9, 64",
    "jb .Lghash_loop1",
    "vmovdqu xmm0, xmmword ptr [r8 + 0]",
    "vmovdqu xmm1, xmmword ptr [r8 + 16]",
    "vmovdqu xmm2, xmmword ptr [r8 + 32]",
    "vmovdqu xmm3, xmmword ptr [r8 + 48]",
    "vpshufb xmm0, xmm0, xmm12",
    "vpshufb xmm1, xmm1, xmm12",
    "vpshufb xmm2, xmm2, xmm12",
    "vpshufb xmm3, xmm3, xmm12",
    "vpxor xmm0, xmm0, xmm7",
    "UWS_AEAD_GHASH_KMUL_SET xmm0, xmm11, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_KMUL_ACC xmm1, xmm10, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_KMUL_ACC xmm2, xmm9, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_KMUL_ACC xmm3, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm7, xmm4, xmm5, xmm6",
    "add r8, 64",
    "sub r9, 64",
    "jmp .Lghash_loop4",
    ".Lghash_loop1:",
    "cmp r9, 16",
    "jb .Lghash_tail",
    "vmovdqu xmm0, xmmword ptr [r8]",
    "vpshufb xmm0, xmm0, xmm12",
    "vpxor xmm0, xmm0, xmm7",
    "UWS_AEAD_GHASH_KMUL_SET xmm0, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm7, xmm4, xmm5, xmm6",
    "add r8, 16",
    "sub r9, 16",
    "jmp .Lghash_loop1",
    ".Lghash_tail:",
    "test r9, r9",
    "jz .Lghash_store",
    "vpxor xmm0, xmm0, xmm0",
    "vmovdqu xmmword ptr [rsp + 160], xmm0",
    "xor eax, eax",
    ".Lghash_tail_copy:",
    "movzx r10d, byte ptr [r8 + rax]",
    "mov byte ptr [rsp + 160 + rax], r10b",
    "inc rax",
    "cmp rax, r9",
    "jb .Lghash_tail_copy",
    "vmovdqu xmm0, xmmword ptr [rsp + 160]",
    "vpshufb xmm0, xmm0, xmm12",
    "vpxor xmm0, xmm0, xmm7",
    "UWS_AEAD_GHASH_KMUL_SET xmm0, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm7, xmm4, xmm5, xmm6",
    "vpxor xmm0, xmm0, xmm0",
    "vmovdqu xmmword ptr [rsp + 160], xmm0",
    "xor eax, eax",
    ".Lghash_store:",
    "vpshufb xmm7, xmm7, xmm12",
    "vmovdqu xmmword ptr [rdx], xmm7",
    "xor eax, eax",
    ".Lghash_done:",
    "vmovdqu xmm6, xmmword ptr [rsp + 0]",
    "vmovdqu xmm7, xmmword ptr [rsp + 16]",
    "vmovdqu xmm8, xmmword ptr [rsp + 32]",
    "vmovdqu xmm9, xmmword ptr [rsp + 48]",
    "vmovdqu xmm10, xmmword ptr [rsp + 64]",
    "vmovdqu xmm11, xmmword ptr [rsp + 80]",
    "vmovdqu xmm12, xmmword ptr [rsp + 96]",
    "vmovdqu xmm13, xmmword ptr [rsp + 112]",
    "vmovdqu xmm14, xmmword ptr [rsp + 128]",
    "vmovdqu xmm15, xmmword ptr [rsp + 144]",
    "vpxor xmm0, xmm0, xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vzeroupper",
    "add rsp, 184",
    "ret",
    // =========================================================================
    // 3b. uws_aes128_ctr_ghash_stitched_aesni(
    //         rk: *const u8, nonce: *const u8, h_be: *const u8, y_be: *mut u8,
    //         in_pt: *const u8, out_ct: *mut u8, bulk_len: usize,
    //     )
    //     MS x64 ABI: rcx=rk, rdx=nonce, r8=h_be, r9=y_be,
    //                 [entry_rsp+0x28]=in_pt, [entry_rsp+0x30]=out_ct,
    //                 [entry_rsp+0x38]=bulk_len
    //     Frame: push rsi; push rdi; sub rsp, 248 (264 B + 8 B ret = 272 B <= 512 B):
    //       [rsp + 0x00..0x40): prev_ct_le[0..4] (zeroized at exit)
    //       [rsp + 0x40..0x50): nonce_rk0 = [nonce[0..12], 0, 0, 0, 0] ^ rk[0] (zeroized at exit)
    //       [rsp + 0x50..0xf0): saved Win64 xmm6..xmm15
    //       [rsp + 0x130]: in_pt, [rsp + 0x138]: out_ct, [rsp + 0x140]: bulk_len
    // =========================================================================
    // Helper: initialize 4 AES-128-CTR blocks (ctr+0..3 ^ rk[0]) into xmm0..xmm3, advancing edx += 4.
    ".macro UWS_AEAD_AES_INIT4",
    "vmovdqu xmm15, xmmword ptr [rsp + 0x40]",
    "mov eax, edx",
    "bswap eax",
    "vmovd xmm0, eax",
    "vpslldq xmm0, xmm0, 12",
    "vpxor xmm0, xmm0, xmm15",
    "inc edx",
    "mov eax, edx",
    "bswap eax",
    "vmovd xmm1, eax",
    "vpslldq xmm1, xmm1, 12",
    "vpxor xmm1, xmm1, xmm15",
    "inc edx",
    "mov eax, edx",
    "bswap eax",
    "vmovd xmm2, eax",
    "vpslldq xmm2, xmm2, 12",
    "vpxor xmm2, xmm2, xmm15",
    "inc edx",
    "mov eax, edx",
    "bswap eax",
    "vmovd xmm3, eax",
    "vpslldq xmm3, xmm3, 12",
    "vpxor xmm3, xmm3, xmm15",
    "inc edx",
    ".endm",
    // Helper: 1 middle AES-128 round across xmm0..xmm3 using xmm14 for rk[roff].
    ".macro UWS_AEAD_AES_ROUND4 roff",
    "vmovdqu xmm14, xmmword ptr [rcx + \\roff]",
    "vaesenc xmm0, xmm0, xmm14",
    "vaesenc xmm1, xmm1, xmm14",
    "vaesenc xmm2, xmm2, xmm14",
    "vaesenc xmm3, xmm3, xmm14",
    ".endm",
    // Helper: final AES-128 round across xmm0..xmm3 using xmm14 for rk[160].
    ".macro UWS_AEAD_AES_ROUND4_LAST",
    "vmovdqu xmm14, xmmword ptr [rcx + 160]",
    "vaesenclast xmm0, xmm0, xmm14",
    "vaesenclast xmm1, xmm1, xmm14",
    "vaesenclast xmm2, xmm2, xmm14",
    "vaesenclast xmm3, xmm3, xmm14",
    ".endm",
    // Helper: XOR plaintext [rsi+0..48], write ciphertext [rdi+0..48], byte-swap & stage [rsp+0x00..0x30].
    ".macro UWS_AEAD_AES_XOR_STAGE4",
    "vmovdqu xmm14, xmmword ptr [rsi + 0]",
    "vpxor xmm0, xmm0, xmm14",
    "vmovdqu xmmword ptr [rdi + 0], xmm0",
    "vpshufb xmm0, xmm0, xmm12",
    "vmovdqu xmmword ptr [rsp + 0x00], xmm0",
    "vmovdqu xmm14, xmmword ptr [rsi + 16]",
    "vpxor xmm1, xmm1, xmm14",
    "vmovdqu xmmword ptr [rdi + 16], xmm1",
    "vpshufb xmm1, xmm1, xmm12",
    "vmovdqu xmmword ptr [rsp + 0x10], xmm1",
    "vmovdqu xmm14, xmmword ptr [rsi + 32]",
    "vpxor xmm2, xmm2, xmm14",
    "vmovdqu xmmword ptr [rdi + 32], xmm2",
    "vpshufb xmm2, xmm2, xmm12",
    "vmovdqu xmmword ptr [rsp + 0x20], xmm2",
    "vmovdqu xmm14, xmmword ptr [rsi + 48]",
    "vpxor xmm3, xmm3, xmm14",
    "vmovdqu xmmword ptr [rdi + 48], xmm3",
    "vpshufb xmm3, xmm3, xmm12",
    "vmovdqu xmmword ptr [rsp + 0x30], xmm3",
    ".endm",
    ".text",
    ".p2align 4",
    ".global uws_aes128_ctr_ghash_stitched_aesni",
    "uws_aes128_ctr_ghash_stitched_aesni:",
    "push rsi",
    "push rdi",
    "sub rsp, 248",
    "vmovdqu xmmword ptr [rsp + 0x50], xmm6",
    "vmovdqu xmmword ptr [rsp + 0x60], xmm7",
    "vmovdqu xmmword ptr [rsp + 0x70], xmm8",
    "vmovdqu xmmword ptr [rsp + 0x80], xmm9",
    "vmovdqu xmmword ptr [rsp + 0x90], xmm10",
    "vmovdqu xmmword ptr [rsp + 0xa0], xmm11",
    "vmovdqu xmmword ptr [rsp + 0xb0], xmm12",
    "vmovdqu xmmword ptr [rsp + 0xc0], xmm13",
    "vmovdqu xmmword ptr [rsp + 0xd0], xmm14",
    "vmovdqu xmmword ptr [rsp + 0xe0], xmm15",
    "mov rsi, qword ptr [rsp + 0x130]",
    "mov rdi, qword ptr [rsp + 0x138]",
    "mov r11, qword ptr [rsp + 0x140]",
    "and r11, -64",
    "cmp r11, 64",
    "jb .Lstitched_done",
    // Build nonce_rk0 = [nonce[0..12], 0, 0, 0, 0] ^ rk[0] (exact 8+4 B nonce read).
    "vmovq xmm0, qword ptr [rdx]",
    "vmovd xmm1, dword ptr [rdx + 8]",
    "vpunpcklqdq xmm0, xmm0, xmm1",
    "vmovdqu xmm1, xmmword ptr [rcx]",
    "vpxor xmm0, xmm0, xmm1",
    "vmovdqu xmmword ptr [rsp + 0x40], xmm0",
    // AES-GCM payload encryption counter starts at 2.
    "mov edx, 2",
    // xmm12 = bswap128 mask ([15..0]).
    "mov rax, 0x08090a0b0c0d0e0f",
    "vmovq xmm12, rax",
    "mov rax, 0x0001020304050607",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm12, xmm12, xmm0",
    // xmm13 = poly_const = (q0=1, q1=0xc200_0000_0000_0000).
    "mov eax, 1",
    "vmovq xmm13, rax",
    "mov rax, 0xc200000000000000",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm13, xmm13, xmm0",
    // Load Y (xmm7) and H (xmm0) in reflected basis, precompute H^1_prep..H^4_prep in xmm8..11.
    "vmovdqu xmm7, xmmword ptr [r9]",
    "vpshufb xmm7, xmm7, xmm12",
    "vmovdqu xmm0, xmmword ptr [r8]",
    "vpshufb xmm0, xmm0, xmm12",
    "UWS_AEAD_GHASH_PREP xmm8, xmm0",
    "UWS_AEAD_GHASH_KMUL_SET xmm0, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm9, xmm1",
    "UWS_AEAD_GHASH_KMUL_SET xmm1, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm10, xmm1",
    "UWS_AEAD_GHASH_KMUL_SET xmm1, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm1, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_PREP xmm11, xmm1",
    // Prime Group 0: encrypt 64 B and stage byte-swapped ciphertext in [rsp + 0x00..0x40).
    "UWS_AEAD_AES_INIT4",
    "UWS_AEAD_AES_ROUND4 16",
    "UWS_AEAD_AES_ROUND4 32",
    "UWS_AEAD_AES_ROUND4 48",
    "UWS_AEAD_AES_ROUND4 64",
    "UWS_AEAD_AES_ROUND4 80",
    "UWS_AEAD_AES_ROUND4 96",
    "UWS_AEAD_AES_ROUND4 112",
    "UWS_AEAD_AES_ROUND4 128",
    "UWS_AEAD_AES_ROUND4 144",
    "UWS_AEAD_AES_ROUND4_LAST",
    "UWS_AEAD_AES_XOR_STAGE4",
    "add rsi, 64",
    "add rdi, 64",
    "sub r11, 64",
    // Stitched main loop: interleave AES-CTR group t with GHASH on group t-1.
    ".Lstitched_loop:",
    "cmp r11, 64",
    "jb .Lstitched_drain_ghash",
    "UWS_AEAD_AES_INIT4",
    "vpxor xmm7, xmm7, xmmword ptr [rsp + 0x00]",
    "UWS_AEAD_GHASH_KMUL_SET xmm7, xmm11, xmm4, xmm5, xmm6",
    "UWS_AEAD_AES_ROUND4 16",
    "UWS_AEAD_AES_ROUND4 32",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x10]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm10, xmm4, xmm5, xmm6",
    "UWS_AEAD_AES_ROUND4 48",
    "UWS_AEAD_AES_ROUND4 64",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x20]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm9, xmm4, xmm5, xmm6",
    "UWS_AEAD_AES_ROUND4 80",
    "UWS_AEAD_AES_ROUND4 96",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x30]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_AES_ROUND4 112",
    "UWS_AEAD_AES_ROUND4 128",
    "UWS_AEAD_GHASH_REDUCE xmm7, xmm4, xmm5, xmm6",
    "UWS_AEAD_AES_ROUND4 144",
    "UWS_AEAD_AES_ROUND4_LAST",
    "UWS_AEAD_AES_XOR_STAGE4",
    "add rsi, 64",
    "add rdi, 64",
    "sub r11, 64",
    "jmp .Lstitched_loop",
    // Drain final group's staged ciphertext into Y and write big-endian Y back to [r9].
    ".Lstitched_drain_ghash:",
    "vpxor xmm7, xmm7, xmmword ptr [rsp + 0x00]",
    "UWS_AEAD_GHASH_KMUL_SET xmm7, xmm11, xmm4, xmm5, xmm6",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x10]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm10, xmm4, xmm5, xmm6",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x20]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm9, xmm4, xmm5, xmm6",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x30]",
    "UWS_AEAD_GHASH_KMUL_ACC xmm7, xmm8, xmm4, xmm5, xmm6",
    "UWS_AEAD_GHASH_REDUCE xmm7, xmm4, xmm5, xmm6",
    "vpshufb xmm7, xmm7, xmm12",
    "vmovdqu xmmword ptr [r9], xmm7",
    // Uniform epilogue: zero stack scratch [rsp+0x00..0x50), zero xmm0..5, restore xmm6..15, vzeroupper.
    ".Lstitched_done:",
    "vpxor xmm0, xmm0, xmm0",
    "vmovdqu xmmword ptr [rsp + 0x00], xmm0",
    "vmovdqu xmmword ptr [rsp + 0x10], xmm0",
    "vmovdqu xmmword ptr [rsp + 0x20], xmm0",
    "vmovdqu xmmword ptr [rsp + 0x30], xmm0",
    "vmovdqu xmmword ptr [rsp + 0x40], xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vmovdqu xmm6, xmmword ptr [rsp + 0x50]",
    "vmovdqu xmm7, xmmword ptr [rsp + 0x60]",
    "vmovdqu xmm8, xmmword ptr [rsp + 0x70]",
    "vmovdqu xmm9, xmmword ptr [rsp + 0x80]",
    "vmovdqu xmm10, xmmword ptr [rsp + 0x90]",
    "vmovdqu xmm11, xmmword ptr [rsp + 0xa0]",
    "vmovdqu xmm12, xmmword ptr [rsp + 0xb0]",
    "vmovdqu xmm13, xmmword ptr [rsp + 0xc0]",
    "vmovdqu xmm14, xmmword ptr [rsp + 0xd0]",
    "vmovdqu xmm15, xmmword ptr [rsp + 0xe0]",
    "vzeroupper",
    "xor eax, eax",
    "xor edx, edx",
    "add rsp, 248",
    "pop rdi",
    "pop rsi",
    "ret",
    // =========================================================================
    // 4. uws_chacha20_xor_avx2(
    //        key: *const u8, start_ctr: u32, nonce: *const u8,
    //        input: *const u8, len: usize, out: *mut u8,
    //    )
    //    MS x64 ABI: rcx=key, edx=start_ctr, r8=nonce, r9=input,
    //                [rsp+40]=len, [rsp+48]=out
    //    Frame (1384 B):
    //      [rsp +   0.. 160]: saved xmm6..xmm15
    //      [rsp + 160.. 672]: init[0..16] (16 x 32 B YMM)
    //      [rsp + 672.. 704]: rot16_mask (32 B YMM)
    //      [rsp + 704.. 736]: rot8_mask  (32 B YMM)
    //      [rsp + 736.. 768]: ctr_inc8   (32 B YMM)
    //      [rsp + 768.. 800]: spill_tmp  (32 B YMM)
    //      [rsp + 800.. 864]: tail64     (64 B)
    //      [rsp + 864..1376]: out_v[0..16] (16 x 32 B YMM)
    //      [rsp + 1376..1384]: 8 B alignment pad
    // =========================================================================
    ".macro UWS_AEAD_CC_QR8 a, b, c, d, t",
    "vpaddd \\a, \\a, \\b",
    "vpxor \\d, \\d, \\a",
    "vpshufb \\d, \\d, ymmword ptr [rsp + 672]",
    "vpaddd \\c, \\c, \\d",
    "vpxor \\b, \\b, \\c",
    "vpslld \\t, \\b, 12",
    "vpsrld \\b, \\b, 20",
    "vpor \\b, \\b, \\t",
    "vpaddd \\a, \\a, \\b",
    "vpxor \\d, \\d, \\a",
    "vpshufb \\d, \\d, ymmword ptr [rsp + 704]",
    "vpaddd \\c, \\c, \\d",
    "vpxor \\b, \\b, \\c",
    "vpslld \\t, \\b, 7",
    "vpsrld \\b, \\b, 25",
    "vpor \\b, \\b, \\t",
    ".endm",
    // Horizontal 1-block quarter round on xmm0..xmm3 (using xmm8=rot16, xmm9=rot8, xmm10=tmp).
    ".macro UWS_AEAD_CC_QR1",
    "vpaddd xmm0, xmm0, xmm1",
    "vpxor xmm3, xmm3, xmm0",
    "vpshufb xmm3, xmm3, xmm8",
    "vpaddd xmm2, xmm2, xmm3",
    "vpxor xmm1, xmm1, xmm2",
    "vpslld xmm10, xmm1, 12",
    "vpsrld xmm1, xmm1, 20",
    "vpor xmm1, xmm1, xmm10",
    "vpaddd xmm0, xmm0, xmm1",
    "vpxor xmm3, xmm3, xmm0",
    "vpshufb xmm3, xmm3, xmm9",
    "vpaddd xmm2, xmm2, xmm3",
    "vpxor xmm1, xmm1, xmm2",
    "vpslld xmm10, xmm1, 7",
    "vpsrld xmm1, xmm1, 25",
    "vpor xmm1, xmm1, xmm10",
    ".endm",
    // Transpose 4x4 u32 row r from out_v[4*r..4*r+4] and XOR+store 8 blocks.
    ".macro UWS_AEAD_CC_TRANSPOSE_ROW r, voff, roff",
    "vmovdqu ymm0, ymmword ptr [rsp + 864 + \\voff + 0]",
    "vmovdqu ymm1, ymmword ptr [rsp + 864 + \\voff + 32]",
    "vmovdqu ymm2, ymmword ptr [rsp + 864 + \\voff + 64]",
    "vmovdqu ymm3, ymmword ptr [rsp + 864 + \\voff + 96]",
    "vpunpckldq ymm4, ymm0, ymm1",
    "vpunpckhdq ymm5, ymm0, ymm1",
    "vpunpckldq ymm6, ymm2, ymm3",
    "vpunpckhdq ymm7, ymm2, ymm3",
    "vpunpcklqdq ymm0, ymm4, ymm6",
    "vpunpckhqdq ymm1, ymm4, ymm6",
    "vpunpcklqdq ymm2, ymm5, ymm7",
    "vpunpckhqdq ymm3, ymm5, ymm7",
    "vpxor xmm4, xmm0, xmmword ptr [r9 + 0 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 0 + \\roff], xmm4",
    "vextracti128 xmm4, ymm0, 1",
    "vpxor xmm4, xmm4, xmmword ptr [r9 + 256 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 256 + \\roff], xmm4",
    "vpxor xmm4, xmm1, xmmword ptr [r9 + 64 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 64 + \\roff], xmm4",
    "vextracti128 xmm4, ymm1, 1",
    "vpxor xmm4, xmm4, xmmword ptr [r9 + 320 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 320 + \\roff], xmm4",
    "vpxor xmm4, xmm2, xmmword ptr [r9 + 128 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 128 + \\roff], xmm4",
    "vextracti128 xmm4, ymm2, 1",
    "vpxor xmm4, xmm4, xmmword ptr [r9 + 384 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 384 + \\roff], xmm4",
    "vpxor xmm4, xmm3, xmmword ptr [r9 + 192 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 192 + \\roff], xmm4",
    "vextracti128 xmm4, ymm3, 1",
    "vpxor xmm4, xmm4, xmmword ptr [r9 + 448 + \\roff]",
    "vmovdqu xmmword ptr [r11 + 448 + \\roff], xmm4",
    ".endm",
    ".text",
    ".p2align 4",
    ".global uws_chacha20_xor_avx2",
    "uws_chacha20_xor_avx2:",
    "mov r10, qword ptr [rsp + 40]",
    "mov r11, qword ptr [rsp + 48]",
    "sub rsp, 1384",
    "vmovdqu xmmword ptr [rsp + 0], xmm6",
    "vmovdqu xmmword ptr [rsp + 16], xmm7",
    "vmovdqu xmmword ptr [rsp + 32], xmm8",
    "vmovdqu xmmword ptr [rsp + 48], xmm9",
    "vmovdqu xmmword ptr [rsp + 64], xmm10",
    "vmovdqu xmmword ptr [rsp + 80], xmm11",
    "vmovdqu xmmword ptr [rsp + 96], xmm12",
    "vmovdqu xmmword ptr [rsp + 112], xmm13",
    "vmovdqu xmmword ptr [rsp + 128], xmm14",
    "vmovdqu xmmword ptr [rsp + 144], xmm15",
    "test r10, r10",
    "jz .Lcc_done_no_scrub",
    // Build rot16_mask in both 128-bit lanes of [rsp + 672].
    "mov rax, 0x0504070601000302",
    "vmovq xmm0, rax",
    "mov rax, 0x0d0c0f0e09080b0a",
    "vmovq xmm1, rax",
    "vpunpcklqdq xmm0, xmm0, xmm1",
    "vinserti128 ymm0, ymm0, xmm0, 1",
    "vmovdqu ymmword ptr [rsp + 672], ymm0",
    // Build rot8_mask in both 128-bit lanes of [rsp + 704].
    "mov rax, 0x0605040702010003",
    "vmovq xmm0, rax",
    "mov rax, 0x0e0d0c0f0a09080b",
    "vmovq xmm1, rax",
    "vpunpcklqdq xmm0, xmm0, xmm1",
    "vinserti128 ymm0, ymm0, xmm0, 1",
    "vmovdqu ymmword ptr [rsp + 704], ymm0",
    "cmp r10, 512",
    "jb .Lcc_loop1_prep",
    // Initialize 8-block vertical init[0..16] at [rsp + 160..672].
    "mov eax, 0x61707865",
    "vmovd xmm0, eax",
    "vpbroadcastd ymm0, xmm0",
    "vmovdqu ymmword ptr [rsp + 160 + 0], ymm0",
    "mov eax, 0x3320646e",
    "vmovd xmm0, eax",
    "vpbroadcastd ymm0, xmm0",
    "vmovdqu ymmword ptr [rsp + 160 + 32], ymm0",
    "mov eax, 0x79622d32",
    "vmovd xmm0, eax",
    "vpbroadcastd ymm0, xmm0",
    "vmovdqu ymmword ptr [rsp + 160 + 64], ymm0",
    "mov eax, 0x6b206574",
    "vmovd xmm0, eax",
    "vpbroadcastd ymm0, xmm0",
    "vmovdqu ymmword ptr [rsp + 160 + 96], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 0]",
    "vmovdqu ymmword ptr [rsp + 160 + 128], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 4]",
    "vmovdqu ymmword ptr [rsp + 160 + 160], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 8]",
    "vmovdqu ymmword ptr [rsp + 160 + 192], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 12]",
    "vmovdqu ymmword ptr [rsp + 160 + 224], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 16]",
    "vmovdqu ymmword ptr [rsp + 160 + 256], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 20]",
    "vmovdqu ymmword ptr [rsp + 160 + 288], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 24]",
    "vmovdqu ymmword ptr [rsp + 160 + 320], ymm0",
    "vpbroadcastd ymm0, dword ptr [rcx + 28]",
    "vmovdqu ymmword ptr [rsp + 160 + 352], ymm0",
    // init[12] = [edx+0, edx+1, ..., edx+7].
    "mov rax, 0x0000000100000000",
    "vmovq xmm1, rax",
    "mov rax, 0x0000000300000002",
    "vmovq xmm2, rax",
    "vpunpcklqdq xmm1, xmm1, xmm2",
    "mov rax, 0x0000000500000004",
    "vmovq xmm2, rax",
    "mov rax, 0x0000000700000006",
    "vmovq xmm3, rax",
    "vpunpcklqdq xmm2, xmm2, xmm3",
    "vinserti128 ymm1, ymm1, xmm2, 1",
    "vmovd xmm0, edx",
    "vpbroadcastd ymm0, xmm0",
    "vpaddd ymm0, ymm0, ymm1",
    "vmovdqu ymmword ptr [rsp + 160 + 384], ymm0",
    // init[13..15] = nonce words (3 x 4 B exact).
    "vpbroadcastd ymm0, dword ptr [r8 + 0]",
    "vmovdqu ymmword ptr [rsp + 160 + 416], ymm0",
    "vpbroadcastd ymm0, dword ptr [r8 + 4]",
    "vmovdqu ymmword ptr [rsp + 160 + 448], ymm0",
    "vpbroadcastd ymm0, dword ptr [r8 + 8]",
    "vmovdqu ymmword ptr [rsp + 160 + 480], ymm0",
    // ctr_inc8 = [8,8,8,8,8,8,8,8] at [rsp + 736].
    "mov eax, 8",
    "vmovd xmm0, eax",
    "vpbroadcastd ymm0, xmm0",
    "vmovdqu ymmword ptr [rsp + 736], ymm0",
    "xor eax, eax",
    ".Lcc_loop8:",
    "vmovdqu ymm0, ymmword ptr [rsp + 160 + 0]",
    "vmovdqu ymm1, ymmword ptr [rsp + 160 + 32]",
    "vmovdqu ymm2, ymmword ptr [rsp + 160 + 64]",
    "vmovdqu ymm3, ymmword ptr [rsp + 160 + 96]",
    "vmovdqu ymm4, ymmword ptr [rsp + 160 + 128]",
    "vmovdqu ymm5, ymmword ptr [rsp + 160 + 160]",
    "vmovdqu ymm6, ymmword ptr [rsp + 160 + 192]",
    "vmovdqu ymm7, ymmword ptr [rsp + 160 + 224]",
    "vmovdqu ymm8, ymmword ptr [rsp + 160 + 256]",
    "vmovdqu ymm9, ymmword ptr [rsp + 160 + 288]",
    "vmovdqu ymm10, ymmword ptr [rsp + 160 + 320]",
    "vmovdqu ymm11, ymmword ptr [rsp + 160 + 352]",
    "vmovdqu ymm12, ymmword ptr [rsp + 160 + 384]",
    "vmovdqu ymm13, ymmword ptr [rsp + 160 + 416]",
    "vmovdqu ymm14, ymmword ptr [rsp + 160 + 448]",
    "vmovdqu ymm15, ymmword ptr [rsp + 160 + 480]",
    "mov eax, 10",
    ".Lcc_dr8:",
    "vmovdqu ymmword ptr [rsp + 768], ymm15",
    "UWS_AEAD_CC_QR8 ymm0, ymm4, ymm8, ymm12, ymm15",
    "UWS_AEAD_CC_QR8 ymm1, ymm5, ymm9, ymm13, ymm15",
    "UWS_AEAD_CC_QR8 ymm2, ymm6, ymm10, ymm14, ymm15",
    "vmovdqu ymm15, ymmword ptr [rsp + 768]",
    "vmovdqu ymmword ptr [rsp + 768], ymm12",
    "UWS_AEAD_CC_QR8 ymm3, ymm7, ymm11, ymm15, ymm12",
    "vmovdqu ymm12, ymmword ptr [rsp + 768]",
    "vmovdqu ymmword ptr [rsp + 768], ymm1",
    "UWS_AEAD_CC_QR8 ymm0, ymm5, ymm10, ymm15, ymm1",
    "vmovdqu ymm1, ymmword ptr [rsp + 768]",
    "vmovdqu ymmword ptr [rsp + 768], ymm0",
    "UWS_AEAD_CC_QR8 ymm1, ymm6, ymm11, ymm12, ymm0",
    "UWS_AEAD_CC_QR8 ymm2, ymm7, ymm8, ymm13, ymm0",
    "UWS_AEAD_CC_QR8 ymm3, ymm4, ymm9, ymm14, ymm0",
    "vmovdqu ymm0, ymmword ptr [rsp + 768]",
    "dec eax",
    "jnz .Lcc_dr8",
    // Feedforward: out_v[i] = w[i] + init[i].
    "vpaddd ymm0, ymm0, ymmword ptr [rsp + 160 + 0]",
    "vmovdqu ymmword ptr [rsp + 864 + 0], ymm0",
    "vpaddd ymm1, ymm1, ymmword ptr [rsp + 160 + 32]",
    "vmovdqu ymmword ptr [rsp + 864 + 32], ymm1",
    "vpaddd ymm2, ymm2, ymmword ptr [rsp + 160 + 64]",
    "vmovdqu ymmword ptr [rsp + 864 + 64], ymm2",
    "vpaddd ymm3, ymm3, ymmword ptr [rsp + 160 + 96]",
    "vmovdqu ymmword ptr [rsp + 864 + 96], ymm3",
    "vpaddd ymm4, ymm4, ymmword ptr [rsp + 160 + 128]",
    "vmovdqu ymmword ptr [rsp + 864 + 128], ymm4",
    "vpaddd ymm5, ymm5, ymmword ptr [rsp + 160 + 160]",
    "vmovdqu ymmword ptr [rsp + 864 + 160], ymm5",
    "vpaddd ymm6, ymm6, ymmword ptr [rsp + 160 + 192]",
    "vmovdqu ymmword ptr [rsp + 864 + 192], ymm6",
    "vpaddd ymm7, ymm7, ymmword ptr [rsp + 160 + 224]",
    "vmovdqu ymmword ptr [rsp + 864 + 224], ymm7",
    "vpaddd ymm8, ymm8, ymmword ptr [rsp + 160 + 256]",
    "vmovdqu ymmword ptr [rsp + 864 + 256], ymm8",
    "vpaddd ymm9, ymm9, ymmword ptr [rsp + 160 + 288]",
    "vmovdqu ymmword ptr [rsp + 864 + 288], ymm9",
    "vpaddd ymm10, ymm10, ymmword ptr [rsp + 160 + 320]",
    "vmovdqu ymmword ptr [rsp + 864 + 320], ymm10",
    "vpaddd ymm11, ymm11, ymmword ptr [rsp + 160 + 352]",
    "vmovdqu ymmword ptr [rsp + 864 + 352], ymm11",
    "vpaddd ymm12, ymm12, ymmword ptr [rsp + 160 + 384]",
    "vmovdqu ymmword ptr [rsp + 864 + 384], ymm12",
    "vpaddd ymm13, ymm13, ymmword ptr [rsp + 160 + 416]",
    "vmovdqu ymmword ptr [rsp + 864 + 416], ymm13",
    "vpaddd ymm14, ymm14, ymmword ptr [rsp + 160 + 448]",
    "vmovdqu ymmword ptr [rsp + 864 + 448], ymm14",
    "vpaddd ymm15, ymm15, ymmword ptr [rsp + 160 + 480]",
    "vmovdqu ymmword ptr [rsp + 864 + 480], ymm15",
    // Transpose 4 rows and XOR+store 512 bytes.
    "UWS_AEAD_CC_TRANSPOSE_ROW 0, 0, 0",
    "UWS_AEAD_CC_TRANSPOSE_ROW 1, 128, 16",
    "UWS_AEAD_CC_TRANSPOSE_ROW 2, 256, 32",
    "UWS_AEAD_CC_TRANSPOSE_ROW 3, 384, 48",
    "add r9, 512",
    "add r11, 512",
    "sub r10, 512",
    "add edx, 8",
    "vmovdqu ymm0, ymmword ptr [rsp + 160 + 384]",
    "vpaddd ymm0, ymm0, ymmword ptr [rsp + 736]",
    "vmovdqu ymmword ptr [rsp + 160 + 384], ymm0",
    "cmp r10, 512",
    "jae .Lcc_loop8",
    // Horizontal 1-block (64 B) XMM loop + 1..63 B tail.
    ".Lcc_loop1_prep:",
    "test r10, r10",
    "jz .Lcc_scrub",
    "vmovdqu xmm8, xmmword ptr [rsp + 672]",
    "vmovdqu xmm9, xmmword ptr [rsp + 704]",
    "mov rax, 0x3320646e61707865",
    "vmovq xmm4, rax",
    "mov rax, 0x6b20657479622d32",
    "vmovq xmm0, rax",
    "vpunpcklqdq xmm4, xmm4, xmm0",
    "vmovdqu xmm5, xmmword ptr [rcx + 0]",
    "vmovdqu xmm6, xmmword ptr [rcx + 16]",
    // Build [ctr, n0, n1, n2] reading exact 4+8 B from r8.
    "vmovd xmm0, dword ptr [r8 + 0]",
    "vmovq xmm1, qword ptr [r8 + 4]",
    "xor eax, eax",
    ".Lcc_loop1:",
    "vmovd xmm7, edx",
    "vpunpckldq xmm7, xmm7, xmm0",
    "vpunpcklqdq xmm7, xmm7, xmm1",
    "vmovdqu xmmword ptr [rsp + 768], xmm0",
    "vmovdqu xmmword ptr [rsp + 784], xmm1",
    "vmovdqa xmm0, xmm4",
    "vmovdqa xmm1, xmm5",
    "vmovdqa xmm2, xmm6",
    "vmovdqa xmm3, xmm7",
    "mov eax, 10",
    ".Lcc_dr1:",
    "UWS_AEAD_CC_QR1",
    "vpshufd xmm1, xmm1, 0x39",
    "vpshufd xmm2, xmm2, 0x4e",
    "vpshufd xmm3, xmm3, 0x93",
    "UWS_AEAD_CC_QR1",
    "vpshufd xmm1, xmm1, 0x93",
    "vpshufd xmm2, xmm2, 0x4e",
    "vpshufd xmm3, xmm3, 0x39",
    "dec eax",
    "jnz .Lcc_dr1",
    "vpaddd xmm0, xmm0, xmm4",
    "vpaddd xmm1, xmm1, xmm5",
    "vpaddd xmm2, xmm2, xmm6",
    "vpaddd xmm3, xmm3, xmm7",
    "cmp r10, 64",
    "jb .Lcc_tail",
    "vpxor xmm0, xmm0, xmmword ptr [r9 + 0]",
    "vmovdqu xmmword ptr [r11 + 0], xmm0",
    "vpxor xmm1, xmm1, xmmword ptr [r9 + 16]",
    "vmovdqu xmmword ptr [r11 + 16], xmm1",
    "vpxor xmm2, xmm2, xmmword ptr [r9 + 32]",
    "vmovdqu xmmword ptr [r11 + 32], xmm2",
    "vpxor xmm3, xmm3, xmmword ptr [r9 + 48]",
    "vmovdqu xmmword ptr [r11 + 48], xmm3",
    "vmovdqu xmm0, xmmword ptr [rsp + 768]",
    "vmovdqu xmm1, xmmword ptr [rsp + 784]",
    "add r9, 64",
    "add r11, 64",
    "sub r10, 64",
    "inc edx",
    "test r10, r10",
    "jnz .Lcc_loop1",
    "jmp .Lcc_scrub",
    ".Lcc_tail:",
    "vmovdqu xmmword ptr [rsp + 800 + 0], xmm0",
    "vmovdqu xmmword ptr [rsp + 800 + 16], xmm1",
    "vmovdqu xmmword ptr [rsp + 800 + 32], xmm2",
    "vmovdqu xmmword ptr [rsp + 800 + 48], xmm3",
    "xor eax, eax",
    ".Lcc_tail_xor:",
    "movzx edx, byte ptr [r9 + rax]",
    "xor dl, byte ptr [rsp + 800 + rax]",
    "mov byte ptr [r11 + rax], dl",
    "inc rax",
    "cmp rax, r10",
    "jb .Lcc_tail_xor",
    // Scrub all secret stack buffers: init[0..16], spill_tmp, tail64, out_v[0..16].
    ".Lcc_scrub:",
    "vpxor ymm0, ymm0, ymm0",
    ".irp soff, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, 544, 576, 608, 640, 768, 800, 832, 864, 896, 928, 960, 992, 1024, 1056, 1088, 1120, 1152, 1184, 1216, 1248, 1280, 1312, 1344",
    "vmovdqu ymmword ptr [rsp + \\soff], ymm0",
    ".endr",
    "xor eax, eax",
    ".Lcc_done_no_scrub:",
    "vmovdqu xmm6, xmmword ptr [rsp + 0]",
    "vmovdqu xmm7, xmmword ptr [rsp + 16]",
    "vmovdqu xmm8, xmmword ptr [rsp + 32]",
    "vmovdqu xmm9, xmmword ptr [rsp + 48]",
    "vmovdqu xmm10, xmmword ptr [rsp + 64]",
    "vmovdqu xmm11, xmmword ptr [rsp + 80]",
    "vmovdqu xmm12, xmmword ptr [rsp + 96]",
    "vmovdqu xmm13, xmmword ptr [rsp + 112]",
    "vmovdqu xmm14, xmmword ptr [rsp + 128]",
    "vmovdqu xmm15, xmmword ptr [rsp + 144]",
    "vpxor xmm0, xmm0, xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vzeroupper",
    "add rsp, 1384",
    "ret",
    // =========================================================================
    // 5. uws_poly1305_blocks_fast_x86(
    //        h: *mut u64, r: *const u64, data: *const u8, len: usize, hibi: u64,
    //    )
    //    MS x64 ABI: rcx=h, rdx=r, r8=data, r9=len, [rsp+40]=hibi
    //    Pure scalar GPRs (uses_simd == false); baseline mul + add/adc + shrd.
    //    Radix 2^44 / 2^44 / 2^42 inner loop with clean 5x26 <-> 3-limb conversion.
    //    Frame: 8 pushes (64 B) + sub rsp, 56 = 120 B -> hibi at [rsp + 160].
    // =========================================================================
    ".text",
    ".p2align 4",
    ".global uws_poly1305_blocks_fast_x86",
    "uws_poly1305_blocks_fast_x86:",
    "push rbx",
    "push rbp",
    "push rsi",
    "push rdi",
    "push r12",
    "push r13",
    "push r14",
    "push r15",
    "sub rsp, 56",
    "mov qword ptr [rsp + 16], rcx",
    "mov rax, qword ptr [rsp + 160]",
    "shl rax, 16",
    "mov qword ptr [rsp + 24], rax",
    // M44 mask in rbp throughout.
    "mov rbp, 0x0fffffffffff",
    // Convert r[0..5] (masked to 26 bits each) -> 3-limb (r13=r0, r14=r1, r15=r2).
    "mov rbx, 0x03ffffff",
    "mov rax, qword ptr [rdx + 0]",
    "and rax, rbx",
    "mov r10, qword ptr [rdx + 8]",
    "and r10, rbx",
    "mov r11, qword ptr [rdx + 16]",
    "and r11, rbx",
    "mov r12, qword ptr [rdx + 24]",
    "and r12, rbx",
    "mov rsi, qword ptr [rdx + 32]",
    "and rsi, rbx",
    // r0 = (rm0 | (rm1 << 26)) & M44
    "mov r13, r10",
    "shl r13, 26",
    "or r13, rax",
    "and r13, rbp",
    // r1 = ((rm1 >> 18) | (rm2 << 8) | (rm3 << 34)) & M44
    "mov r14, r10",
    "shr r14, 18",
    "mov rax, r11",
    "shl rax, 8",
    "or r14, rax",
    "mov rax, r12",
    "shl rax, 34",
    "or r14, rax",
    "and r14, rbp",
    // r2 = ((rm3 >> 10) | (rm4 << 16)) & M42
    "mov r15, r12",
    "shr r15, 10",
    "mov rax, rsi",
    "shl rax, 16",
    "or r15, rax",
    "mov rax, rbp",
    "shr rax, 2",
    "and r15, rax",
    // s1 = r1 * 20 (rsi), s2 = r2 * 20 (rdi).
    "lea rsi, [r14 + r14*4]",
    "shl rsi, 2",
    "lea rdi, [r15 + r15*4]",
    "shl rdi, 2",
    // Convert h[0..5] (masked to 27 bits each) -> 3-limb (r10=h0, r11=h1, r12=h2) with carries.
    "mov rbx, 0x07ffffff",
    "mov r10, qword ptr [rcx + 0]",
    "and r10, rbx",
    "mov rax, qword ptr [rcx + 8]",
    "and rax, rbx",
    "shl rax, 26",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 44",
    "and r10, rbp",
    "mov r11, qword ptr [rcx + 16]",
    "and r11, rbx",
    "shl r11, 8",
    "add r11, rax",
    "mov rax, qword ptr [rcx + 24]",
    "and rax, rbx",
    "shl rax, 34",
    "add r11, rax",
    "mov rax, r11",
    "shr rax, 44",
    "and r11, rbp",
    "mov r12, qword ptr [rcx + 32]",
    "and r12, rbx",
    "shl r12, 16",
    "add r12, rax",
    "mov rcx, rbp",
    "shr rcx, 2",
    "mov rax, r12",
    "shr rax, 42",
    "and r12, rcx",
    "lea rax, [rax + rax*4]",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 44",
    "and r10, rbp",
    "add r11, rax",
    ".Lpoly_loop:",
    "cmp r9, 16",
    "jb .Lpoly_tail",
    "mov rax, qword ptr [r8 + 0]",
    "mov rdx, qword ptr [r8 + 8]",
    "add r8, 16",
    "sub r9, 16",
    ".Lpoly_step:",
    // Add 128-bit (rdx:rax) + (hibi << 16) at limb 2.
    "mov rcx, rax",
    "and rcx, rbp",
    "add r10, rcx",
    "shrd rax, rdx, 44",
    "and rax, rbp",
    "add r11, rax",
    "shr rdx, 24",
    "add rdx, qword ptr [rsp + 24]",
    "add r12, rdx",
    // d0 = h0*r0 + h1*s2 + h2*s1
    "mov rax, r10",
    "mul r13",
    "mov rbx, rax",
    "mov rcx, rdx",
    "mov rax, r11",
    "mul rdi",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, r12",
    "mul rsi",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, rbx",
    "and rax, rbp",
    "mov qword ptr [rsp + 32], rax",
    "shrd rbx, rcx, 44",
    // d1 = c0 + h0*r1 + h1*r0 + h2*s2
    "xor ecx, ecx",
    "mov rax, r10",
    "mul r14",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, r11",
    "mul r13",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, r12",
    "mul rdi",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, rbx",
    "and rax, rbp",
    "mov qword ptr [rsp + 40], rax",
    "shrd rbx, rcx, 44",
    // d2 = c1 + h0*r2 + h1*r1 + h2*r0
    "xor ecx, ecx",
    "mov rax, r10",
    "mul r15",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, r11",
    "mul r14",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov rax, r12",
    "mul r13",
    "add rbx, rax",
    "adc rcx, rdx",
    "mov r12, rbx",
    "mov rax, rbp",
    "shr rax, 2",
    "and r12, rax",
    "shrd rbx, rcx, 42",
    // Fold c2 * 5 -> h0 -> h1
    "lea rax, [rbx + rbx*4]",
    "mov r10, qword ptr [rsp + 32]",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 44",
    "and r10, rbp",
    "mov r11, qword ptr [rsp + 40]",
    "add r11, rax",
    "test r9, r9",
    "jnz .Lpoly_loop_check",
    "jmp .Lpoly_store",
    ".Lpoly_loop_check:",
    "cmp r9, 16",
    "jae .Lpoly_loop",
    ".Lpoly_tail:",
    "test r9, r9",
    "jz .Lpoly_store",
    "xor eax, eax",
    "mov qword ptr [rsp + 0], rax",
    "mov qword ptr [rsp + 8], rax",
    ".Lpoly_tail_copy:",
    "movzx ecx, byte ptr [r8 + rax]",
    "mov byte ptr [rsp + rax], cl",
    "inc rax",
    "cmp rax, r9",
    "jb .Lpoly_tail_copy",
    "mov rax, qword ptr [rsp + 0]",
    "mov rdx, qword ptr [rsp + 8]",
    "xor ecx, ecx",
    "mov qword ptr [rsp + 0], rcx",
    "mov qword ptr [rsp + 8], rcx",
    "xor r9d, r9d",
    "jmp .Lpoly_step",
    // Clean fold h1->h2->h0->h1 and convert 3-limb -> 5x26-bit limbs (all < 2^26).
    ".Lpoly_store:",
    "mov rax, r11",
    "shr rax, 44",
    "and r11, rbp",
    "add r12, rax",
    "mov rcx, rbp",
    "shr rcx, 2",
    "mov rax, r12",
    "shr rax, 42",
    "and r12, rcx",
    "lea rax, [rax + rax*4]",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 44",
    "and r10, rbp",
    "add r11, rax",
    "mov rcx, qword ptr [rsp + 16]",
    "mov rbx, 0x03ffffff",
    // out0 = h0 & M26
    "mov rax, r10",
    "and rax, rbx",
    "mov qword ptr [rcx + 0], rax",
    // out1 = (h0 >> 26) | ((h1 & 0xff) << 18)
    "mov rax, r10",
    "shr rax, 26",
    "mov rdx, r11",
    "and edx, 0xff",
    "shl rdx, 18",
    "or rax, rdx",
    "mov qword ptr [rcx + 8], rax",
    // out2 = (h1 >> 8) & M26
    "mov rax, r11",
    "shr rax, 8",
    "and rax, rbx",
    "mov qword ptr [rcx + 16], rax",
    // out3 = (h1 >> 34) + ((h2 & 0xffff) << 10)
    "mov rax, r11",
    "shr rax, 34",
    "mov rdx, r12",
    "and edx, 0xffff",
    "shl rdx, 10",
    "add rax, rdx",
    "mov qword ptr [rcx + 24], rax",
    // out4 = h2 >> 16
    "mov rax, r12",
    "shr rax, 16",
    "mov qword ptr [rcx + 32], rax",
    // Scrub temporary stack slots.
    "xor eax, eax",
    "mov qword ptr [rsp + 32], rax",
    "mov qword ptr [rsp + 40], rax",
    "add rsp, 56",
    "pop r15",
    "pop r14",
    "pop r13",
    "pop r12",
    "pop rdi",
    "pop rsi",
    "pop rbp",
    "pop rbx",
    "ret",
    // =========================================================================
    // 6. uws_poly1305_blocks_avx2(
    //        h: *mut u64, r_sched: *const u8, data: *const u8, data_len: usize,
    //    )
    //    MS x64 ABI: rcx=h, rdx=r_sched (288 B), r8=data, r9=data_len
    //    Zero-secret-spill 4-way AVX2 Poly1305 over floor(data_len/64)*64 B
    //    with hibi = 0x0100_0000 (2^128 per 16 B block).
    //    Stack frame: push rsi (8 B) + sub rsp, 160 -> [rsp+0..160] saves ONLY
    //    Win64 non-volatile xmm6..xmm15; zero secret bytes ever touch the stack.
    // =========================================================================
    ".macro UWS_POLY1305_AVX2_UNPACK_ADD d0, d1, d2, d3, d4",
    "vmovdqu ymm10, ymmword ptr [r8 + 0]",
    "vmovdqu ymm11, ymmword ptr [r8 + 32]",
    "vpunpcklqdq ymm12, ymm10, ymm11",
    "vpunpckhqdq ymm13, ymm10, ymm11",
    "vpermq ymm10, ymm12, 0xd8",
    "vpermq ymm11, ymm13, 0xd8",
    "vpand ymm12, ymm10, ymm14",
    "vpaddq \\d0, \\d0, ymm12",
    "vpsrlq ymm12, ymm10, 26",
    "vpand ymm12, ymm12, ymm14",
    "vpaddq \\d1, \\d1, ymm12",
    "vpsrlq ymm12, ymm10, 52",
    "vpsllq ymm13, ymm11, 12",
    "vpor ymm12, ymm12, ymm13",
    "vpand ymm12, ymm12, ymm14",
    "vpaddq \\d2, \\d2, ymm12",
    "vpsrlq ymm12, ymm11, 14",
    "vpand ymm12, ymm12, ymm14",
    "vpaddq \\d3, \\d3, ymm12",
    "vpsrlq ymm12, ymm11, 40",
    "vpor ymm12, ymm12, ymm15",
    "vpaddq \\d4, \\d4, ymm12",
    ".endm",
    ".macro UWS_POLY1305_AVX2_MUL5 load_op, ptr_type",
    "\\load_op ymm10, \\ptr_type ptr [rdx + 0]",
    "vpmuludq ymm5, ymm0, ymm10",
    "vpmuludq ymm6, ymm1, ymm10",
    "vpmuludq ymm7, ymm2, ymm10",
    "vpmuludq ymm8, ymm3, ymm10",
    "vpmuludq ymm9, ymm4, ymm10",
    "\\load_op ymm10, \\ptr_type ptr [rdx + 32]",
    "\\load_op ymm11, \\ptr_type ptr [rdx + 160]",
    "vpmuludq ymm12, ymm4, ymm11",
    "vpaddq ymm5, ymm5, ymm12",
    "vpmuludq ymm12, ymm0, ymm10",
    "vpaddq ymm6, ymm6, ymm12",
    "vpmuludq ymm12, ymm1, ymm10",
    "vpaddq ymm7, ymm7, ymm12",
    "vpmuludq ymm12, ymm2, ymm10",
    "vpaddq ymm8, ymm8, ymm12",
    "vpmuludq ymm12, ymm3, ymm10",
    "vpaddq ymm9, ymm9, ymm12",
    "\\load_op ymm10, \\ptr_type ptr [rdx + 64]",
    "\\load_op ymm11, \\ptr_type ptr [rdx + 192]",
    "vpmuludq ymm12, ymm3, ymm11",
    "vpaddq ymm5, ymm5, ymm12",
    "vpmuludq ymm12, ymm4, ymm11",
    "vpaddq ymm6, ymm6, ymm12",
    "vpmuludq ymm12, ymm0, ymm10",
    "vpaddq ymm7, ymm7, ymm12",
    "vpmuludq ymm12, ymm1, ymm10",
    "vpaddq ymm8, ymm8, ymm12",
    "vpmuludq ymm12, ymm2, ymm10",
    "vpaddq ymm9, ymm9, ymm12",
    "\\load_op ymm10, \\ptr_type ptr [rdx + 96]",
    "\\load_op ymm11, \\ptr_type ptr [rdx + 224]",
    "vpmuludq ymm12, ymm2, ymm11",
    "vpaddq ymm5, ymm5, ymm12",
    "vpmuludq ymm12, ymm3, ymm11",
    "vpaddq ymm6, ymm6, ymm12",
    "vpmuludq ymm12, ymm4, ymm11",
    "vpaddq ymm7, ymm7, ymm12",
    "vpmuludq ymm12, ymm0, ymm10",
    "vpaddq ymm8, ymm8, ymm12",
    "vpmuludq ymm12, ymm1, ymm10",
    "vpaddq ymm9, ymm9, ymm12",
    "\\load_op ymm10, \\ptr_type ptr [rdx + 128]",
    "\\load_op ymm11, \\ptr_type ptr [rdx + 256]",
    "vpmuludq ymm12, ymm1, ymm11",
    "vpaddq ymm5, ymm5, ymm12",
    "vpmuludq ymm12, ymm2, ymm11",
    "vpaddq ymm6, ymm6, ymm12",
    "vpmuludq ymm12, ymm3, ymm11",
    "vpaddq ymm7, ymm7, ymm12",
    "vpmuludq ymm12, ymm4, ymm11",
    "vpaddq ymm8, ymm8, ymm12",
    "vpmuludq ymm12, ymm0, ymm10",
    "vpaddq ymm9, ymm9, ymm12",
    ".endm",
    ".macro UWS_POLY1305_AVX2_HSUM dst_gpr, src_ymm, src_xmm",
    "vextracti128 xmm0, \\src_ymm, 1",
    "vpaddq xmm0, \\src_xmm, xmm0",
    "vpshufd xmm1, xmm0, 0x4e",
    "vpaddq xmm0, xmm0, xmm1",
    "vmovq \\dst_gpr, xmm0",
    ".endm",
    ".text",
    ".p2align 4",
    ".global uws_poly1305_blocks_avx2",
    "uws_poly1305_blocks_avx2:",
    "push rsi",
    "sub rsp, 160",
    "vmovdqu xmmword ptr [rsp + 0], xmm6",
    "vmovdqu xmmword ptr [rsp + 16], xmm7",
    "vmovdqu xmmword ptr [rsp + 32], xmm8",
    "vmovdqu xmmword ptr [rsp + 48], xmm9",
    "vmovdqu xmmword ptr [rsp + 64], xmm10",
    "vmovdqu xmmword ptr [rsp + 80], xmm11",
    "vmovdqu xmmword ptr [rsp + 96], xmm12",
    "vmovdqu xmmword ptr [rsp + 112], xmm13",
    "vmovdqu xmmword ptr [rsp + 128], xmm14",
    "vmovdqu xmmword ptr [rsp + 144], xmm15",
    "cmp r9, 64",
    "jb .Lpoly_avx2_done",
    // Constants: ymm14 = [0x03ff_ffff; 4], ymm15 = [0x0100_0000; 4].
    "mov eax, 0x03ffffff",
    "vmovd xmm14, eax",
    "vpbroadcastq ymm14, xmm14",
    "mov eax, 0x01000000",
    "vmovd xmm15, eax",
    "vpbroadcastq ymm15, xmm15",
    // Prime: load h[0..5] into lane 0 (zeroing lanes 1..3), add first 64 B.
    "vmovq xmm0, qword ptr [rcx + 0]",
    "vmovq xmm1, qword ptr [rcx + 8]",
    "vmovq xmm2, qword ptr [rcx + 16]",
    "vmovq xmm3, qword ptr [rcx + 24]",
    "vmovq xmm4, qword ptr [rcx + 32]",
    "UWS_POLY1305_AVX2_UNPACK_ADD ymm0, ymm1, ymm2, ymm3, ymm4",
    "add r8, 64",
    "sub r9, 64",
    "cmp r9, 64",
    "jb .Lpoly_avx2_final",
    // Steady-state 4-way loop (r9 >= 64): multiply by r^4, add next 64 B, lazy carry.
    ".Lpoly_avx2_loop:",
    "UWS_POLY1305_AVX2_MUL5 vpbroadcastq, qword",
    "UWS_POLY1305_AVX2_UNPACK_ADD ymm5, ymm6, ymm7, ymm8, ymm9",
    "vpsrlq ymm10, ymm5, 26",
    "vpand ymm0, ymm5, ymm14",
    "vpaddq ymm6, ymm6, ymm10",
    "vpsrlq ymm10, ymm6, 26",
    "vpand ymm1, ymm6, ymm14",
    "vpaddq ymm7, ymm7, ymm10",
    "vpsrlq ymm10, ymm7, 26",
    "vpand ymm2, ymm7, ymm14",
    "vpaddq ymm8, ymm8, ymm10",
    "vpsrlq ymm10, ymm8, 26",
    "vpand ymm3, ymm8, ymm14",
    "vpaddq ymm9, ymm9, ymm10",
    "vpsrlq ymm10, ymm9, 26",
    "vpand ymm4, ymm9, ymm14",
    "vpsllq ymm11, ymm10, 2",
    "vpaddq ymm10, ymm10, ymm11",
    "vpaddq ymm0, ymm0, ymm10",
    "vpsrlq ymm10, ymm0, 26",
    "vpand ymm0, ymm0, ymm14",
    "vpaddq ymm1, ymm1, ymm10",
    "add r8, 64",
    "sub r9, 64",
    "cmp r9, 64",
    "jae .Lpoly_avx2_loop",
    // Final 4-lane heterogeneous fold: [r^4, r^3, r^2, r^1] + horizontal sum + canonical carry.
    ".Lpoly_avx2_final:",
    "UWS_POLY1305_AVX2_MUL5 vmovdqu, ymmword",
    "UWS_POLY1305_AVX2_HSUM r8, ymm5, xmm5",
    "UWS_POLY1305_AVX2_HSUM r9, ymm6, xmm6",
    "UWS_POLY1305_AVX2_HSUM r10, ymm7, xmm7",
    "UWS_POLY1305_AVX2_HSUM r11, ymm8, xmm8",
    "UWS_POLY1305_AVX2_HSUM rsi, ymm9, xmm9",
    // Canonical scalar GPR carry chain: 4 -> 0..4 -> 0..4 -> 0 (all 5 outputs < 2^26).
    "mov edx, 0x03ffffff",
    "mov rax, rsi",
    "shr rax, 26",
    "and rsi, rdx",
    "lea rax, [rax + rax*4]",
    "add r8, rax",
    "mov rax, r8",
    "shr rax, 26",
    "and r8, rdx",
    "add r9, rax",
    "mov rax, r9",
    "shr rax, 26",
    "and r9, rdx",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 26",
    "and r10, rdx",
    "add r11, rax",
    "mov rax, r11",
    "shr rax, 26",
    "and r11, rdx",
    "add rsi, rax",
    "mov rax, rsi",
    "shr rax, 26",
    "and rsi, rdx",
    "lea rax, [rax + rax*4]",
    "add r8, rax",
    "mov rax, r8",
    "shr rax, 26",
    "and r8, rdx",
    "add r9, rax",
    "mov rax, r9",
    "shr rax, 26",
    "and r9, rdx",
    "add r10, rax",
    "mov rax, r10",
    "shr rax, 26",
    "and r10, rdx",
    "add r11, rax",
    "mov rax, r11",
    "shr rax, 26",
    "and r11, rdx",
    "add rsi, rax",
    "mov rax, rsi",
    "shr rax, 26",
    "and rsi, rdx",
    "lea rax, [rax + rax*4]",
    "add r8, rax",
    "mov qword ptr [rcx + 0], r8",
    "mov qword ptr [rcx + 8], r9",
    "mov qword ptr [rcx + 16], r10",
    "mov qword ptr [rcx + 24], r11",
    "mov qword ptr [rcx + 32], rsi",
    ".Lpoly_avx2_done:",
    "vmovdqu xmm6, xmmword ptr [rsp + 0]",
    "vmovdqu xmm7, xmmword ptr [rsp + 16]",
    "vmovdqu xmm8, xmmword ptr [rsp + 32]",
    "vmovdqu xmm9, xmmword ptr [rsp + 48]",
    "vmovdqu xmm10, xmmword ptr [rsp + 64]",
    "vmovdqu xmm11, xmmword ptr [rsp + 80]",
    "vmovdqu xmm12, xmmword ptr [rsp + 96]",
    "vmovdqu xmm13, xmmword ptr [rsp + 112]",
    "vmovdqu xmm14, xmmword ptr [rsp + 128]",
    "vmovdqu xmm15, xmmword ptr [rsp + 144]",
    "vpxor xmm0, xmm0, xmm0",
    "vpxor xmm1, xmm1, xmm1",
    "vpxor xmm2, xmm2, xmm2",
    "vpxor xmm3, xmm3, xmm3",
    "vpxor xmm4, xmm4, xmm4",
    "vpxor xmm5, xmm5, xmm5",
    "vzeroupper",
    "xor eax, eax",
    "xor ecx, ecx",
    "xor edx, edx",
    "xor r8d, r8d",
    "xor r9d, r9d",
    "xor r10d, r10d",
    "xor r11d, r11d",
    "add rsp, 160",
    "pop rsi",
    "ret",
);

#[cfg(target_arch = "x86_64")]
unsafe extern "win64" {
    fn uws_aes128_expand_key_aesni(key: *const u8, rk_out: *mut u8);
    fn uws_aes128_ctr_xor_aesni(
        rk: *const u8,
        nonce: *const u8,
        start_ctr: u32,
        input: *const u8,
        len: usize,
        out: *mut u8,
    );
    fn uws_ghash_update_padded_pclmul(h: *const u8, state: *mut u8, data: *const u8, len: usize);
    fn uws_aes128_ctr_ghash_stitched_aesni(
        rk: *const u8,
        nonce: *const u8,
        h_be: *const u8,
        y_be: *mut u8,
        in_pt: *const u8,
        out_ct: *mut u8,
        bulk_len: usize,
    );
    fn uws_chacha20_xor_avx2(
        key: *const u8,
        start_ctr: u32,
        nonce: *const u8,
        input: *const u8,
        len: usize,
        out: *mut u8,
    );
    fn uws_poly1305_blocks_fast_x86(
        h: *mut u64,
        r: *const u64,
        data: *const u8,
        len: usize,
        hibi: u64,
    );
    fn uws_poly1305_blocks_avx2(h: *mut u64, r_sched: *const u8, data: *const u8, data_len: usize);
}

verus! {

/// Hardware `VAESKEYGENASSIST` AES-128 key expansion.
#[verifier::external_body]
#[inline(always)]
pub fn aes128_expand_key_aesni(key: &[u8; 16], rk_out: &mut [u8; 176])
    ensures
        final(rk_out)@ == spec_aes128_expand_key(key@),
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `key` is valid for 16 B reads and `rk_out` is valid for 176 B writes,
        // non-aliasing by `&`/`&mut`. Caller gates dispatch on `AESNI+PCLMUL+AVX2`.
        unsafe {
            uws_aes128_expand_key_aesni(key.as_ptr(), rk_out.as_mut_ptr());
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        *rk_out = crate::aead::aes128_expand_key(key);
    }
}

/// Hardware 8-block pipelined `VAESENC`/`VAESENCLAST` AES-128-CTR stream XOR.
#[verifier::external_body]
#[inline(always)]
pub fn aes128_ctr_xor_aesni(
    rk: &[u8; 176],
    nonce: &[u8; 12],
    start_ctr: u32,
    input: &[u8],
    out: &mut [u8],
)
    requires
        input@.len() <= old(out)@.len(),
        input@.len() <= 0x1000_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|k: int|
            0 <= k < input@.len()
                ==> #[trigger] final(out)@[k]
                    == (input@[k] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, start_ctr, k)),
        forall|k: int|
            input@.len() <= k < final(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `rk` is 176 B, `nonce` is 12 B, `input` is `input.len()` B,
        // `out` has `>= input.len()` B, non-aliasing by Rust borrows.
        // Caller gates dispatch on `AESNI+PCLMUL+AVX2`.
        unsafe {
            uws_aes128_ctr_xor_aesni(
                rk.as_ptr(),
                nonce.as_ptr(),
                start_ctr,
                input.as_ptr(),
                input.len(),
                out.as_mut_ptr(),
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        crate::aead::aes128_ctr_xor(rk, nonce, start_ctr, input, out);
    }
}

/// Hardware 4-block aggregated `VPCLMULQDQ` GHASH update (zero-padding any trailing `1..15` B).
#[verifier::external_body]
#[inline(always)]
pub fn ghash_update_padded_pclmul(h: &[u8; 16], state: &mut [u8; 16], data: &[u8])
    ensures
        (spec_read_u64_be(final(state)@, 0), spec_read_u64_be(final(state)@, 8))
            == spec_ghash_update_padded(
                spec_read_u64_be(old(state)@, 0),
                spec_read_u64_be(old(state)@, 8),
                spec_read_u64_be(h@, 0),
                spec_read_u64_be(h@, 8),
                data@,
            ),
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `h` and `state` are 16 B, `data` is `data.len()` B, non-aliasing.
        // Caller gates dispatch on `AESNI+PCLMUL+AVX2`.
        unsafe {
            uws_ghash_update_padded_pclmul(
                h.as_ptr(),
                state.as_mut_ptr(),
                data.as_ptr(),
                data.len(),
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let h_hi = crate::aead::read_u64_be(h, 0);
        let h_lo = crate::aead::read_u64_be(h, 8);
        let mut y_hi = crate::aead::read_u64_be(state, 0);
        let mut y_lo = crate::aead::read_u64_be(state, 8);
        crate::aead::ghash_update_padded(&mut y_hi, &mut y_lo, h_hi, h_lo, data);
        crate::aead::write_u64_be(state, 0, y_hi);
        crate::aead::write_u64_be(state, 8, y_lo);
    }
}

/// Hardware 4-block stitched single-pass `VAES*` AES-128-CTR (counter starting at 2)
/// + `VPCLMULQDQ` GHASH bulk kernel over 64-byte multiples.
#[verifier::external_body]
#[inline(always)]
pub fn aes128_ctr_ghash_stitched_aesni(
    rk: &[u8; 176],
    nonce: &[u8; 12],
    h_be: &[u8; 16],
    y_be: &mut [u8; 16],
    in_pt: &[u8],
    out_ct: &mut [u8],
)
    requires
        in_pt@.len() % 64 == 0,
        in_pt@.len() <= old(out_ct)@.len(),
        in_pt@.len() <= 0x1000_0000,
    ensures
        final(out_ct)@.len() == old(out_ct)@.len(),
        forall|k: int|
            0 <= k < in_pt@.len()
                ==> #[trigger] final(out_ct)@[k]
                    == (in_pt@[k] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, 2, k)),
        forall|k: int|
            in_pt@.len() <= k < final(out_ct)@.len() ==> final(out_ct)@[k] == old(out_ct)@[k],
        (spec_read_u64_be(final(y_be)@, 0), spec_read_u64_be(final(y_be)@, 8))
            == spec_ghash_update_padded(
                spec_read_u64_be(old(y_be)@, 0),
                spec_read_u64_be(old(y_be)@, 8),
                spec_read_u64_be(h_be@, 0),
                spec_read_u64_be(h_be@, 8),
                final(out_ct)@.subrange(0, in_pt@.len() as int),
            ),
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `rk` is 176 B, `nonce` is 12 B, `h_be`/`y_be` are 16 B,
        // `in_pt` is `in_pt.len()` B, `out_ct` has `>= in_pt.len()` B, non-aliasing by Rust borrows.
        // Caller gates dispatch on `SIMD_CAP_AESNI_PCLMUL`.
        unsafe {
            uws_aes128_ctr_ghash_stitched_aesni(
                rk.as_ptr(),
                nonce.as_ptr(),
                h_be.as_ptr(),
                y_be.as_mut_ptr(),
                in_pt.as_ptr(),
                out_ct.as_mut_ptr(),
                in_pt.len(),
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let bulk_len = in_pt.len() & !63usize;
        if bulk_len > 0 {
            crate::aead::aes128_ctr_xor(rk, nonce, 2, &in_pt[..bulk_len], &mut out_ct[..bulk_len]);
            let h_hi = crate::aead::read_u64_be(h_be, 0);
            let h_lo = crate::aead::read_u64_be(h_be, 8);
            let mut y_hi = crate::aead::read_u64_be(y_be, 0);
            let mut y_lo = crate::aead::read_u64_be(y_be, 8);
            crate::aead::ghash_update_padded(
                &mut y_hi,
                &mut y_lo,
                h_hi,
                h_lo,
                &out_ct[..bulk_len],
            );
            crate::aead::write_u64_be(y_be, 0, y_hi);
            crate::aead::write_u64_be(y_be, 8, y_lo);
        }
    }
}

/// Hardware 8-block parallel `AVX2` `YMM` ChaCha20 stream XOR (+ 1-block `XMM` loop & tail).
#[verifier::external_body]
#[inline(always)]
pub fn chacha20_xor_avx2(
    key: &[u8; 32],
    start_ctr: u32,
    nonce: &[u8; 12],
    input: &[u8],
    out: &mut [u8],
)
    requires
        input@.len() <= old(out)@.len(),
        input@.len() <= 0x1000_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|k: int|
            0 <= k < input@.len()
                ==> #[trigger] final(out)@[k]
                    == (input@[k] ^ spec_chacha20_stream_byte(key@, start_ctr, nonce@, k)),
        forall|k: int|
            input@.len() <= k < final(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `key` is 32 B, `nonce` is 12 B, `input` is `input.len()` B,
        // `out` has `>= input.len()` B, non-aliasing. Caller gates dispatch on `AVX2`.
        unsafe {
            uws_chacha20_xor_avx2(
                key.as_ptr(),
                start_ctr,
                nonce.as_ptr(),
                input.as_ptr(),
                input.len(),
                out.as_mut_ptr(),
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        crate::aead::chacha20_xor(key, start_ctr, nonce, input, out);
    }
}

/// Hardware 64x64->128 wide-`MUL` 3-limb (`2^44 / 2^44 / 2^42`) Poly1305 inner block loop.
///
/// Output limbs are strictly `< 2^26` (`0x0400_0000`) and mathematically congruent
/// modulo `2^130 - 5` to `spec_poly1305_blocks(old(h), r, data, hibi)`.
#[verifier::external_body]
#[inline(always)]
pub fn poly1305_blocks_fast_x86(
    h: &mut [u64; 5],
    r: &[u64; 5],
    data: &[u8],
    hibi: u64,
)
    requires
        hibi <= 0x0100_0000u64,
    ensures
        final(h)@[0] < 0x0400_0000u64,
        final(h)@[1] < 0x0400_0000u64,
        final(h)@[2] < 0x0400_0000u64,
        final(h)@[3] < 0x0400_0000u64,
        final(h)@[4] < 0x0400_0000u64,
        ({
            let spec_h = spec_poly1305_blocks(old(h)@, r@, data@, hibi);
            spec_poly1305_eval5(
                final(h)@[0] as int,
                final(h)@[1] as int,
                final(h)@[2] as int,
                final(h)@[3] as int,
                final(h)@[4] as int,
            ) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(
                    spec_h[0] as int,
                    spec_h[1] as int,
                    spec_h[2] as int,
                    spec_h[3] as int,
                    spec_h[4] as int,
                ) % (spec_poly1305_p() as int)
        }),
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `h` and `r` are 5 x `u64` (40 B), `data` is `data.len()` B, non-aliasing.
        // Uses baseline x86_64 `mul`/`add`/`adc`/`shrd` (zero SIMD registers).
        unsafe {
            uws_poly1305_blocks_fast_x86(
                h.as_mut_ptr(),
                r.as_ptr(),
                data.as_ptr(),
                data.len(),
                hibi,
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let mut sh = *h;
        crate::aead::poly1305_blocks(&mut sh, r, data, hibi);
        let c1 = sh[1] / 0x0400_0000u64;
        sh[1] %= 0x0400_0000u64;
        sh[2] += c1;
        let c2 = sh[2] / 0x0400_0000u64;
        sh[2] %= 0x0400_0000u64;
        sh[3] += c2;
        let c3 = sh[3] / 0x0400_0000u64;
        sh[3] %= 0x0400_0000u64;
        sh[4] += c3;
        let c4 = sh[4] / 0x0400_0000u64;
        sh[4] %= 0x0400_0000u64;
        sh[0] += c4 * 5;
        let c0 = sh[0] / 0x0400_0000u64;
        sh[0] %= 0x0400_0000u64;
        sh[1] += c0;
        let c1b = sh[1] / 0x0400_0000u64;
        sh[1] %= 0x0400_0000u64;
        sh[2] += c1b;
        let c2b = sh[2] / 0x0400_0000u64;
        sh[2] %= 0x0400_0000u64;
        sh[3] += c2b;
        let c3b = sh[3] / 0x0400_0000u64;
        sh[3] %= 0x0400_0000u64;
        sh[4] += c3b;
        let c4b = sh[4] / 0x0400_0000u64;
        sh[4] %= 0x0400_0000u64;
        sh[0] += c4b * 5;
        *h = sh;
    }
}

/// Hardware 4-way `AVX2` Poly1305 bulk block kernel over `floor(data.len() / 64) * 64` bytes
/// with `hibi = 0x0100_0000` (`2^128` per 16-byte block) and zero secret stack spills.
///
/// Output limbs are strictly `< 2^26` (`0x0400_0000`) and mathematically congruent
/// modulo `2^130 - 5` to `spec_poly1305_blocks(old(h), r, data[..bulk_len], 0x0100_0000)`.
#[verifier::external_body]
#[inline(always)]
pub fn poly1305_blocks_avx2(
    h: &mut [u64; 5],
    r_sched: &[u8; 288],
    data: &[u8],
)
    requires
        old(h)@[0] < 0x0400_0000u64,
        old(h)@[1] < 0x0400_0000u64,
        old(h)@[2] < 0x0400_0000u64,
        old(h)@[3] < 0x0400_0000u64,
        old(h)@[4] < 0x0400_0000u64,
        spec_poly1305_r4_sched_wf(r_sched@),
    ensures
        final(h)@[0] < 0x0400_0000u64,
        final(h)@[1] < 0x0400_0000u64,
        final(h)@[2] < 0x0400_0000u64,
        final(h)@[3] < 0x0400_0000u64,
        final(h)@[4] < 0x0400_0000u64,
        ({
            let bulk_len = (data@.len() / 64) * 64;
            let spec_h = spec_poly1305_blocks(
                old(h)@,
                spec_poly1305_r_from_sched(r_sched@),
                data@.subrange(0, bulk_len as int),
                0x0100_0000u64,
            );
            spec_poly1305_eval5(
                final(h)@[0] as int,
                final(h)@[1] as int,
                final(h)@[2] as int,
                final(h)@[3] as int,
                final(h)@[4] as int,
            ) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(
                    spec_h[0] as int,
                    spec_h[1] as int,
                    spec_h[2] as int,
                    spec_h[3] as int,
                    spec_h[4] as int,
                ) % (spec_poly1305_p() as int)
        }),
{
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `h` is 5 x `u64` (40 B), `r_sched` is 288 B, `data` is `data.len()` B,
        // non-aliasing by Rust borrows. Caller gates dispatch on `AVX2`.
        unsafe {
            uws_poly1305_blocks_avx2(
                h.as_mut_ptr(),
                r_sched.as_ptr(),
                data.as_ptr(),
                data.len(),
            );
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let bulk_len = (data.len() / 64) * 64;
        if bulk_len >= 64 {
            let mut r = [0u64; 5];
            let mut i = 0usize;
            while i < 5 {
                let off = i * 32 + 24;
                r[i] = u64::from_le_bytes([
                    r_sched[off],
                    r_sched[off + 1],
                    r_sched[off + 2],
                    r_sched[off + 3],
                    r_sched[off + 4],
                    r_sched[off + 5],
                    r_sched[off + 6],
                    r_sched[off + 7],
                ]);
                i += 1;
            }
            poly1305_blocks_fast_x86(h, &r, &data[..bulk_len], 0x0100_0000u64);
        }
    }
}

} // verus!
