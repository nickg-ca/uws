//! Prologue, setup (`nonce_rk0`, constants, `H^1..H^4`), and epilogue proofs for
//! `uws_aes128_ctr_ghash_stitched_aesni` (`2,371` bytes).

use vstd::prelude::*;

verus! {

use crate::aes_gcm_stitched_isa::{
    AES_GCM_STITCHED_LEN, lemma_decode_step_and_r11_neg64, lemma_stitched_ghash_kmul_set,
    lemma_stitched_ghash_prep, lemma_stitched_ghash_reduce, lemma_vmovdqu_load128_xmm,
};
use crate::aes_gcm_stitched_steps::{
    lemma_stitched_restore_xmm, lemma_stitched_save_xmm, lemma_stitched_zero_scratch_and_xmm,
    spec_be_block_to_pair, spec_nonce_rk0,
};
use crate::decode_lemmas::{
    lemma_decode_mov_abs_ri64, lemma_decode_mov_ri32, lemma_decode_mov_rm64_rsp_disp32,
    lemma_decode_pop_r64, lemma_decode_push_r64, lemma_decode_ret, lemma_decode_xor_rr32,
    lemma_read_u32_le_bytes, lemma_read_u64_le_bytes, spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R11, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP,
    lemma_exec_seq, lemma_exec_snoc, lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans,
    lemma_mem_eq_outside_write_u64, lemma_mem_read_u64_frame, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, lemma_read_write_mem64_disjoint,
    lemma_read_write_mem64_same, lemma_step_alu_reg_dst, lemma_step_mov_ri, lemma_step_mov_rm64,
    lemma_step_pop_reg, lemma_step_push_reg, lemma_step_ret, spec_exec_n_from, spec_mem_bytes,
    spec_mem_eq_outside, spec_mem_range_readable, spec_mem_range_writable, spec_mem_zeroed,
    spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64,
    win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq, ymm_upper_zeroed, ymm_volatile_zeroed,
};
use crate::ghash::{
    lemma_bswap128_eq_be_pair, lemma_ghash_sext_u8_small_eq, lemma_ghash_vex_bits,
    lemma_u64_byte_eq_shift, lemma_vmovq_to_xmm_pair, lemma_vpshufb_128_low,
    lemma_vpunpcklqdq_xmm_pair, spec_bswap128_mask, spec_ghash_prep, spec_ghash_reduce_parts,
    spec_kmul_parts, spec_pair_to_xmm,
};
use crate::kernel_bytes::UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_step_addsub_rsp_imm32, lemma_decode_step_cmp_r64_imm, lemma_decode_step_jcc,
    lemma_decode_vex2_bin_rr, lemma_decode_vex2_vmovdqu_load_base,
    lemma_decode_vex2_vmovdqu_store_rsp, lemma_decode_vex3_bin_rr, lemma_decode_vex3_vmovdqu_base,
    lemma_decode_vex_mov_gpr_to_xmm, lemma_decode_vex_mov_mem_to_xmm, lemma_decode_vzeroupper,
    lemma_mem_bytes_eq_of_outside, lemma_mem_range_no_sink_subrange,
    lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff, lemma_read_write_ymm_same,
    lemma_sext_u32_small_eq,
    lemma_step_simd_bin_rr, lemma_step_vmovd_to_xmm_mem, lemma_step_vmovdqu_load,
    lemma_step_vmovdqu_store, lemma_step_vmovq_to_xmm_mem, lemma_step_vmovq_to_xmm_reg,
    lemma_step_vzeroupper, lemma_write_ymm_preserves_other_xmm, spec_mem_range_writable_ns,
    spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{
    SimdAluOp, spec_eval_simd_bin, spec_zero_upper_32,
};

/// Precomputed reflected powers `(H^1_prep, H^2_prep, H^3_prep, H^4_prep)` of `h = (h_lo, h_hi)`.
#[verifier::opaque]
pub open spec fn spec_stitched_h_powers(
    h: (u64, u64),
) -> ((u64, u64), (u64, u64), (u64, u64), (u64, u64)) {
    let h1p = spec_ghash_prep(h);
    let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
    let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
    let h2p = spec_ghash_prep(h2);
    let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
    let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
    let h3p = spec_ghash_prep(h3);
    let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
    let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
    let h4p = spec_ghash_prep(h4);
    (h1p, h2p, h3p, h4p)
}

/// Prologue `[0..19)` (`0x000..0x080`, or jump to `0x8ac` when `bulk_len < 64`).
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_prologue_save_and_guard(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    entry_rsp: u64,
    in_ptr: u64,
    out_ptr: u64,
    bulk_len: usize,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= 19,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base,
        spec_reg64(s0, REG_RSP) == entry_rsp,
        entry_rsp as nat >= 264,
        entry_rsp as nat + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (entry_rsp - 264) as u64, 328),
        spec_mem_range_writable_ns(s0, (entry_rsp - 264) as u64, 264),
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x28) as u64) == in_ptr,
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x30) as u64) == out_ptr,
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x38) as u64) == bulk_len as u64,
    ensures
        ({
            let frame = (entry_rsp - 264) as u64;
            let aligned = ((bulk_len as nat) / 64) * 64;
            spec_exec_n_from(code, code_base, exts, 0, s0, 19) == Some(sf)
                && sf.regs.len() == 128
                && sf.ymm == s0.ymm
                && spec_perms_eq(s0, sf)
                && spec_reg64(sf, REG_RSP) == frame
                && spec_reg64(sf, REG_RSI) == in_ptr
                && spec_reg64(sf, REG_RDI) == out_ptr
                && spec_reg64(sf, REG_R11) == aligned as u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RSP && r != REG_RSI && r != REG_RDI && r != REG_R11
                    ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside(s0.mem, sf.mem, frame, 264)
                && spec_read_u64_mem(sf.mem, (entry_rsp - 8) as u64) == spec_reg64(s0, REG_RSI)
                && spec_read_u64_mem(sf.mem, (entry_rsp - 16) as u64) == spec_reg64(s0, REG_RDI)
                && (forall|r: u8| 6 <= r < 16u8 ==>
                    spec_mem_bytes(sf.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r))
                && sf.rip == (if aligned < 64 { code_base.wrapping_add(0x8acu64) } else { code_base.wrapping_add(0x080u64) })
        }),
{
    let frame = (entry_rsp - 264) as u64;
    let aligned: u64 = (((bulk_len as u64) / 64u64) * 64u64) as u64;
    // [0] push rsi (0x000, 1 B)
    assert(code[0] == 0x56u8);
    lemma_mem_range_writable_subrange(s0, frame, 264, (entry_rsp - 8) as u64, 8);
    lemma_decode_push_r64(code, 0, s0.rip, REG_RSI);
    let s1 = lemma_step_push_reg(code, code_base, exts[0], s0, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s0, s1, 0);
    lemma_mem_eq_outside_write_u64(s0.mem, (entry_rsp - 8) as u64, spec_reg64(s0, REG_RSI), frame, 264);
    lemma_read_write_mem64_same(s0.mem, (entry_rsp - 8) as u64, spec_reg64(s0, REG_RSI));
    // [1] push rdi (0x001, 1 B)
    assert(code[1] == 0x57u8);
    lemma_mem_range_writable_subrange(s1, frame, 264, (entry_rsp - 16) as u64, 8);
    lemma_decode_push_r64(code, 1, s1.rip, REG_RDI);
    let s2 = lemma_step_push_reg(code, code_base, exts[1], s1, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);
    lemma_mem_eq_outside_write_u64(s1.mem, (entry_rsp - 16) as u64, spec_reg64(s0, REG_RDI), frame, 264);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s2.mem, frame, 264);
    assert(((entry_rsp - 8) as u64 as nat) + 8 <= (u64::MAX as nat) + 1);
    lemma_read_write_mem64_disjoint(s1.mem, (entry_rsp - 16) as u64, (entry_rsp - 8) as u64, spec_reg64(s0, REG_RDI));
    lemma_read_write_mem64_same(s1.mem, (entry_rsp - 16) as u64, spec_reg64(s0, REG_RDI));
    // [2] sub rsp, 248 (0x002, 7 B)
    assert(code[2] == 0x48u8 && code[3] == 0x81u8 && code[4] == 0xecu8
        && code[5] == 0xf8u8 && code[6] == 0u8 && code[7] == 0u8 && code[8] == 0u8);
    assert((0xf8u32 & 0xffu32) as u8 == 0xf8u8 && ((0xf8u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xf8u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xf8u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s3 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 2int, exts[2], s2, true, 0xf8u32);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s2, s3, 2);
    // [3..13] save xmm6..15 to [frame+0x50..frame+0xf0)
    let s13 = lemma_stitched_save_xmm(code, code_base, exts, 3, s0, s3, s3, frame, 0);
    lemma_exec_seq(code, code_base, exts, 0, s0, s3, s13, 3, 10);
    lemma_mem_eq_outside_mono(s3.mem, s13.mem, (frame as int + 0x50) as u64, 160, frame, 264);
    lemma_mem_eq_outside_trans(s0.mem, s3.mem, s13.mem, frame, 264);
    lemma_mem_read_u64_frame(s3.mem, s13.mem, (frame as int + 0x50) as u64, 160, (entry_rsp - 8) as u64);
    lemma_mem_read_u64_frame(s3.mem, s13.mem, (frame as int + 0x50) as u64, 160, (entry_rsp - 16) as u64);
    lemma_mem_read_u64_frame(s0.mem, s13.mem, frame, 264, (entry_rsp as int + 0x28) as u64);
    lemma_mem_read_u64_frame(s0.mem, s13.mem, frame, 264, (entry_rsp as int + 0x30) as u64);
    lemma_mem_read_u64_frame(s0.mem, s13.mem, frame, 264, (entry_rsp as int + 0x38) as u64);
    // [13] mov rsi, [rsp + 0x130] (0x05a, 8 B)
    assert(code[0x05a] == 0x48u8 && code[0x05b] == 0x8bu8 && code[0x05c] == 0xb4u8 && code[0x05d] == 0x24u8
        && code[0x05e] == 0x30u8 && code[0x05f] == 0x01u8 && code[0x060] == 0u8 && code[0x061] == 0u8);
    assert((0x130u32 & 0xffu32) as u8 == 0x30u8 && ((0x130u32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x130u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x130u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_mem_range_readable_subrange(s13, frame, 328, (entry_rsp as int + 0x28) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp32(code, 0x05aint, s13.rip, REG_RSI, 0x130u32);
    crate::simd_exec_aead::lemma_eval_addr_base_disp(s13, REG_RSP, 0x130i64, s13.rip.wrapping_add(8u64));
    let s14 = lemma_step_mov_rm64(code, code_base, exts[13], s13, 8usize, REG_RSI, MemAddr { base: Some(REG_RSP), index: None, disp: 0x130i64, rip_rel: false }, (entry_rsp as int + 0x28) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s13, s14, 13);
    // [14] mov rdi, [rsp + 0x138] (0x062, 8 B)
    assert(code[0x062] == 0x48u8 && code[0x063] == 0x8bu8 && code[0x064] == 0xbcu8 && code[0x065] == 0x24u8
        && code[0x066] == 0x38u8 && code[0x067] == 0x01u8 && code[0x068] == 0u8 && code[0x069] == 0u8);
    assert((0x138u32 & 0xffu32) as u8 == 0x38u8 && ((0x138u32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x138u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x138u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_mem_range_readable_subrange(s14, frame, 328, (entry_rsp as int + 0x30) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp32(code, 0x062int, s14.rip, REG_RDI, 0x138u32);
    crate::simd_exec_aead::lemma_eval_addr_base_disp(s14, REG_RSP, 0x138i64, s14.rip.wrapping_add(8u64));
    let s15 = lemma_step_mov_rm64(code, code_base, exts[14], s14, 8usize, REG_RDI, MemAddr { base: Some(REG_RSP), index: None, disp: 0x138i64, rip_rel: false }, (entry_rsp as int + 0x30) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s14, s15, 14);
    // [15] mov r11, [rsp + 0x140] (0x06a, 8 B)
    assert(code[0x06a] == 0x4cu8 && code[0x06b] == 0x8bu8 && code[0x06c] == 0x9cu8 && code[0x06d] == 0x24u8
        && code[0x06e] == 0x40u8 && code[0x06f] == 0x01u8 && code[0x070] == 0u8 && code[0x071] == 0u8);
    assert((0x140u32 & 0xffu32) as u8 == 0x40u8 && ((0x140u32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x140u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x140u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_mem_range_readable_subrange(s15, frame, 328, (entry_rsp as int + 0x38) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp32(code, 0x06aint, s15.rip, REG_R11, 0x140u32);
    crate::simd_exec_aead::lemma_eval_addr_base_disp(s15, REG_RSP, 0x140i64, s15.rip.wrapping_add(8u64));
    let s16 = lemma_step_mov_rm64(code, code_base, exts[15], s15, 8usize, REG_R11, MemAddr { base: Some(REG_RSP), index: None, disp: 0x140i64, rip_rel: false }, (entry_rsp as int + 0x38) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s15, s16, 15);
    // [16] and r11, -64 (0x072, 4 B)
    assert(code[0x072] == 0x49u8 && code[0x073] == 0x83u8 && code[0x074] == 0xe3u8 && code[0x075] == 0xc0u8);
    let s17 = lemma_decode_step_and_r11_neg64(code, code_base, 0x072int, exts[16], s16);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s16, s17, 16);
    // [17] cmp r11, 64 (0x076, 4 B)
    assert(code[0x076] == 0x49u8 && code[0x077] == 0x83u8 && code[0x078] == 0xfbu8 && code[0x079] == 0x40u8);
    let s18 = lemma_decode_step_cmp_r64_imm(code, code_base, 0x076int, exts[17], s17, REG_R11, 64u32, false);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s17, s18, 17);
    // [18] jb +0x8ac (0x07a, 6 B, rel32 = 0x82c)
    assert(code[0x07a] == 0x0fu8 && code[0x07b] == 0x82u8 && code[0x07c] == 0x2cu8
        && code[0x07d] == 0x08u8 && code[0x07e] == 0u8 && code[0x07f] == 0u8);
    lemma_sext_u32_small_eq(0x82cu32);
    assert((0x80u8 | 2u8) == 0x82u8 && (2u8 & 0xfu8) == 2u8) by (compute_only);
    assert((0x82cu32 & 0xffu32) as u8 == 0x2cu8 && ((0x82cu32 >> 8u32) & 0xffu32) as u8 == 0x08u8
        && ((0x82cu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x82cu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    assert(code_base.wrapping_add(0x07au64).wrapping_add(6u64).wrapping_add(0x82cu64)
        == code_base.wrapping_add(0x8acu64)
        && code_base.wrapping_add(0x07au64).wrapping_add(6u64)
        == code_base.wrapping_add(0x080u64)) by (bit_vector);
    let s19 = lemma_decode_step_jcc(code, code_base, 0x07aint, exts[18], s18, 2u8, true, 0x82cu32, 0x8acint, aligned < 64u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s18, s19, 18);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RSP && r != REG_RSI && r != REG_RDI && r != REG_R11 implies
        spec_reg64(s19, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s2, r) == spec_reg64(s1, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
        assert(spec_reg64(s14, r) == spec_reg64(s13, r));
        assert(spec_reg64(s15, r) == spec_reg64(s14, r));
        assert(spec_reg64(s16, r) == spec_reg64(s15, r));
        assert(spec_reg64(s17, r) == spec_reg64(s16, r));
    };
    s19
}

/// Setup `[19..132)` (`0x080..0x2c1`, 113 insts): `nonce_rk0` -> `[rsp+0x40]`, `edx = 2`,
/// `xmm12 = bswap_mask`, `xmm13 = poly_const`, `xmm7 = Y`, `xmm8..11 = H^1_prep..H^4_prep`.
#[verifier::rlimit(55)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_prologue_setup(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    nonce_ptr: u64,
    h_ptr: u64,
    y_ptr: u64,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    h: (u64, u64),
    y0: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= 132,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x080u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == nonce_ptr,
        spec_reg64(s0, REG_R8) == h_ptr,
        spec_reg64(s0, REG_R9) == y_ptr,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        h_ptr as nat + 16 <= u64::MAX as nat + 1,
        y_ptr as nat + 16 <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, h_ptr, 16),
        spec_mem_range_readable(s0, y_ptr, 16),
        spec_ranges_disjoint(frame, 264, rk_ptr, 176),
        spec_ranges_disjoint(frame, 264, h_ptr, 16),
        spec_ranges_disjoint(frame, 264, y_ptr, 16),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12 && spec_mem_bytes(s0.mem, nonce_ptr, 12) == nonce,
        spec_be_block_to_pair(spec_mem_bytes(s0.mem, h_ptr, 16)) == h,
        spec_be_block_to_pair(spec_mem_bytes(s0.mem, y_ptr, 16)) == y0,
    ensures
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_exec_n_from(code, code_base, exts, 19, s0, 113) == Some(sf)
                && sf.regs.len() == 128
                && sf.ymm.len() == 512
                && sf.rip == code_base.wrapping_add(0x2c1u64)
                && spec_perms_eq(s0, sf)
                && spec_reg64(sf, REG_RDX) == 2u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside(s0.mem, sf.mem, (frame as int + 0x40) as u64, 16)
                && spec_mem_bytes(sf.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk)
                && spec_xmm(sf, 7u8) == spec_pair_to_xmm(y0.0, y0.1)
                && spec_xmm(sf, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(sf, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(sf, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(sf, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(sf, 12u8) == spec_bswap128_mask()
                && spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
{
    lemma_ghash_vex_bits();
    // [0..6] Build nonce_rk0 at [rsp + 0x40]
    lemma_mem_range_readable_subrange(s0, nonce_ptr, 12, nonce_ptr, 8);
    lemma_mem_range_readable_subrange(s0, nonce_ptr, 12, (nonce_ptr as int + 8) as u64, 4);
    lemma_mem_range_readable_subrange(s0, rk_ptr, 176, rk_ptr, 16);
    lemma_mem_range_writable_subrange(s0, frame, 264, (frame as int + 0x40) as u64, 16);
    lemma_mem_range_no_sink_subrange(s0, frame, 264, (frame as int + 0x40) as u64, 16);
    assert((0xf8u8 | 0x02u8) == 0xfau8 && (0xf8u8 | 0x01u8) == 0xf9u8
        && spec_modrm_byte(0u8, 0u8, REG_RDX) == 0x02u8
        && spec_modrm_byte(1u8, 1u8, REG_RDX) == 0x4au8) by (compute_only);
    assert(code[0x080] == 0xc5u8 && code[0x081] == 0xfau8 && code[0x082] == 0x7eu8 && code[0x083] == 0x02u8);
    lemma_decode_vex_mov_mem_to_xmm(code, 0x080int, s0.rip, false, true, 0u8, REG_RDX, 0u8, 0u32);
    let s1 = lemma_step_vmovq_to_xmm_mem(code, code_base, exts[19], s0, 4usize, 0u8, REG_RDX, 0i64, nonce_ptr);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s0, s1, 0);
    lemma_ghash_sext_u8_small_eq(8u8);
    assert(code[0x084] == 0xc5u8 && code[0x085] == 0xf9u8 && code[0x086] == 0x6eu8 && code[0x087] == 0x4au8 && code[0x088] == 0x08u8);
    lemma_decode_vex_mov_mem_to_xmm(code, 0x084int, s1.rip, false, false, 1u8, REG_RDX, 1u8, 8u32);
    let s2 = lemma_step_vmovd_to_xmm_mem(code, code_base, exts[20], s1, 5usize, 1u8, REG_RDX, 8i64, (nonce_ptr as int + 8) as u64);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s1, s2, 1);
    assert(code[0x089] == 0xc5u8 && code[0x08a] == 0xf9u8 && code[0x08b] == 0x6cu8 && code[0x08c] == 0xc1u8);
    lemma_decode_vex2_bin_rr(code, 0x089int, s2.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[21], s2, 4usize, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s2, s3, 2);
    assert(code[0x08d] == 0xc5u8 && code[0x08e] == 0xfau8 && code[0x08f] == 0x6fu8 && code[0x090] == 0x09u8);
    lemma_decode_vex2_vmovdqu_load_base(code, 0x08dint, s3.rip, false, 1u8, REG_RCX, 0u8, 0u32);
    let s4 = lemma_step_vmovdqu_load(code, code_base, exts[22], s3, 4usize, false, 1u8, REG_RCX, 0i64, rk_ptr);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s3, s4, 3);
    assert(code[0x091] == 0xc5u8 && code[0x092] == 0xf9u8 && code[0x093] == 0xefu8 && code[0x094] == 0xc1u8);
    lemma_decode_vex2_bin_rr(code, 0x091int, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 1u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[23], s4, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s4, s5, 4);
    assert(spec_xmm(s5, 0u8) =~= spec_nonce_rk0(nonce, rk)) by {
        let n16 = Seq::new(16, |i: int| if i < 12 { nonce[i] } else { 0u8 });
        let v1 = Seq::new(32, |i: int| if i < 8 { s0.mem[((nonce_ptr as nat) + (i as nat)) as u64] } else { 0u8 });
        let v2 = Seq::new(32, |i: int| if i < 4 { s0.mem[(((nonce_ptr as int + 8) as nat) + (i as nat)) as u64] } else { 0u8 });
        lemma_read_write_ymm_diff(s1.ymm, 1u8, 0u8, v2);
        lemma_read_write_ymm_same(s0.ymm, 0u8, v1);
        lemma_read_write_ymm_same(s1.ymm, 1u8, v2);
        let v3 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s2, 0u8), spec_ymm(s2, 1u8)), false);
        assert(v3 =~= spec_pad_zero_32(n16));
        lemma_read_write_xmm_same_128(s2.ymm, 0u8, n16);
        let rk0 = spec_mem_bytes(s0.mem, rk_ptr, 16);
        lemma_vmovdqu_load128_xmm(s3, s4, 1u8, rk_ptr, rk0);
        let v5 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 0u8), spec_ymm(s4, 1u8)), false);
        assert(v5 =~= spec_pad_zero_32(spec_nonce_rk0(nonce, rk)));
        lemma_read_write_xmm_same_128(s4.ymm, 0u8, spec_nonce_rk0(nonce, rk));
    };
    lemma_ghash_sext_u8_small_eq(0x40u8);
    assert(code[0x095] == 0xc5u8 && code[0x096] == 0xfau8 && code[0x097] == 0x7fu8
        && code[0x098] == 0x44u8 && code[0x099] == 0x24u8 && code[0x09a] == 0x40u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x095int, s5.rip, false, 0u8, 1u8, 0x40u32);
    let s6 = lemma_step_vmovdqu_store(code, code_base, exts[24], s5, 6usize, false, REG_RSP, 0x40i64, 0u8, (frame as int + 0x40) as u64);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s5, s6, 5);
    // [6] mov edx, 2 (0x09b, 5 B)
    assert(code[0x09b] == 0xbau8 && code[0x09c] == 2u8 && code[0x09d] == 0u8 && code[0x09e] == 0u8 && code[0x09f] == 0u8);
    lemma_read_u32_le_bytes(code, 0x09cint, 2u8, 0u8, 0u8, 0u8, 2u32);
    lemma_decode_mov_ri32(code, 0x09bint, s6.rip, REG_RDX, 2u32);
    let s7 = lemma_step_mov_ri(code, code_base, exts[25], s6, 5usize, Width::W32, true, REG_RDX, 2u64);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s6, s7, 6);
    // [7..17] Build xmm12 = bswap_mask and xmm13 = poly_const
    let s17 = lemma_stitched_setup_consts(code, code_base, exts, s7);
    lemma_exec_seq(code, code_base, exts, 19, s0, s7, s17, 7, 10);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX implies
        spec_reg64(s17, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s7, r) == spec_reg64(s6, r));
        assert(spec_reg64(s17, r) == spec_reg64(s7, r));
    };
    assert(spec_reg64(s17, REG_R8) == h_ptr && spec_reg64(s17, REG_R9) == y_ptr);
    // [17..21] Load & bswap Y -> xmm7, H -> xmm0
    lemma_mem_bytes_eq_of_outside(s0.mem, s17.mem, (frame as int + 0x40) as u64, 16, y_ptr, 16);
    lemma_mem_bytes_eq_of_outside(s0.mem, s17.mem, (frame as int + 0x40) as u64, 16, h_ptr, 16);
    assert(code[0x0df] == 0xc4u8 && code[0x0e0] == 0xc1u8 && code[0x0e1] == 0x7au8 && code[0x0e2] == 0x6fu8 && code[0x0e3] == 0x39u8);
    lemma_decode_vex3_vmovdqu_base(code, 0x0dfint, s17.rip, false, 0xc1u8, 0x7au8, false, 7u8, REG_R9, 0u8, 0u32);
    let s18 = lemma_step_vmovdqu_load(code, code_base, exts[36], s17, 5usize, false, 7u8, REG_R9, 0i64, y_ptr);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s17, s18, 17);
    lemma_vmovdqu_load128_xmm(s17, s18, 7u8, y_ptr, spec_mem_bytes(s0.mem, y_ptr, 16));
    assert(code[0x0e4] == 0xc4u8 && code[0x0e5] == 0xc2u8 && code[0x0e6] == 0x41u8 && code[0x0e7] == 0x00u8 && code[0x0e8] == 0xfcu8);
    lemma_decode_vex3_bin_rr(code, 0x0e4int, s18.rip, 0xc2u8, 0x41u8, 0x00u8, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    let s19 = lemma_step_simd_bin_rr(code, code_base, exts[37], s18, 5usize, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s18, s19, 18);
    assert(spec_xmm(s19, 7u8) =~= spec_pair_to_xmm(y0.0, y0.1)) by {
        assert(spec_ymm(s18, 7u8).subrange(0, 16) =~= spec_mem_bytes(s0.mem, y_ptr, 16));
        assert(spec_ymm(s18, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
        lemma_vpshufb_128_low(spec_ymm(s18, 7u8), spec_ymm(s18, 12u8));
        lemma_bswap128_eq_be_pair(spec_mem_bytes(s0.mem, y_ptr, 16));
        let raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s18, 7u8), spec_ymm(s18, 12u8));
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(spec_pair_to_xmm(y0.0, y0.1)));
        lemma_read_write_xmm_same_128(s18.ymm, 7u8, spec_pair_to_xmm(y0.0, y0.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 7u8 implies spec_xmm(s19, r) == spec_xmm(s18, r) by {
        lemma_write_ymm_preserves_other_xmm(s18, s19, 7u8, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s18, 7u8), spec_ymm(s18, 12u8)), false), r);
    };
    assert(spec_reg64(s19, REG_R8) == h_ptr && h_ptr.wrapping_add(0i64 as u64) == h_ptr);
    assert(code[0x0e9] == 0xc4u8 && code[0x0ea] == 0xc1u8 && code[0x0eb] == 0x7au8 && code[0x0ec] == 0x6fu8 && code[0x0ed] == 0x00u8);
    lemma_decode_vex3_vmovdqu_base(code, 0x0e9int, s19.rip, false, 0xc1u8, 0x7au8, false, 0u8, REG_R8, 0u8, 0u32);
    let s20 = lemma_step_vmovdqu_load(code, code_base, exts[38], s19, 5usize, false, 0u8, REG_R8, 0i64, h_ptr);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s19, s20, 19);
    lemma_vmovdqu_load128_xmm(s19, s20, 0u8, h_ptr, spec_mem_bytes(s0.mem, h_ptr, 16));
    assert(code[0x0ee] == 0xc4u8 && code[0x0ef] == 0xc2u8 && code[0x0f0] == 0x79u8 && code[0x0f1] == 0x00u8 && code[0x0f2] == 0xc4u8);
    lemma_decode_vex3_bin_rr(code, 0x0eeint, s20.rip, 0xc2u8, 0x79u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    let s21 = lemma_step_simd_bin_rr(code, code_base, exts[39], s20, 5usize, SimdAluOp::Vpshufb, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, 19, s0, s20, s21, 20);
    assert(spec_xmm(s21, 0u8) =~= spec_pair_to_xmm(h.0, h.1)) by {
        assert(spec_ymm(s20, 0u8).subrange(0, 16) =~= spec_mem_bytes(s0.mem, h_ptr, 16));
        assert(spec_ymm(s20, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
        lemma_vpshufb_128_low(spec_ymm(s20, 0u8), spec_ymm(s20, 12u8));
        lemma_bswap128_eq_be_pair(spec_mem_bytes(s0.mem, h_ptr, 16));
        let raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s20, 0u8), spec_ymm(s20, 12u8));
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(spec_pair_to_xmm(h.0, h.1)));
        lemma_read_write_xmm_same_128(s20.ymm, 0u8, spec_pair_to_xmm(h.0, h.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(s21, r) == spec_xmm(s20, r) by {
        lemma_write_ymm_preserves_other_xmm(s20, s21, 0u8, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s20, 0u8), spec_ymm(s20, 12u8)), false), r);
    };
    // [21..113] Precompute H^1_prep..H^4_prep -> xmm8..11 (92 insts)
    let h1p = spec_ghash_prep(h);
    let (h2l, h2m, h2hi) = spec_kmul_parts(h, h1p);
    let h2 = spec_ghash_reduce_parts(h2l, h2m, h2hi);
    let h2p = spec_ghash_prep(h2);
    let (h3l, h3m, h3hi) = spec_kmul_parts(h2, h1p);
    let h3 = spec_ghash_reduce_parts(h3l, h3m, h3hi);
    let h3p = spec_ghash_prep(h3);
    let (h4l, h4m, h4hi) = spec_kmul_parts(h3, h1p);
    let h4 = spec_ghash_reduce_parts(h4l, h4m, h4hi);
    let sp1 = lemma_stitched_ghash_prep(code, code_base, exts, 40, s21, 0x0f3int, 8u8, 0u8, h);
    lemma_exec_seq(code, code_base, exts, 19, s0, s21, sp1, 21, 8);
    let sm1 = lemma_stitched_ghash_kmul_set(code, code_base, exts, 48, sp1, 0x11dint, 0u8, 8u8, h, h1p);
    lemma_exec_seq(code, code_base, exts, 19, s0, sp1, sm1, 29, 9);
    let sr1 = lemma_stitched_ghash_reduce(code, code_base, exts, 57, sm1, 0x14bint, 1u8, h2l, h2m, h2hi);
    lemma_exec_seq(code, code_base, exts, 19, s0, sm1, sr1, 38, 11);
    let sp2 = lemma_stitched_ghash_prep(code, code_base, exts, 68, sr1, 0x17fint, 9u8, 1u8, h2);
    lemma_exec_seq(code, code_base, exts, 19, s0, sr1, sp2, 49, 8);
    let sm2 = lemma_stitched_ghash_kmul_set(code, code_base, exts, 76, sp2, 0x1a9int, 1u8, 8u8, h2, h1p);
    lemma_exec_seq(code, code_base, exts, 19, s0, sp2, sm2, 57, 9);
    let sr2 = lemma_stitched_ghash_reduce(code, code_base, exts, 85, sm2, 0x1d7int, 1u8, h3l, h3m, h3hi);
    lemma_exec_seq(code, code_base, exts, 19, s0, sm2, sr2, 66, 11);
    let sp3 = lemma_stitched_ghash_prep(code, code_base, exts, 96, sr2, 0x20bint, 10u8, 1u8, h3);
    lemma_exec_seq(code, code_base, exts, 19, s0, sr2, sp3, 77, 8);
    let sm3 = lemma_stitched_ghash_kmul_set(code, code_base, exts, 104, sp3, 0x235int, 1u8, 8u8, h3, h1p);
    lemma_exec_seq(code, code_base, exts, 19, s0, sp3, sm3, 85, 9);
    let sr3 = lemma_stitched_ghash_reduce(code, code_base, exts, 113, sm3, 0x263int, 1u8, h4l, h4m, h4hi);
    lemma_exec_seq(code, code_base, exts, 19, s0, sm3, sr3, 94, 11);
    let sp4 = lemma_stitched_ghash_prep(code, code_base, exts, 124, sr3, 0x297int, 11u8, 1u8, h4);
    lemma_exec_seq(code, code_base, exts, 19, s0, sr3, sp4, 105, 8);
    let h4p = spec_ghash_prep(h4);
    assert(spec_stitched_h_powers(h) == (h1p, h2p, h3p, h4p)) by {
        reveal(spec_stitched_h_powers);
    };
    sp4
}

/// Build `xmm12 = bswap_mask` and `xmm13 = poly_const` (`0x0a0..0x0df`, 10 insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_setup_consts(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= 36,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0a0u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 26, s0, 10) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.mem == s0.mem,
        sf.rip == code_base.wrapping_add(0x0dfu64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(sf, r) == spec_reg64(s0, r),
        spec_xmm(sf, 12u8) == spec_bswap128_mask(),
        spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64),
{
    lemma_ghash_vex_bits();
    let c0: u64 = 0x0809_0a0b_0c0d_0e0fu64;
    let c1: u64 = 0x0001_0203_0405_0607u64;
    let c2: u64 = 0xc200_0000_0000_0000u64;
    assert((0x61u8 & 0xffu8) == 0x61u8 && (0xe1u8 & 0xffu8) == 0xe1u8) by (compute_only);
    assert(0x0809_0a0b_0c0d_0e0fu64 == spec_pack_u64(0x0fu8, 0x0eu8, 0x0du8, 0x0cu8, 0x0bu8, 0x0au8, 0x09u8, 0x08u8)) by (compute_only);
    assert(0x0001_0203_0405_0607u64 == spec_pack_u64(0x07u8, 0x06u8, 0x05u8, 0x04u8, 0x03u8, 0x02u8, 0x01u8, 0x00u8)) by (compute_only);
    assert(0xc200_0000_0000_0000u64 == spec_pack_u64(0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0xc2u8)) by (compute_only);
    assert(code[0x0a0] == 0x48u8 && code[0x0a1] == 0xb8u8 && code[0x0a2] == 0x0fu8 && code[0x0a3] == 0x0eu8
        && code[0x0a4] == 0x0du8 && code[0x0a5] == 0x0cu8 && code[0x0a6] == 0x0bu8 && code[0x0a7] == 0x0au8
        && code[0x0a8] == 0x09u8 && code[0x0a9] == 0x08u8);
    lemma_read_u64_le_bytes(code, 0x0a2int, 0x0fu8, 0x0eu8, 0x0du8, 0x0cu8, 0x0bu8, 0x0au8, 0x09u8, 0x08u8, c0);
    lemma_decode_mov_abs_ri64(code, 0x0a0int, s0.rip, REG_RAX, c0);
    let s1 = lemma_step_mov_ri(code, code_base, exts[26], s0, 10usize, Width::W64, true, REG_RAX, c0);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s0, s1, 0);
    assert(code[0x0aa] == 0xc4u8 && code[0x0ab] == 0x61u8 && code[0x0ac] == 0xf9u8 && code[0x0ad] == 0x6eu8 && code[0x0ae] == 0xe0u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x0aaint, s1.rip, true, 12u8, REG_RAX);
    let s2 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[27], s1, 5usize, 12u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s1, s2, 1);
    lemma_vmovq_to_xmm_pair(s1, s2, 12u8, REG_RAX, c0);
    assert(code[0x0af] == 0x48u8 && code[0x0b0] == 0xb8u8 && code[0x0b1] == 0x07u8 && code[0x0b2] == 0x06u8
        && code[0x0b3] == 0x05u8 && code[0x0b4] == 0x04u8 && code[0x0b5] == 0x03u8 && code[0x0b6] == 0x02u8
        && code[0x0b7] == 0x01u8 && code[0x0b8] == 0x00u8);
    lemma_read_u64_le_bytes(code, 0x0b1int, 0x07u8, 0x06u8, 0x05u8, 0x04u8, 0x03u8, 0x02u8, 0x01u8, 0x00u8, c1);
    lemma_decode_mov_abs_ri64(code, 0x0afint, s2.rip, REG_RAX, c1);
    let s3 = lemma_step_mov_ri(code, code_base, exts[28], s2, 10usize, Width::W64, true, REG_RAX, c1);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s2, s3, 2);
    assert(code[0x0b9] == 0xc4u8 && code[0x0ba] == 0xe1u8 && code[0x0bb] == 0xf9u8 && code[0x0bc] == 0x6eu8 && code[0x0bd] == 0xc0u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x0b9int, s3.rip, true, 0u8, REG_RAX);
    let s4 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[29], s3, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s3, s4, 3);
    lemma_vmovq_to_xmm_pair(s3, s4, 0u8, REG_RAX, c1);
    assert(code[0x0be] == 0xc5u8 && code[0x0bf] == 0x19u8 && code[0x0c0] == 0x6cu8 && code[0x0c1] == 0xe0u8);
    lemma_decode_vex2_bin_rr(code, 0x0beint, s4.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 12u8, 12u8, 0u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[30], s4, 4usize, SimdAluOp::Vpunpcklqdq, false, 12u8, 12u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s4, s5, 4);
    lemma_vpunpcklqdq_xmm_pair(s4, s5, 12u8, 12u8, 0u8, c0, c1);
    assert(spec_pair_to_xmm(c0, c1) =~= spec_bswap128_mask()) by {
        assert forall|i: int| 0 <= i < 16 implies #[trigger] spec_pair_to_xmm(c0, c1)[i] == (15 - i) as u8 by {
            if i < 8 {
                lemma_u64_byte_eq_shift(c0, i);
                let iu = i as u64;
                assert(((0x0809_0a0b_0c0d_0e0fu64 >> (iu * 8u64)) & 0xffu64) as u8 == (15u64 - iu) as u8) by (bit_vector)
                    requires iu < 8u64;
            } else {
                lemma_u64_byte_eq_shift(c1, i - 8);
                let iu = (i - 8) as u64;
                assert(((0x0001_0203_0405_0607u64 >> (iu * 8u64)) & 0xffu64) as u8 == (7u64 - iu) as u8) by (bit_vector)
                    requires iu < 8u64;
            }
        };
    };
    assert(code[0x0c2] == 0xb8u8 && code[0x0c3] == 1u8 && code[0x0c4] == 0u8 && code[0x0c5] == 0u8 && code[0x0c6] == 0u8);
    lemma_read_u32_le_bytes(code, 0x0c3int, 1u8, 0u8, 0u8, 0u8, 1u32);
    lemma_decode_mov_ri32(code, 0x0c2int, s5.rip, REG_RAX, 1u32);
    let s6 = lemma_step_mov_ri(code, code_base, exts[31], s5, 5usize, Width::W32, true, REG_RAX, 1u64);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s5, s6, 5);
    assert(code[0x0c7] == 0xc4u8 && code[0x0c8] == 0x61u8 && code[0x0c9] == 0xf9u8 && code[0x0ca] == 0x6eu8 && code[0x0cb] == 0xe8u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x0c7int, s6.rip, true, 13u8, REG_RAX);
    let s7 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[32], s6, 5usize, 13u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s6, s7, 6);
    lemma_vmovq_to_xmm_pair(s6, s7, 13u8, REG_RAX, 1u64);
    assert(code[0x0cc] == 0x48u8 && code[0x0cd] == 0xb8u8 && code[0x0ce] == 0u8 && code[0x0cf] == 0u8
        && code[0x0d0] == 0u8 && code[0x0d1] == 0u8 && code[0x0d2] == 0u8 && code[0x0d3] == 0u8
        && code[0x0d4] == 0u8 && code[0x0d5] == 0xc2u8);
    lemma_read_u64_le_bytes(code, 0x0ceint, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0xc2u8, c2);
    lemma_decode_mov_abs_ri64(code, 0x0ccint, s7.rip, REG_RAX, c2);
    let s8 = lemma_step_mov_ri(code, code_base, exts[33], s7, 10usize, Width::W64, true, REG_RAX, c2);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s7, s8, 7);
    assert(code[0x0d6] == 0xc4u8 && code[0x0d7] == 0xe1u8 && code[0x0d8] == 0xf9u8 && code[0x0d9] == 0x6eu8 && code[0x0da] == 0xc0u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x0d6int, s8.rip, true, 0u8, REG_RAX);
    let s9 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[34], s8, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s8, s9, 8);
    lemma_vmovq_to_xmm_pair(s8, s9, 0u8, REG_RAX, c2);
    assert(code[0x0db] == 0xc5u8 && code[0x0dc] == 0x11u8 && code[0x0dd] == 0x6cu8 && code[0x0de] == 0xe8u8);
    lemma_decode_vex2_bin_rr(code, 0x0dbint, s9.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 13u8, 13u8, 0u8);
    let s10 = lemma_step_simd_bin_rr(code, code_base, exts[35], s9, 4usize, SimdAluOp::Vpunpcklqdq, false, 13u8, 13u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s9, s10, 9);
    lemma_vpunpcklqdq_xmm_pair(s9, s10, 13u8, 13u8, 0u8, 1u64, c2);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s10, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
        assert(spec_reg64(s6, r) == spec_reg64(s5, r));
        assert(spec_reg64(s8, r) == spec_reg64(s7, r));
    };
    s10
}

/// Epilogue (`0x8ac..0x943`, 28 insts): zero `[frame..frame+0x50)` + `xmm0..5`, restore `xmm6..15`,
/// `vzeroupper`, `xor eax,eax`, `xor edx,edx`, `add rsp, 248`, `pop rdi`, `pop rsi`, `ret`.
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_epilogue(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 28,
        s_entry.regs.len() == 128 && s_entry.ymm.len() == 512,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x8acu64),
        entry_rsp as nat >= 264 && entry_rsp as nat + 8 <= u64::MAX as nat + 1,
        spec_reg64(s_entry, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RSP) == (entry_rsp - 264) as u64,
        spec_mem_range_readable(s0, (entry_rsp - 264) as u64, 272),
        spec_mem_range_writable_ns(s0, (entry_rsp - 264) as u64, 264),
        spec_read_u64_mem(s0.mem, entry_rsp) == ret_addr,
        spec_read_u64_mem(s0.mem, (entry_rsp - 8) as u64) == spec_reg64(s_entry, REG_RSI),
        spec_read_u64_mem(s0.mem, (entry_rsp - 16) as u64) == spec_reg64(s_entry, REG_RDI),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, ((entry_rsp - 264) as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        forall|r: u8| 0 <= r < 16u8 && (r == 3u8 || r == 5u8 || r >= 12u8) ==> spec_reg64(s0, r) == spec_reg64(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 28) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.rip == ret_addr,
        spec_perms_eq(s0, sf),
        spec_reg64(sf, REG_RSP) == entry_rsp.wrapping_add(8u64),
        win64_callee_saved_gprs_eq(s_entry, sf),
        win64_callee_saved_xmm_eq(s_entry, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
        spec_mem_eq_outside(s0.mem, sf.mem, (entry_rsp - 264) as u64, 80),
        spec_mem_zeroed(sf.mem, (entry_rsp - 264) as u64, 80),
{
    let frame = (entry_rsp - 264) as u64;
    // [0..11] zero [frame..frame+0x50) and ymm0..5
    let s11 = lemma_stitched_zero_scratch_and_xmm(code, code_base, exts, idx, s0, frame);
    assert forall|r: u8| 6 <= r < 16u8 implies
        spec_mem_bytes(s11.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, s11.mem, frame, 80, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16);
    };
    lemma_mem_read_u64_frame(s0.mem, s11.mem, frame, 80, entry_rsp);
    lemma_mem_read_u64_frame(s0.mem, s11.mem, frame, 80, (entry_rsp - 8) as u64);
    lemma_mem_read_u64_frame(s0.mem, s11.mem, frame, 80, (entry_rsp - 16) as u64);
    // [11..21] restore xmm6..15
    let s21 = lemma_stitched_restore_xmm(code, code_base, exts, idx + 11, s_entry, s11, s11, frame, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s11, s21, 11, 10);
    // [21] vzeroupper (0x932, 3 B)
    assert(code[0x932] == 0xc5u8 && code[0x933] == 0xf8u8 && code[0x934] == 0x77u8);
    lemma_decode_vzeroupper(code, 0x932int, s21.rip);
    let s22 = lemma_step_vzeroupper(code, code_base, exts[(idx + 21) as int], s21);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s21, s22, 21);
    assert(win64_callee_saved_xmm_eq(s_entry, s22) && ymm_upper_zeroed(s22) && ymm_volatile_zeroed(s22)) by {
        assert forall|r: u8, k: int| 0 <= r < 6u8 && 0 <= k < 32 implies #[trigger] s22.ymm[(r as int) * 32 + k] == 0u8 by {
            if k < 16 {
                assert(spec_xmm(s22, r)[k] == spec_xmm(s21, r)[k]);
                assert(spec_xmm(s21, r)[k] == spec_ymm(s21, r)[k]);
                assert(spec_ymm(s21, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)));
            }
        };
        assert forall|r: u8, k: int| 6 <= r < 16u8 && 0 <= k < 16 implies #[trigger] s22.ymm[(r as int) * 32 + k] == s_entry.ymm[(r as int) * 32 + k] by {
            assert(spec_xmm(s22, r)[k] == spec_xmm(s21, r)[k]);
            assert(spec_xmm(s21, r) == spec_xmm(s_entry, r));
        };
    };
    // [22] xor eax, eax (0x935, 2 B)
    assert(code[0x935] == 0x31u8 && code[0x936] == 0xc0u8);
    lemma_decode_xor_rr32(code, 0x935int, s22.rip, REG_RAX, REG_RAX);
    let s23 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 22) as int], s22, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s22.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s22, s23, 22);
    // [23] xor edx, edx (0x937, 2 B)
    assert(code[0x937] == 0x31u8 && code[0x938] == 0xd2u8);
    lemma_decode_xor_rr32(code, 0x937int, s23.rip, REG_RDX, REG_RDX);
    let s24 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 23) as int], s23, 2usize, AluOp::Xor, Width::W32, true, REG_RDX, Operand::Reg(REG_RDX), spec_read_reg_concrete(s23.regs, REG_RDX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s23, s24, 23);
    // [24] add rsp, 248 (0x939, 7 B)
    assert(code[0x939] == 0x48u8 && code[0x93a] == 0x81u8 && code[0x93b] == 0xc4u8
        && code[0x93c] == 0xf8u8 && code[0x93d] == 0u8 && code[0x93e] == 0u8 && code[0x93f] == 0u8);
    assert((0xf8u32 & 0xffu32) as u8 == 0xf8u8 && ((0xf8u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xf8u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xf8u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s25 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x939int, exts[(idx + 24) as int], s24, false, 0xf8u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s24, s25, 24);
    // [25] pop rdi (0x940, 1 B)
    assert(code[0x940] == 0x5fu8);
    lemma_mem_range_readable_subrange(s25, frame, 272, (entry_rsp - 16) as u64, 8);
    lemma_decode_pop_r64(code, 0x940int, s25.rip, REG_RDI);
    let s26 = lemma_step_pop_reg(code, code_base, exts[(idx + 25) as int], s25, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s25, s26, 25);
    // [26] pop rsi (0x941, 1 B)
    assert(code[0x941] == 0x5eu8);
    lemma_mem_range_readable_subrange(s26, frame, 272, (entry_rsp - 8) as u64, 8);
    lemma_decode_pop_r64(code, 0x941int, s26.rip, REG_RSI);
    let s27 = lemma_step_pop_reg(code, code_base, exts[(idx + 26) as int], s26, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s26, s27, 26);
    // [27] ret (0x942, 1 B)
    assert(code[0x942] == 0xc3u8);
    lemma_mem_range_readable_subrange(s27, frame, 272, entry_rsp, 8);
    lemma_decode_ret(code, 0x942int, s27.rip);
    let s28 = lemma_step_ret(code, code_base, exts[(idx + 27) as int], s27, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s27, s28, 27);
    s28
}

} // verus!
