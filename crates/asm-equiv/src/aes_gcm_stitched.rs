//! Verus machine-code functional-equivalence proof for `uws_aes128_ctr_ghash_stitched_aesni`
//! (`2,371` bytes, zero-spill 4-block stitched AES-128-CTR + aggregated `VPCLMULQDQ` GHASH)
//! directly over `uws-x86-ct`.

use vstd::prelude::*;

verus! {

use crate::aes_gcm_stitched_frame::{
    lemma_stitched_epilogue, lemma_stitched_prologue_save_and_guard,
    lemma_stitched_prologue_setup, spec_stitched_h_powers,
};
use crate::aes_gcm_stitched_isa::{
    AES_GCM_STITCHED_LEN, lemma_decode_step_addsub_r64_64, lemma_mem_eq_outside3_trans,
    lemma_mem_eq_outside_to3, lemma_stitched_ghash_reduce, spec_mem_eq_outside3,
    spec_stitched_steps,
};
use crate::aes_gcm_stitched_steps::{
    lemma_stitched_aes_init4, lemma_stitched_aes_round4, lemma_stitched_aes_xor_stage4,
    lemma_stitched_ghash_step_a, lemma_stitched_ghash_step_bcd, spec_be_block_to_pair,
    spec_nonce_rk0, spec_xor16,
};
use crate::exec_proof::{
    REG_R11, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP,
    lemma_exec_seq, lemma_exec_snoc, lemma_mem_eq_outside_mono, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, spec_exec_n, spec_exec_n_from, spec_mem_bytes,
    spec_mem_eq_outside, spec_mem_range_readable, spec_mem_zeroed, spec_perms_eq,
    spec_ranges_disjoint, spec_read_u64_mem, spec_reg64, spec_win64_entry,
    win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq, ymm_upper_zeroed, ymm_volatile_zeroed,
};
use crate::ghash::{
    lemma_bswap128_pair_read_be, lemma_ghash_4block_eq_4mul, lemma_ghash_vex_bits,
    lemma_vpshufb_128_low, spec_bswap128_mask, spec_ghash_reduce_parts, spec_kmul_parts,
    spec_pair_to_xmm,
};
use crate::kernel_bytes::UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_step_cmp_r64_imm, lemma_decode_step_jcc, lemma_decode_step_jmp,
    lemma_decode_vex3_bin_rr, lemma_decode_vex3_vmovdqu_base, lemma_mem_bytes_eq_of_outside,
    lemma_read_write_xmm_same_128, lemma_sext_u32_neg_eq, lemma_sext_u32_small_eq,
    lemma_step_simd_bin_rr, lemma_step_vmovdqu_store, spec_mem_range_writable_ns, spec_pad_zero_32,
    spec_xmm, spec_ymm,
};
use uws_tls::aead::aes128_gcm::{
    spec_aes128_ctr_block, spec_aes128_ctr_stream_byte, spec_aes128_encrypt_block,
    spec_aes128_round, spec_aes128_rounds_from, spec_ghash_mul, spec_ghash_update_from,
    spec_ghash_update_padded,
};
use uws_tls::aead::{spec_read_u64_be, spec_u32_wrapping_add};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{SimdAluOp, spec_eval_simd_bin, spec_zero_upper_32};

/// Expected ciphertext bytes for the `aligned_len`-byte prefix under `ctr_start = 2`.
#[verifier::opaque]
pub open spec fn spec_stitched_ct(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
    aligned_len: nat,
) -> Seq<u8> {
    Seq::new(
        aligned_len,
        |k: int| pt[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2u32, k),
    )
}

/// Reflect 4 sequential 16-byte blocks starting at byte `pos` of `ct`.
#[verifier::opaque]
pub open spec fn spec_ct_group_pairs(
    ct: Seq<u8>,
    pos: int,
) -> ((u64, u64), (u64, u64), (u64, u64), (u64, u64)) {
    (
        spec_be_block_to_pair(ct.subrange(pos, pos + 16)),
        spec_be_block_to_pair(ct.subrange(pos + 16, pos + 32)),
        spec_be_block_to_pair(ct.subrange(pos + 32, pos + 48)),
        spec_be_block_to_pair(ct.subrange(pos + 48, pos + 64)),
    )
}

/// Four sequential `spec_ghash_mul` updates for a 64-byte group.
#[verifier::opaque]
pub open spec fn spec_ghash_step4(
    y: (u64, u64),
    h: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
    x3: (u64, u64),
) -> (u64, u64) {
    let (s1h, s1l) = spec_ghash_mul(y.1 ^ x0.1, y.0 ^ x0.0, h.1, h.0);
    let (s2h, s2l) = spec_ghash_mul(s1h ^ x1.1, s1l ^ x1.0, h.1, h.0);
    let (s3h, s3l) = spec_ghash_mul(s2h ^ x2.1, s2l ^ x2.0, h.1, h.0);
    let (s4h, s4l) = spec_ghash_mul(s3h ^ x3.1, s3l ^ x3.0, h.1, h.0);
    (s4l, s4h)
}

/// State of AES-128 CTR block after `AddRoundKey` + rounds 1..6.
#[verifier::opaque]
pub open spec fn spec_aes128_6rounds(rk: Seq<u8>, nonce: Seq<u8>, ctr: u32) -> Seq<u8> {
    let r0 = spec_xor16(spec_aes128_ctr_block(nonce, ctr), rk.subrange(0, 16));
    let r1 = spec_aes128_round(r0, rk, 1);
    let r2 = spec_aes128_round(r1, rk, 2);
    let r3 = spec_aes128_round(r2, rk, 3);
    let r4 = spec_aes128_round(r3, rk, 4);
    let r5 = spec_aes128_round(r4, rk, 5);
    spec_aes128_round(r5, rk, 6)
}

/// Karatsuba accumulator `(lo, mid, hi)` after GHASH Steps A, B, C (first 3 blocks).
#[verifier::opaque]
pub open spec fn spec_kmul3_acc(
    y: (u64, u64),
    h: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
) -> ((u64, u64), (u64, u64), (u64, u64)) {
    let (_, h2p, h3p, h4p) = spec_stitched_h_powers(h);
    let (l0, m0, hi0) = spec_kmul_parts((x0.0 ^ y.0, x0.1 ^ y.1), h4p);
    let (l1, m1, hi1) = spec_kmul_parts(x1, h3p);
    let (l2, m2, hi2) = spec_kmul_parts(x2, h2p);
    (
        ((l0.0 ^ l1.0) ^ l2.0, (l0.1 ^ l1.1) ^ l2.1),
        ((m0.0 ^ m1.0) ^ m2.0, (m0.1 ^ m1.1) ^ m2.1),
        ((hi0.0 ^ hi1.0) ^ hi2.0, (hi0.1 ^ hi1.1) ^ hi2.1),
    )
}

proof fn lemma_stitched_ct_len(rk: Seq<u8>, nonce: Seq<u8>, pt: Seq<u8>, aligned_len: nat)
    ensures
        spec_stitched_ct(rk, nonce, pt, aligned_len).len() == aligned_len,
{
    assert(spec_stitched_ct(rk, nonce, pt, aligned_len).len() == aligned_len) by {
        reveal(spec_stitched_ct);
    };
}

proof fn lemma_stitched_4block_reduce(
    y: (u64, u64),
    h: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
    x3: (u64, u64),
)
    ensures
        ({
            let (h1p, _, _, _) = spec_stitched_h_powers(h);
            let (lo2, mi2, h2a) = spec_kmul3_acc(y, h, x0, x1, x2);
            let (l3, m3, hi3) = spec_kmul_parts(x3, h1p);
            let lo3 = (lo2.0 ^ l3.0, lo2.1 ^ l3.1);
            let mi3 = (mi2.0 ^ m3.0, mi2.1 ^ m3.1);
            let h3a = (h2a.0 ^ hi3.0, h2a.1 ^ hi3.1);
            spec_ghash_reduce_parts(lo3, mi3, h3a) == spec_ghash_step4(y, h, x0, x1, x2, x3)
        }),
{
    lemma_ghash_4block_eq_4mul(y, h, x0, x1, x2, x3);
    assert(({
        let (h1p, _, _, _) = spec_stitched_h_powers(h);
        let (lo2, mi2, h2a) = spec_kmul3_acc(y, h, x0, x1, x2);
        let (l3, m3, hi3) = spec_kmul_parts(x3, h1p);
        let lo3 = (lo2.0 ^ l3.0, lo2.1 ^ l3.1);
        let mi3 = (mi2.0 ^ m3.0, mi2.1 ^ m3.1);
        let h3a = (h2a.0 ^ hi3.0, h2a.1 ^ hi3.1);
        spec_ghash_reduce_parts(lo3, mi3, h3a) == spec_ghash_step4(y, h, x0, x1, x2, x3)
    })) by {
        reveal(spec_stitched_h_powers);
        reveal(spec_kmul3_acc);
        reveal(spec_ghash_step4);
    };
}

proof fn lemma_aes128_6_plus_4_eq_encrypt(rk: Seq<u8>, nonce: Seq<u8>, ctr: u32)
    requires
        rk.len() == 176,
        nonce.len() == 12,
    ensures
        ({
            let r6 = spec_aes128_6rounds(rk, nonce, ctr);
            let r7 = spec_aes128_round(r6, rk, 7);
            let r8 = spec_aes128_round(r7, rk, 8);
            let r9 = spec_aes128_round(r8, rk, 9);
            let r10 = spec_aes128_round(r9, rk, 10);
            r10 == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr))
        }),
{
    let blk = spec_aes128_ctr_block(nonce, ctr);
    lemma_aes128_10rounds_eq_encrypt(rk, blk);
    assert(({
        let r6 = spec_aes128_6rounds(rk, nonce, ctr);
        let r7 = spec_aes128_round(r6, rk, 7);
        let r8 = spec_aes128_round(r7, rk, 8);
        let r9 = spec_aes128_round(r8, rk, 9);
        let r10 = spec_aes128_round(r9, rk, 10);
        r10 == spec_aes128_encrypt_block(rk, blk)
    })) by {
        reveal(spec_aes128_6rounds);
    };
}

proof fn lemma_aes128_10rounds_eq_encrypt(rk: Seq<u8>, blk: Seq<u8>)
    requires
        rk.len() == 176,
        blk.len() == 16,
    ensures
        ({
            let r0 = spec_xor16(blk, rk.subrange(0, 16));
            let r1 = spec_aes128_round(r0, rk, 1);
            let r2 = spec_aes128_round(r1, rk, 2);
            let r3 = spec_aes128_round(r2, rk, 3);
            let r4 = spec_aes128_round(r3, rk, 4);
            let r5 = spec_aes128_round(r4, rk, 5);
            let r6 = spec_aes128_round(r5, rk, 6);
            let r7 = spec_aes128_round(r6, rk, 7);
            let r8 = spec_aes128_round(r7, rk, 8);
            let r9 = spec_aes128_round(r8, rk, 9);
            let r10 = spec_aes128_round(r9, rk, 10);
            r10 == spec_aes128_encrypt_block(rk, blk)
        }),
{
    let init = Seq::new(16, |i: int| blk[i] ^ rk[i]);
    assert(init =~= spec_xor16(blk, rk.subrange(0, 16)));
    reveal_with_fuel(spec_aes128_rounds_from, 11);
}

proof fn lemma_ctr_block_matches_stitched_ct(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
    aligned_len: nat,
    grp: nat,
    lane: nat,
)
    requires
        rk.len() == 176,
        nonce.len() == 12,
        pt.len() >= aligned_len,
        aligned_len <= 0x1000_0000,
        (grp + 1) * 64 <= aligned_len,
        lane < 4,
    ensures
        ({
            let pos = (grp * 64 + lane * 16) as int;
            let ctr = (2 + grp * 4 + lane) as u32;
            let ks = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr));
            spec_xor16(pt.subrange(pos, pos + 16), ks)
                == spec_stitched_ct(rk, nonce, pt, aligned_len).subrange(pos, pos + 16)
        }),
{
    let pos = (grp * 64 + lane * 16) as int;
    let ctr = (2 + grp * 4 + lane) as u32;
    let ks = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr));
    let lhs = spec_xor16(pt.subrange(pos, pos + 16), ks);
    let rhs = spec_stitched_ct(rk, nonce, pt, aligned_len).subrange(pos, pos + 16);
    assert(lhs =~= rhs) by {
        reveal(spec_stitched_ct);
        assert forall|i: int| 0 <= i < 16 implies lhs[i] == rhs[i] by {
            let k = pos + i;
            assert(k / 16 == (grp * 4 + lane) as int && k % 16 == i);
            assert(spec_u32_wrapping_add(2u32, k / 16) == ctr);
        };
    };
}

proof fn lemma_ghash_update_from_step4(
    y: (u64, u64),
    h: (u64, u64),
    ct: Seq<u8>,
    pos: nat,
)
    requires
        pos + 64 <= ct.len(),
    ensures
        ({
            let (x0, x1, x2, x3) = spec_ct_group_pairs(ct, pos as int);
            let yn = spec_ghash_step4(y, h, x0, x1, x2, x3);
            spec_ghash_update_from(y.1, y.0, h.1, h.0, ct, pos)
                == spec_ghash_update_from(yn.1, yn.0, h.1, h.0, ct, pos + 64)
        }),
{
    let p = pos as int;
    assert(({
        let (x0, x1, x2, x3) = spec_ct_group_pairs(ct, p);
        let yn = spec_ghash_step4(y, h, x0, x1, x2, x3);
        spec_ghash_update_from(y.1, y.0, h.1, h.0, ct, pos)
            == spec_ghash_update_from(yn.1, yn.0, h.1, h.0, ct, pos + 64)
    })) by {
        reveal(spec_ct_group_pairs);
        reveal(spec_ghash_step4);
        let (x0, x1, x2, x3) = spec_ct_group_pairs(ct, p);
        assert(spec_read_u64_be(ct, p) == x0.1 && spec_read_u64_be(ct, p + 8) == x0.0);
        assert(spec_read_u64_be(ct, p + 16) == x1.1 && spec_read_u64_be(ct, p + 24) == x1.0);
        assert(spec_read_u64_be(ct, p + 32) == x2.1 && spec_read_u64_be(ct, p + 40) == x2.0);
        assert(spec_read_u64_be(ct, p + 48) == x3.1 && spec_read_u64_be(ct, p + 56) == x3.0);
        reveal_with_fuel(spec_ghash_update_from, 5);
    };
}

/// Prime Group 0 (`[132..230)`, `0x2c1..0x483`, 98 insts).
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_prime_group0(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    in_ptr: u64,
    out_ptr: u64,
    aligned_len: nat,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= 230,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x2c1u64),
        64 <= aligned_len <= 0x1000_0000 && aligned_len % 64 == 0,
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == 2u64,
        spec_reg64(s0, REG_RSI) == in_ptr,
        spec_reg64(s0, REG_RDI) == out_ptr,
        spec_reg64(s0, REG_R11) == aligned_len as u64,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_ptr as nat + aligned_len <= u64::MAX as nat + 1,
        out_ptr as nat + aligned_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, in_ptr, aligned_len),
        spec_mem_range_writable_ns(s0, out_ptr, aligned_len),
        spec_ranges_disjoint(out_ptr, aligned_len, in_ptr, aligned_len),
        spec_ranges_disjoint(out_ptr, aligned_len, frame, 272),
        spec_ranges_disjoint(in_ptr, aligned_len, frame, 272),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12 && pt.len() == aligned_len,
        spec_mem_bytes(s0.mem, in_ptr, aligned_len) == pt,
        spec_mem_bytes(s0.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk),
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
    ensures
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (p0, p1, p2, p3) = spec_ct_group_pairs(ct, 0);
            spec_exec_n_from(code, code_base, exts, 132, s0, 98) == Some(sf)
                && sf.regs.len() == 128 && sf.ymm.len() == 512
                && sf.rip == code_base.wrapping_add(0x483u64)
                && spec_perms_eq(s0, sf)
                && spec_reg64(sf, REG_RDX) == 6u64
                && spec_reg64(sf, REG_RSI) == in_ptr.wrapping_add(64u64)
                && spec_reg64(sf, REG_RDI) == out_ptr.wrapping_add(64u64)
                && spec_reg64(sf, REG_R11) == (aligned_len - 64) as u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_RSI && r != REG_RDI && r != REG_R11
                    ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && (forall|r: u8| 4 <= r < 14u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r))
                && spec_mem_bytes(sf.mem, out_ptr, 64) == ct.subrange(0, 64)
                && spec_mem_bytes(sf.mem, frame, 16) == spec_pair_to_xmm(p0.0, p0.1)
                && spec_mem_bytes(sf.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(p1.0, p1.1)
                && spec_mem_bytes(sf.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(p2.0, p2.1)
                && spec_mem_bytes(sf.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(p3.0, p3.1)
                && spec_mem_eq_outside3(s0.mem, sf.mem, out_ptr, 64, frame, 64, frame, 0)
        }),
{
    let s1 = lemma_stitched_aes_init4(code, code_base, exts, 132, s0, 0x2c1int, frame, 2u32, nonce, rk);
    let b0 = spec_aes128_ctr_block(nonce, 2u32);
    let b1 = spec_aes128_ctr_block(nonce, 3u32);
    let b2 = spec_aes128_ctr_block(nonce, 4u32);
    let b3 = spec_aes128_ctr_block(nonce, 5u32);
    let r0_0 = spec_xor16(b0, rk.subrange(0, 16));
    let r0_1 = spec_xor16(b1, rk.subrange(0, 16));
    let r0_2 = spec_xor16(b2, rk.subrange(0, 16));
    let r0_3 = spec_xor16(b3, rk.subrange(0, 16));
    let r1_0 = spec_aes128_round(r0_0, rk, 1); let r1_1 = spec_aes128_round(r0_1, rk, 1); let r1_2 = spec_aes128_round(r0_2, rk, 1); let r1_3 = spec_aes128_round(r0_3, rk, 1);
    let sr1 = lemma_stitched_aes_round4(code, code_base, exts, 157, s1, 0x313int, 1, rk_ptr, rk, r0_0, r0_1, r0_2, r0_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, s1, sr1, 25, 5);
    let r2_0 = spec_aes128_round(r1_0, rk, 2); let r2_1 = spec_aes128_round(r1_1, rk, 2); let r2_2 = spec_aes128_round(r1_2, rk, 2); let r2_3 = spec_aes128_round(r1_3, rk, 2);
    let sr2 = lemma_stitched_aes_round4(code, code_base, exts, 162, sr1, 0x32cint, 2, rk_ptr, rk, r1_0, r1_1, r1_2, r1_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr1, sr2, 30, 5);
    let r3_0 = spec_aes128_round(r2_0, rk, 3); let r3_1 = spec_aes128_round(r2_1, rk, 3); let r3_2 = spec_aes128_round(r2_2, rk, 3); let r3_3 = spec_aes128_round(r2_3, rk, 3);
    let sr3 = lemma_stitched_aes_round4(code, code_base, exts, 167, sr2, 0x345int, 3, rk_ptr, rk, r2_0, r2_1, r2_2, r2_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr2, sr3, 35, 5);
    let r4_0 = spec_aes128_round(r3_0, rk, 4); let r4_1 = spec_aes128_round(r3_1, rk, 4); let r4_2 = spec_aes128_round(r3_2, rk, 4); let r4_3 = spec_aes128_round(r3_3, rk, 4);
    let sr4 = lemma_stitched_aes_round4(code, code_base, exts, 172, sr3, 0x35eint, 4, rk_ptr, rk, r3_0, r3_1, r3_2, r3_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr3, sr4, 40, 5);
    let r5_0 = spec_aes128_round(r4_0, rk, 5); let r5_1 = spec_aes128_round(r4_1, rk, 5); let r5_2 = spec_aes128_round(r4_2, rk, 5); let r5_3 = spec_aes128_round(r4_3, rk, 5);
    let sr5 = lemma_stitched_aes_round4(code, code_base, exts, 177, sr4, 0x377int, 5, rk_ptr, rk, r4_0, r4_1, r4_2, r4_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr4, sr5, 45, 5);
    let r6_0 = spec_aes128_round(r5_0, rk, 6); let r6_1 = spec_aes128_round(r5_1, rk, 6); let r6_2 = spec_aes128_round(r5_2, rk, 6); let r6_3 = spec_aes128_round(r5_3, rk, 6);
    let sr6 = lemma_stitched_aes_round4(code, code_base, exts, 182, sr5, 0x390int, 6, rk_ptr, rk, r5_0, r5_1, r5_2, r5_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr5, sr6, 50, 5);
    let r7_0 = spec_aes128_round(r6_0, rk, 7); let r7_1 = spec_aes128_round(r6_1, rk, 7); let r7_2 = spec_aes128_round(r6_2, rk, 7); let r7_3 = spec_aes128_round(r6_3, rk, 7);
    let sr7 = lemma_stitched_aes_round4(code, code_base, exts, 187, sr6, 0x3a9int, 7, rk_ptr, rk, r6_0, r6_1, r6_2, r6_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr6, sr7, 55, 5);
    let r8_0 = spec_aes128_round(r7_0, rk, 8); let r8_1 = spec_aes128_round(r7_1, rk, 8); let r8_2 = spec_aes128_round(r7_2, rk, 8); let r8_3 = spec_aes128_round(r7_3, rk, 8);
    let sr8 = lemma_stitched_aes_round4(code, code_base, exts, 192, sr7, 0x3c2int, 8, rk_ptr, rk, r7_0, r7_1, r7_2, r7_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr7, sr8, 60, 5);
    let r9_0 = spec_aes128_round(r8_0, rk, 9); let r9_1 = spec_aes128_round(r8_1, rk, 9); let r9_2 = spec_aes128_round(r8_2, rk, 9); let r9_3 = spec_aes128_round(r8_3, rk, 9);
    let sr9 = lemma_stitched_aes_round4(code, code_base, exts, 197, sr8, 0x3deint, 9, rk_ptr, rk, r8_0, r8_1, r8_2, r8_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr8, sr9, 65, 5);
    let sr10 = lemma_stitched_aes_round4(code, code_base, exts, 202, sr9, 0x3faint, 10, rk_ptr, rk, r9_0, r9_1, r9_2, r9_3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr9, sr10, 70, 5);
    lemma_aes128_10rounds_eq_encrypt(rk, b0);
    lemma_aes128_10rounds_eq_encrypt(rk, b1);
    lemma_aes128_10rounds_eq_encrypt(rk, b2);
    lemma_aes128_10rounds_eq_encrypt(rk, b3);
    let ks0 = spec_aes128_encrypt_block(rk, b0);
    let ks1 = spec_aes128_encrypt_block(rk, b1);
    let ks2 = spec_aes128_encrypt_block(rk, b2);
    let ks3 = spec_aes128_encrypt_block(rk, b3);
    lemma_mem_range_readable_subrange(sr10, in_ptr, aligned_len, in_ptr, 64);
    lemma_mem_range_writable_subrange(sr10, out_ptr, aligned_len, out_ptr, 64);
    crate::simd_exec_aead::lemma_mem_range_no_sink_subrange(sr10, out_ptr, aligned_len, out_ptr, 64);
    let pt0 = pt.subrange(0, 64);
    assert(spec_mem_bytes(sr10.mem, in_ptr, 64) =~= pt0);
    let sx = lemma_stitched_aes_xor_stage4(code, code_base, exts, 207, sr10, 0x416int, in_ptr, out_ptr, frame, pt0, ks0, ks1, ks2, ks3);
    lemma_exec_seq(code, code_base, exts, 132, s0, sr10, sx, 75, 20);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, 0, 0);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, 0, 1);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, 0, 2);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, 0, 3);
    let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
    lemma_stitched_ct_len(rk, nonce, pt, aligned_len);
    assert(spec_ct_group_pairs(ct, 0) == (
        spec_be_block_to_pair(ct.subrange(0, 16)),
        spec_be_block_to_pair(ct.subrange(16, 32)),
        spec_be_block_to_pair(ct.subrange(32, 48)),
        spec_be_block_to_pair(ct.subrange(48, 64)),
    )) by { reveal(spec_ct_group_pairs); };
    assert(spec_mem_bytes(sx.mem, out_ptr, 64) =~= ct.subrange(0, 64)) by {
        assert forall|k: int| 0 <= k < 64 implies sx.mem[(out_ptr as int + k) as u64] == ct[k] by {
            if k < 16 { assert(sx.mem[(out_ptr as int + k) as u64] == spec_mem_bytes(sx.mem, out_ptr, 16)[k]); }
            else if k < 32 { assert(sx.mem[(out_ptr as int + k) as u64] == spec_mem_bytes(sx.mem, (out_ptr as int + 16) as u64, 16)[k - 16]); }
            else if k < 48 { assert(sx.mem[(out_ptr as int + k) as u64] == spec_mem_bytes(sx.mem, (out_ptr as int + 32) as u64, 16)[k - 32]); }
            else { assert(sx.mem[(out_ptr as int + k) as u64] == spec_mem_bytes(sx.mem, (out_ptr as int + 48) as u64, 16)[k - 48]); }
        };
    };
    let sa1 = lemma_decode_step_addsub_r64_64(code, code_base, 0x477int, exts[227], sx, false, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 132, s0, sx, sa1, 95);
    let sa2 = lemma_decode_step_addsub_r64_64(code, code_base, 0x47bint, exts[228], sa1, false, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 132, s0, sa1, sa2, 96);
    let sa3 = lemma_decode_step_addsub_r64_64(code, code_base, 0x47fint, exts[229], sa2, true, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 132, s0, sa2, sa3, 97);
    sa3
}

/// Loop guard (`0x483..0x48d`, 2 insts): `cmp r11, 64; jb .Lstitched_drain_ghash`.
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_loop_guard(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    rem: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x483u64),
        spec_reg64(s0, REG_R11) == rem,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(sf),
        sf.regs == s0.regs && sf.ymm == s0.ymm && sf.mem == s0.mem,
        spec_perms_eq(s0, sf),
        sf.rip == (if rem < 64u64 { code_base.wrapping_add(0x77bu64) } else { code_base.wrapping_add(0x48du64) }),
{
    assert(code[0x483] == 0x49u8 && code[0x484] == 0x83u8 && code[0x485] == 0xfbu8 && code[0x486] == 0x40u8);
    let sc = lemma_decode_step_cmp_r64_imm(code, code_base, 0x483int, exts[idx as int], s0, REG_R11, 64u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, sc, 0);
    assert(code[0x487] == 0x0fu8 && code[0x488] == 0x82u8 && code[0x489] == 0xeeu8 && code[0x48a] == 0x02u8 && code[0x48b] == 0u8 && code[0x48c] == 0u8);
    lemma_sext_u32_small_eq(0x2eeu32);
    assert((0x80u8 | 2u8) == 0x82u8 && (2u8 & 0xfu8) == 2u8) by (compute_only);
    assert((0x2eeu32 & 0xffu32) as u8 == 0xeeu8 && ((0x2eeu32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2eeu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2eeu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    assert(code_base.wrapping_add(0x487u64).wrapping_add(6u64).wrapping_add(0x2eeu64)
        == code_base.wrapping_add(0x77bu64)) by (bit_vector);
    let sj = lemma_decode_step_jcc(code, code_base, 0x487int, exts[(idx + 1) as int], sc, 2u8, true, 0x2eeu32, 0x77bint, rem < 64u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sc, sj, 1);
    sj
}

/// First half of one stitched loop iteration (`0x483..0x628`, 93 insts):
/// guard + `AES_INIT4` + Step A + R1..R2 + Step B + R3..R4 + Step C + R5..R6.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_loop_iter_first(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    in_base: u64,
    out_base: u64,
    aligned_len: nat,
    grp: nat,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
    h: (u64, u64),
    y_in: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 93,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x483u64),
        1 <= grp && (grp + 1) * 64 <= aligned_len && aligned_len <= 0x1000_0000 && aligned_len % 64 == 0,
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == (2 + grp * 4) as u64,
        spec_reg64(s0, REG_RSI) == in_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_RDI) == out_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_R11) == (aligned_len - grp * 64) as u64,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12 && pt.len() == aligned_len,
        spec_mem_bytes(s0.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk),
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
            spec_mem_bytes(s0.mem, frame, 16) == spec_pair_to_xmm(q0.0, q0.1)
                && spec_mem_bytes(s0.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(q1.0, q1.1)
                && spec_mem_bytes(s0.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(q2.0, q2.1)
                && spec_mem_bytes(s0.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(q3.0, q3.1)
        }),
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_xmm(s0, 7u8) == spec_pair_to_xmm(y_in.0, y_in.1)
                && spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s0, 12u8) == spec_bswap128_mask()
                && spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
    ensures
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (q0, q1, q2, _) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            let ctr = (2 + grp * 4) as u32;
            let (lo2, mi2, h2a) = spec_kmul3_acc(y_in, h, q0, q1, q2);
            spec_exec_n_from(code, code_base, exts, idx, s0, 93) == Some(sf)
                && sf.regs.len() == 128 && sf.ymm.len() == 512 && sf.mem == s0.mem
                && sf.rip == code_base.wrapping_add(0x628u64)
                && spec_perms_eq(s0, sf)
                && spec_reg64(sf, REG_RDX) == (2 + (grp + 1) * 4) as u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && spec_xmm(sf, 0u8) == spec_aes128_6rounds(rk, nonce, ctr)
                && spec_xmm(sf, 1u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(1u32))
                && spec_xmm(sf, 2u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(2u32))
                && spec_xmm(sf, 3u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(3u32))
                && spec_xmm(sf, 4u8) == spec_pair_to_xmm(lo2.0, lo2.1)
                && spec_xmm(sf, 5u8) == spec_pair_to_xmm(mi2.0, mi2.1)
                && spec_xmm(sf, 6u8) == spec_pair_to_xmm(h2a.0, h2a.1)
                && spec_xmm(sf, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(sf, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(sf, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(sf, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(sf, 12u8) == spec_bswap128_mask()
                && spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
{
    let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
    let (q0, q1, q2, _) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
    let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
    let ctr = (2 + grp * 4) as u32;
    let sj = lemma_stitched_loop_guard(code, code_base, exts, idx, s0, (aligned_len - grp * 64) as u64);
    let si = lemma_stitched_aes_init4(code, code_base, exts, idx + 2, sj, 0x48dint, frame, ctr, nonce, rk);
    lemma_exec_seq(code, code_base, exts, idx, s0, sj, si, 2, 25);
    assert(spec_reg64(si, REG_RCX) == rk_ptr && spec_reg64(si, REG_RSP) == frame);
    let b0 = spec_aes128_ctr_block(nonce, ctr);
    let b1 = spec_aes128_ctr_block(nonce, ctr.wrapping_add(1u32));
    let b2 = spec_aes128_ctr_block(nonce, ctr.wrapping_add(2u32));
    let b3 = spec_aes128_ctr_block(nonce, ctr.wrapping_add(3u32));
    let r0_0 = spec_xor16(b0, rk.subrange(0, 16)); let r0_1 = spec_xor16(b1, rk.subrange(0, 16));
    let r0_2 = spec_xor16(b2, rk.subrange(0, 16)); let r0_3 = spec_xor16(b3, rk.subrange(0, 16));
    let sa = lemma_stitched_ghash_step_a(code, code_base, exts, idx + 27, si, 0x4dfint, frame, y_in, q0, h4p);
    lemma_exec_seq(code, code_base, exts, idx, s0, si, sa, 27, 10);
    let (l0, m0, hi0) = spec_kmul_parts((q0.0 ^ y_in.0, q0.1 ^ y_in.1), h4p);
    let r1_0 = spec_aes128_round(r0_0, rk, 1); let r1_1 = spec_aes128_round(r0_1, rk, 1); let r1_2 = spec_aes128_round(r0_2, rk, 1); let r1_3 = spec_aes128_round(r0_3, rk, 1);
    let sr1 = lemma_stitched_aes_round4(code, code_base, exts, idx + 37, sa, 0x512int, 1, rk_ptr, rk, r0_0, r0_1, r0_2, r0_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sa, sr1, 37, 5);
    let r2_0 = spec_aes128_round(r1_0, rk, 2); let r2_1 = spec_aes128_round(r1_1, rk, 2); let r2_2 = spec_aes128_round(r1_2, rk, 2); let r2_3 = spec_aes128_round(r1_3, rk, 2);
    let sr2 = lemma_stitched_aes_round4(code, code_base, exts, idx + 42, sr1, 0x52bint, 2, rk_ptr, rk, r1_0, r1_1, r1_2, r1_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr1, sr2, 42, 5);
    let sb = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx + 47, sr2, 0x544int, 0x10u32, 10u8, frame, q1, h3p, l0, m0, hi0);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr2, sb, 47, 13);
    let (l1, m1, hi1) = spec_kmul_parts(q1, h3p);
    let lo1 = (l0.0 ^ l1.0, l0.1 ^ l1.1); let mi1 = (m0.0 ^ m1.0, m0.1 ^ m1.1); let h1a = (hi0.0 ^ hi1.0, hi0.1 ^ hi1.1);
    let r3_0 = spec_aes128_round(r2_0, rk, 3); let r3_1 = spec_aes128_round(r2_1, rk, 3); let r3_2 = spec_aes128_round(r2_2, rk, 3); let r3_3 = spec_aes128_round(r2_3, rk, 3);
    let sr3 = lemma_stitched_aes_round4(code, code_base, exts, idx + 60, sb, 0x584int, 3, rk_ptr, rk, r2_0, r2_1, r2_2, r2_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sb, sr3, 60, 5);
    let r4_0 = spec_aes128_round(r3_0, rk, 4); let r4_1 = spec_aes128_round(r3_1, rk, 4); let r4_2 = spec_aes128_round(r3_2, rk, 4); let r4_3 = spec_aes128_round(r3_3, rk, 4);
    let sr4 = lemma_stitched_aes_round4(code, code_base, exts, idx + 65, sr3, 0x59dint, 4, rk_ptr, rk, r3_0, r3_1, r3_2, r3_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr3, sr4, 65, 5);
    let scc = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx + 70, sr4, 0x5b6int, 0x20u32, 9u8, frame, q2, h2p, lo1, mi1, h1a);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr4, scc, 70, 13);
    let r5_0 = spec_aes128_round(r4_0, rk, 5); let r5_1 = spec_aes128_round(r4_1, rk, 5); let r5_2 = spec_aes128_round(r4_2, rk, 5); let r5_3 = spec_aes128_round(r4_3, rk, 5);
    let sr5 = lemma_stitched_aes_round4(code, code_base, exts, idx + 83, scc, 0x5f6int, 5, rk_ptr, rk, r4_0, r4_1, r4_2, r4_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, scc, sr5, 83, 5);
    let sr6 = lemma_stitched_aes_round4(code, code_base, exts, idx + 88, sr5, 0x60fint, 6, rk_ptr, rk, r5_0, r5_1, r5_2, r5_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr5, sr6, 88, 5);
    assert(spec_xmm(sr6, 0u8) == spec_aes128_6rounds(rk, nonce, ctr)
        && spec_xmm(sr6, 1u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(1u32))
        && spec_xmm(sr6, 2u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(2u32))
        && spec_xmm(sr6, 3u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(3u32))) by {
        reveal(spec_aes128_6rounds);
    };
    let (l2, m2, hi2) = spec_kmul_parts(q2, h2p);
    let lo2 = (lo1.0 ^ l2.0, lo1.1 ^ l2.1);
    let mi2 = (mi1.0 ^ m2.0, mi1.1 ^ m2.1);
    let h2a = (h1a.0 ^ hi2.0, h1a.1 ^ hi2.1);
    assert(spec_kmul3_acc(y_in, h, q0, q1, q2) == (lo2, mi2, h2a)) by {
        reveal(spec_kmul3_acc);
    };
    assert(ctr.wrapping_add(4u32) as u64 == (2 + (grp + 1) * 4) as u64);
    assert(spec_reg64(sr6, REG_RDX) == (2 + (grp + 1) * 4) as u64);
    assert(spec_xmm(sr6, 4u8) == spec_xmm(scc, 4u8)
        && spec_xmm(sr6, 5u8) == spec_xmm(scc, 5u8)
        && spec_xmm(sr6, 6u8) == spec_xmm(scc, 6u8)) by {
        assert(spec_xmm(sr5, 4u8) == spec_xmm(scc, 4u8) && spec_xmm(sr5, 5u8) == spec_xmm(scc, 5u8) && spec_xmm(sr5, 6u8) == spec_xmm(scc, 6u8));
    };
    assert(spec_xmm(sr6, 4u8) == spec_pair_to_xmm(lo2.0, lo2.1)
        && spec_xmm(sr6, 5u8) == spec_pair_to_xmm(mi2.0, mi2.1)
        && spec_xmm(sr6, 6u8) == spec_pair_to_xmm(h2a.0, h2a.1));
    assert forall|r: u8| 8 <= r < 14u8 implies spec_xmm(sr6, r) == spec_xmm(s0, r) by {
        assert(spec_xmm(si, r) == spec_xmm(sj, r));
        assert(spec_xmm(sa, r) == spec_xmm(si, r));
        assert(spec_xmm(sr1, r) == spec_xmm(sa, r));
        assert(spec_xmm(sr2, r) == spec_xmm(sr1, r));
        assert(spec_xmm(sb, r) == spec_xmm(sr2, r));
        assert(spec_xmm(sr3, r) == spec_xmm(sb, r));
        assert(spec_xmm(sr4, r) == spec_xmm(sr3, r));
        assert(spec_xmm(scc, r) == spec_xmm(sr4, r));
        assert(spec_xmm(sr5, r) == spec_xmm(scc, r));
    };
    assert(spec_xmm(sr6, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
        && spec_xmm(sr6, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
        && spec_xmm(sr6, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
        && spec_xmm(sr6, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
        && spec_xmm(sr6, 12u8) == spec_bswap128_mask()
        && spec_xmm(sr6, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64));
    assert(spec_exec_n_from(code, code_base, exts, idx, s0, 93) == Some(sr6));
    assert(sr6.regs.len() == 128 && sr6.ymm.len() == 512 && sr6.mem == s0.mem);
    assert(sr6.rip == code_base.wrapping_add(0x628u64));
    assert(spec_perms_eq(s0, sr6));
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX implies spec_reg64(sr6, r) == spec_reg64(s0, r) by {
        assert(sr6.regs == si.regs);
        assert(spec_reg64(si, r) == spec_reg64(sj, r));
        assert(sj.regs == s0.regs);
    };
    sr6
}

/// Second middle phase of one stitched loop iteration (`0x628..0x709`, 44 insts):
/// Step D + R7..R8 + Step E (REDUCE -> `xmm7`) + R9..R10.
#[verifier::rlimit(55)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_loop_iter_second(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    ctr: u32,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    h: (u64, u64),
    y_in: (u64, u64),
    q0: (u64, u64),
    q1: (u64, u64),
    q2: (u64, u64),
    q3: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 44,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x628u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12,
        spec_mem_bytes(s0.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(q3.0, q3.1),
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            let (lo2, mi2, h2a) = spec_kmul3_acc(y_in, h, q0, q1, q2);
            spec_xmm(s0, 0u8) == spec_aes128_6rounds(rk, nonce, ctr)
                && spec_xmm(s0, 1u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(1u32))
                && spec_xmm(s0, 2u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(2u32))
                && spec_xmm(s0, 3u8) == spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(3u32))
                && spec_xmm(s0, 4u8) == spec_pair_to_xmm(lo2.0, lo2.1)
                && spec_xmm(s0, 5u8) == spec_pair_to_xmm(mi2.0, mi2.1)
                && spec_xmm(s0, 6u8) == spec_pair_to_xmm(h2a.0, h2a.1)
                && spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s0, 12u8) == spec_bswap128_mask()
                && spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
    ensures
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            let y_next = spec_ghash_step4(y_in, h, q0, q1, q2, q3);
            spec_exec_n_from(code, code_base, exts, idx, s0, 44) == Some(sf)
                && sf.regs == s0.regs && sf.ymm.len() == 512 && sf.mem == s0.mem
                && sf.rip == code_base.wrapping_add(0x709u64)
                && spec_perms_eq(s0, sf)
                && spec_xmm(sf, 0u8) == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr))
                && spec_xmm(sf, 1u8) == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(1u32)))
                && spec_xmm(sf, 2u8) == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(2u32)))
                && spec_xmm(sf, 3u8) == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(3u32)))
                && spec_xmm(sf, 7u8) == spec_pair_to_xmm(y_next.0, y_next.1)
                && spec_xmm(sf, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(sf, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(sf, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(sf, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(sf, 12u8) == spec_bswap128_mask()
                && spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
{
    let (h1p, _, _, _) = spec_stitched_h_powers(h);
    let (lo2, mi2, h2a) = spec_kmul3_acc(y_in, h, q0, q1, q2);
    let r6_0 = spec_aes128_6rounds(rk, nonce, ctr);
    let r6_1 = spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(1u32));
    let r6_2 = spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(2u32));
    let r6_3 = spec_aes128_6rounds(rk, nonce, ctr.wrapping_add(3u32));
    let sd = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx, s0, 0x628int, 0x30u32, 8u8, frame, q3, h1p, lo2, mi2, h2a);
    let (l3, m3, hi3) = spec_kmul_parts(q3, h1p);
    let lo3 = (lo2.0 ^ l3.0, lo2.1 ^ l3.1); let mi3 = (mi2.0 ^ m3.0, mi2.1 ^ m3.1); let h3a = (h2a.0 ^ hi3.0, h2a.1 ^ hi3.1);
    let r7_0 = spec_aes128_round(r6_0, rk, 7); let r7_1 = spec_aes128_round(r6_1, rk, 7);
    let r7_2 = spec_aes128_round(r6_2, rk, 7); let r7_3 = spec_aes128_round(r6_3, rk, 7);
    let sr7 = lemma_stitched_aes_round4(code, code_base, exts, idx + 13, sd, 0x668int, 7, rk_ptr, rk, r6_0, r6_1, r6_2, r6_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sd, sr7, 13, 5);
    let r8_0 = spec_aes128_round(r7_0, rk, 8); let r8_1 = spec_aes128_round(r7_1, rk, 8);
    let r8_2 = spec_aes128_round(r7_2, rk, 8); let r8_3 = spec_aes128_round(r7_3, rk, 8);
    let sr8 = lemma_stitched_aes_round4(code, code_base, exts, idx + 18, sr7, 0x681int, 8, rk_ptr, rk, r7_0, r7_1, r7_2, r7_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr7, sr8, 18, 5);
    let se = lemma_stitched_ghash_reduce(code, code_base, exts, idx + 23, sr8, 0x69dint, 7u8, lo3, mi3, h3a);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr8, se, 23, 11);
    lemma_stitched_4block_reduce(y_in, h, q0, q1, q2, q3);
    let r9_0 = spec_aes128_round(r8_0, rk, 9); let r9_1 = spec_aes128_round(r8_1, rk, 9);
    let r9_2 = spec_aes128_round(r8_2, rk, 9); let r9_3 = spec_aes128_round(r8_3, rk, 9);
    let sr9 = lemma_stitched_aes_round4(code, code_base, exts, idx + 34, se, 0x6d1int, 9, rk_ptr, rk, r8_0, r8_1, r8_2, r8_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, se, sr9, 34, 5);
    let sr10 = lemma_stitched_aes_round4(code, code_base, exts, idx + 39, sr9, 0x6edint, 10, rk_ptr, rk, r9_0, r9_1, r9_2, r9_3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr9, sr10, 39, 5);
    lemma_aes128_6_plus_4_eq_encrypt(rk, nonce, ctr);
    lemma_aes128_6_plus_4_eq_encrypt(rk, nonce, ctr.wrapping_add(1u32));
    lemma_aes128_6_plus_4_eq_encrypt(rk, nonce, ctr.wrapping_add(2u32));
    lemma_aes128_6_plus_4_eq_encrypt(rk, nonce, ctr.wrapping_add(3u32));
    sr10
}

/// One stitched loop iteration (`0x483..0x77b`, 161 insts): GHASH group `grp - 1` interleaved
/// with AES-128-CTR encryption & staging of group `grp`.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_loop_iter(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    in_base: u64,
    out_base: u64,
    aligned_len: nat,
    grp: nat,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
    h: (u64, u64),
    y_in: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 161,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x483u64),
        1 <= grp && (grp + 1) * 64 <= aligned_len && aligned_len <= 0x1000_0000 && aligned_len % 64 == 0,
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == (2 + grp * 4) as u64,
        spec_reg64(s0, REG_RSI) == in_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_RDI) == out_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_R11) == (aligned_len - grp * 64) as u64,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_base as nat + aligned_len <= u64::MAX as nat + 1,
        out_base as nat + aligned_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, in_base, aligned_len),
        spec_mem_range_writable_ns(s0, out_base, aligned_len),
        spec_ranges_disjoint(out_base, aligned_len, in_base, aligned_len),
        spec_ranges_disjoint(out_base, aligned_len, frame, 272),
        spec_ranges_disjoint(in_base, aligned_len, frame, 272),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12 && pt.len() == aligned_len,
        spec_mem_bytes(s0.mem, in_base, aligned_len) == pt,
        spec_mem_bytes(s0.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk),
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
            spec_mem_bytes(s0.mem, frame, 16) == spec_pair_to_xmm(q0.0, q0.1)
                && spec_mem_bytes(s0.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(q1.0, q1.1)
                && spec_mem_bytes(s0.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(q2.0, q2.1)
                && spec_mem_bytes(s0.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(q3.0, q3.1)
        }),
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_xmm(s0, 7u8) == spec_pair_to_xmm(y_in.0, y_in.1)
                && spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s0, 12u8) == spec_bswap128_mask()
                && spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
    ensures
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
            let y_next = spec_ghash_step4(y_in, h, q0, q1, q2, q3);
            let (p0, p1, p2, p3) = spec_ct_group_pairs(ct, (grp * 64) as int);
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_exec_n_from(code, code_base, exts, idx, s0, 161) == Some(sf)
                && sf.regs.len() == 128 && sf.ymm.len() == 512
                && sf.rip == code_base.wrapping_add(0x483u64)
                && spec_perms_eq(s0, sf)
                && spec_reg64(sf, REG_RDX) == (2 + (grp + 1) * 4) as u64
                && spec_reg64(sf, REG_RSI) == in_base.wrapping_add(((grp + 1) * 64) as u64)
                && spec_reg64(sf, REG_RDI) == out_base.wrapping_add(((grp + 1) * 64) as u64)
                && spec_reg64(sf, REG_R11) == (aligned_len - (grp + 1) * 64) as u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_RSI && r != REG_RDI && r != REG_R11
                    ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && spec_xmm(sf, 7u8) == spec_pair_to_xmm(y_next.0, y_next.1)
                && spec_xmm(sf, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(sf, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(sf, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(sf, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(sf, 12u8) == spec_bswap128_mask()
                && spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
                && spec_mem_bytes(sf.mem, (out_base as int + (grp * 64) as int) as u64, 64) == ct.subrange((grp * 64) as int, ((grp + 1) * 64) as int)
                && spec_mem_bytes(sf.mem, frame, 16) == spec_pair_to_xmm(p0.0, p0.1)
                && spec_mem_bytes(sf.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(p1.0, p1.1)
                && spec_mem_bytes(sf.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(p2.0, p2.1)
                && spec_mem_bytes(sf.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(p3.0, p3.1)
                && spec_mem_eq_outside3(s0.mem, sf.mem, (out_base as int + (grp * 64) as int) as u64, 64, frame, 64, frame, 0)
        }),
{
    let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
    let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
    let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
    let ctr = (2 + grp * 4) as u32;
    let in_cur = (in_base as int + (grp * 64) as int) as u64;
    let out_cur = (out_base as int + (grp * 64) as int) as u64;
    assert(in_cur == in_base.wrapping_add((grp * 64) as u64)
        && out_cur == out_base.wrapping_add((grp * 64) as u64));
    let sr6 = lemma_stitched_loop_iter_first(code, code_base, exts, idx, s0, frame, rk_ptr, in_base, out_base, aligned_len, grp, rk, nonce, pt, h, y_in);
    assert(spec_reg64(sr6, REG_RSP) == frame && spec_reg64(sr6, REG_RCX) == rk_ptr
        && spec_reg64(sr6, REG_RSI) == in_cur && spec_reg64(sr6, REG_RDI) == out_cur
        && spec_reg64(sr6, REG_R11) == (aligned_len - grp * 64) as u64);
    let sr10 = lemma_stitched_loop_iter_second(code, code_base, exts, idx + 93, sr6, frame, rk_ptr, ctr, rk, nonce, h, y_in, q0, q1, q2, q3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr6, sr10, 93, 44);
    let ks0 = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr));
    let ks1 = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(1u32)));
    let ks2 = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(2u32)));
    let ks3 = spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add(3u32)));
    // [137..157] AES_XOR_STAGE4
    lemma_mem_range_readable_subrange(sr10, in_base, aligned_len, in_cur, 64);
    lemma_mem_range_writable_subrange(sr10, out_base, aligned_len, out_cur, 64);
    crate::simd_exec_aead::lemma_mem_range_no_sink_subrange(sr10, out_base, aligned_len, out_cur, 64);
    let pt_g = pt.subrange((grp * 64) as int, ((grp + 1) * 64) as int);
    assert(spec_mem_bytes(sr10.mem, in_cur, 64) =~= pt_g);
    let sx = lemma_stitched_aes_xor_stage4(code, code_base, exts, idx + 137, sr10, 0x709int, in_cur, out_cur, frame, pt_g, ks0, ks1, ks2, ks3);
    lemma_exec_seq(code, code_base, exts, idx, s0, sr10, sx, 137, 20);
    lemma_stitched_ct_len(rk, nonce, pt, aligned_len);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, grp, 0);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, grp, 1);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, grp, 2);
    lemma_ctr_block_matches_stitched_ct(rk, nonce, pt, aligned_len, grp, 3);
    assert(pt_g.subrange(0, 16) =~= pt.subrange((grp * 64) as int, (grp * 64) as int + 16)
        && pt_g.subrange(16, 32) =~= pt.subrange((grp * 64) as int + 16, (grp * 64) as int + 32)
        && pt_g.subrange(32, 48) =~= pt.subrange((grp * 64) as int + 32, (grp * 64) as int + 48)
        && pt_g.subrange(48, 64) =~= pt.subrange((grp * 64) as int + 48, (grp * 64) as int + 64));
    assert(spec_ct_group_pairs(ct, (grp * 64) as int) == (
        spec_be_block_to_pair(ct.subrange((grp * 64) as int, (grp * 64) as int + 16)),
        spec_be_block_to_pair(ct.subrange((grp * 64) as int + 16, (grp * 64) as int + 32)),
        spec_be_block_to_pair(ct.subrange((grp * 64) as int + 32, (grp * 64) as int + 48)),
        spec_be_block_to_pair(ct.subrange((grp * 64) as int + 48, (grp * 64) as int + 64)),
    )) by { reveal(spec_ct_group_pairs); };
    assert(spec_mem_bytes(sx.mem, out_cur, 64) =~= ct.subrange((grp * 64) as int, ((grp + 1) * 64) as int)) by {
        assert forall|k: int| 0 <= k < 64 implies #[trigger] sx.mem[(out_cur as int + k) as u64] == ct[(grp * 64) as int + k] by {
            if k < 16 { assert(sx.mem[(out_cur as int + k) as u64] == spec_mem_bytes(sx.mem, out_cur, 16)[k]); }
            else if k < 32 { assert(sx.mem[(out_cur as int + k) as u64] == spec_mem_bytes(sx.mem, (out_cur as int + 16) as u64, 16)[k - 16]); }
            else if k < 48 { assert(sx.mem[(out_cur as int + k) as u64] == spec_mem_bytes(sx.mem, (out_cur as int + 32) as u64, 16)[k - 32]); }
            else { assert(sx.mem[(out_cur as int + k) as u64] == spec_mem_bytes(sx.mem, (out_cur as int + 48) as u64, 16)[k - 48]); }
        };
    };
    // [157..161] add rsi, 64; add rdi, 64; sub r11, 64; jmp +0x483
    let sa1 = lemma_decode_step_addsub_r64_64(code, code_base, 0x76aint, exts[(idx + 157) as int], sx, false, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sx, sa1, 157);
    let sa2 = lemma_decode_step_addsub_r64_64(code, code_base, 0x76eint, exts[(idx + 158) as int], sa1, false, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sa1, sa2, 158);
    let sa3 = lemma_decode_step_addsub_r64_64(code, code_base, 0x772int, exts[(idx + 159) as int], sa2, true, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sa2, sa3, 159);
    let off_g = (grp * 64) as u64;
    let off_g1 = ((grp + 1) * 64) as u64;
    assert(in_base.wrapping_add(off_g).wrapping_add(64u64) == in_base.wrapping_add(off_g1)
        && out_base.wrapping_add(off_g).wrapping_add(64u64) == out_base.wrapping_add(off_g1)) by (bit_vector)
        requires off_g <= 0x1000_0000u64, off_g1 == off_g.wrapping_add(64u64);
    let rel_back: u32 = 0xffff_fd08u32;
    assert(code[0x776] == 0xe9u8 && code[0x777] == 0x08u8 && code[0x778] == 0xfdu8 && code[0x779] == 0xffu8 && code[0x77a] == 0xffu8);
    lemma_sext_u32_neg_eq(rel_back, -760i64);
    assert((0xffff_fd08u32 & 0xffu32) as u8 == 0x08u8 && ((0xffff_fd08u32 >> 8u32) & 0xffu32) as u8 == 0xfdu8
        && ((0xffff_fd08u32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_fd08u32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    assert(code_base.wrapping_add(0x776u64).wrapping_add(5u64).wrapping_add((-760i64) as u64)
        == code_base.wrapping_add(0x483u64)) by (bit_vector);
    let sbk = lemma_decode_step_jmp(code, code_base, 0x776int, exts[(idx + 160) as int], sa3, true, rel_back, 0x483int);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sa3, sbk, 160);
    assert(spec_reg64(sbk, REG_RDX) == (2 + (grp + 1) * 4) as u64
        && spec_reg64(sbk, REG_RSI) == in_base.wrapping_add(((grp + 1) * 64) as u64)
        && spec_reg64(sbk, REG_RDI) == out_base.wrapping_add(((grp + 1) * 64) as u64)
        && spec_reg64(sbk, REG_R11) == (aligned_len - (grp + 1) * 64) as u64) by {
        assert(spec_reg64(sa1, REG_RDX) == spec_reg64(sx, REG_RDX)
            && spec_reg64(sa2, REG_RDX) == spec_reg64(sa1, REG_RDX)
            && spec_reg64(sa3, REG_RDX) == spec_reg64(sa2, REG_RDX));
        assert(spec_reg64(sa2, REG_RSI) == spec_reg64(sa1, REG_RSI)
            && spec_reg64(sa3, REG_RSI) == spec_reg64(sa2, REG_RSI));
        assert(spec_reg64(sa3, REG_RDI) == spec_reg64(sa2, REG_RDI));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_RSI && r != REG_RDI && r != REG_R11 implies
        spec_reg64(sbk, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(sr6, r) == spec_reg64(s0, r));
        assert(spec_reg64(sa1, r) == spec_reg64(sx, r));
        assert(spec_reg64(sa2, r) == spec_reg64(sa1, r));
        assert(spec_reg64(sa3, r) == spec_reg64(sa2, r));
    };
    sbk
}

proof fn lemma_mem_bytes_eq_of_outside3(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
    a3: u64,
    n3: nat,
    base: u64,
    len: nat,
)
    requires
        spec_mem_eq_outside3(m0, m1, a1, n1, a2, n2, a3, n3),
        base as nat + len <= u64::MAX as nat + 1,
        spec_ranges_disjoint(base, len, a1, n1),
        spec_ranges_disjoint(base, len, a2, n2),
        spec_ranges_disjoint(base, len, a3, n3),
    ensures
        spec_mem_bytes(m1, base, len) == spec_mem_bytes(m0, base, len),
{
    assert forall|i: int| 0 <= i < len as int implies #[trigger] spec_mem_bytes(m1, base, len)[i] == spec_mem_bytes(m0, base, len)[i] by {
        let addr = ((base as nat) + (i as nat)) as u64;
        assert(m1[addr] == m0[addr]);
    };
    assert(spec_mem_bytes(m1, base, len) =~= spec_mem_bytes(m0, base, len));
}

/// Inductive loop over remaining groups `grp..total_groups`, ending with `jb +0x77b` taken.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
    rk_ptr: u64,
    in_base: u64,
    out_base: u64,
    total_groups: nat,
    grp: nat,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    pt: Seq<u8>,
    h: (u64, u64),
    y_in: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        1 <= grp <= total_groups,
        total_groups * 64 <= 0x1000_0000,
        exts.len() >= idx + ((total_groups - grp) as nat) * 161 + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x483u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == (2 + grp * 4) as u64,
        spec_reg64(s0, REG_RSI) == in_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_RDI) == out_base.wrapping_add((grp * 64) as u64),
        spec_reg64(s0, REG_R11) == ((total_groups - grp) * 64) as u64,
        frame as nat + 272 <= u64::MAX as nat + 1,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_base as nat + total_groups * 64 <= u64::MAX as nat + 1,
        out_base as nat + total_groups * 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, in_base, total_groups * 64),
        spec_mem_range_writable_ns(s0, out_base, total_groups * 64),
        spec_ranges_disjoint(out_base, total_groups * 64, in_base, total_groups * 64),
        spec_ranges_disjoint(out_base, total_groups * 64, frame, 272),
        spec_ranges_disjoint(out_base, total_groups * 64, rk_ptr, 176),
        spec_ranges_disjoint(in_base, total_groups * 64, frame, 272),
        spec_ranges_disjoint(frame, 272, rk_ptr, 176),
        rk.len() == 176 && spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        nonce.len() == 12 && pt.len() == total_groups * 64,
        spec_mem_bytes(s0.mem, in_base, total_groups * 64) == pt,
        spec_mem_bytes(s0.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk),
        ({
            let ct = spec_stitched_ct(rk, nonce, pt, total_groups * 64);
            let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
            spec_mem_bytes(s0.mem, out_base, grp * 64) == ct.subrange(0, (grp * 64) as int)
                && spec_mem_bytes(s0.mem, frame, 16) == spec_pair_to_xmm(q0.0, q0.1)
                && spec_mem_bytes(s0.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(q1.0, q1.1)
                && spec_mem_bytes(s0.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(q2.0, q2.1)
                && spec_mem_bytes(s0.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(q3.0, q3.1)
        }),
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_xmm(s0, 7u8) == spec_pair_to_xmm(y_in.0, y_in.1)
                && spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s0, 12u8) == spec_bswap128_mask()
                && spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
    ensures
        ({
            let aligned_len = total_groups * 64;
            let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
            let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((total_groups - 1) * 64) as int);
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            let steps = ((total_groups - grp) as nat) * 161 + 2;
            spec_exec_n_from(code, code_base, exts, idx, s0, steps) == Some(sf)
                && sf.regs.len() == 128 && sf.ymm.len() == 512
                && sf.rip == code_base.wrapping_add(0x77bu64)
                && spec_perms_eq(s0, sf)
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_RSI && r != REG_RDI && r != REG_R11
                    ==> spec_reg64(sf, r) == spec_reg64(s0, r))
                && spec_xmm(sf, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(sf, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(sf, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(sf, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(sf, 12u8) == spec_bswap128_mask()
                && spec_xmm(sf, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
                && spec_mem_bytes(sf.mem, out_base, aligned_len) == ct
                && spec_mem_bytes(sf.mem, frame, 16) == spec_pair_to_xmm(q0.0, q0.1)
                && spec_mem_bytes(sf.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(q1.0, q1.1)
                && spec_mem_bytes(sf.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(q2.0, q2.1)
                && spec_mem_bytes(sf.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(q3.0, q3.1)
                && spec_mem_eq_outside3(s0.mem, sf.mem, out_base, aligned_len, frame, 64, frame, 0)
                && (exists|y_pre_last: (u64, u64)|
                    spec_xmm(sf, 7u8) == spec_pair_to_xmm(y_pre_last.0, y_pre_last.1)
                    && spec_ghash_update_from(y_in.1, y_in.0, h.1, h.0, ct, ((grp - 1) * 64) as nat)
                        == spec_ghash_update_from(y_pre_last.1, y_pre_last.0, h.1, h.0, ct, ((total_groups - 1) * 64) as nat))
        }),
    decreases total_groups - grp,
{
    let aligned_len = total_groups * 64;
    let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
    lemma_stitched_ct_len(rk, nonce, pt, aligned_len);
    if grp == total_groups {
        let sj = lemma_stitched_loop_guard(code, code_base, exts, idx, s0, 0u64);
        assert(ct.subrange(0, aligned_len as int) =~= ct);
        assert(spec_xmm(sj, 7u8) == spec_pair_to_xmm(y_in.0, y_in.1));
        sj
    } else {
        let s1 = lemma_stitched_loop_iter(code, code_base, exts, idx, s0, frame, rk_ptr, in_base, out_base, aligned_len, grp, rk, nonce, pt, h, y_in);
        let out_cur = (out_base as int + (grp * 64) as int) as u64;
        let (q0, q1, q2, q3) = spec_ct_group_pairs(ct, ((grp - 1) * 64) as int);
        let y_next = spec_ghash_step4(y_in, h, q0, q1, q2, q3);
        lemma_ghash_update_from_step4(y_in, h, ct, ((grp - 1) * 64) as nat);
        lemma_mem_bytes_eq_of_outside3(s0.mem, s1.mem, out_cur, 64, frame, 64, frame, 0, rk_ptr, 176);
        lemma_mem_bytes_eq_of_outside3(s0.mem, s1.mem, out_cur, 64, frame, 64, frame, 0, in_base, aligned_len);
        lemma_mem_bytes_eq_of_outside3(s0.mem, s1.mem, out_cur, 64, frame, 64, frame, 0, (frame as int + 0x40) as u64, 16);
        lemma_mem_bytes_eq_of_outside3(s0.mem, s1.mem, out_cur, 64, frame, 64, frame, 0, out_base, grp * 64);
        assert(spec_mem_bytes(s1.mem, out_base, (grp + 1) * 64) =~= ct.subrange(0, ((grp + 1) * 64) as int)) by {
            assert forall|k: int| 0 <= k < ((grp + 1) * 64) as int implies #[trigger] s1.mem[(out_base as int + k) as u64] == ct[k] by {
                if k < (grp * 64) as int {
                    assert(s1.mem[(out_base as int + k) as u64] == spec_mem_bytes(s1.mem, out_base, grp * 64)[k]);
                } else {
                    let kk = k - (grp * 64) as int;
                    assert(s1.mem[(out_base as int + k) as u64] == spec_mem_bytes(s1.mem, out_cur, 64)[kk]);
                }
            };
        };
        let sf = lemma_stitched_loop(code, code_base, exts, idx + 161, s1, frame, rk_ptr, in_base, out_base, total_groups, grp + 1, rk, nonce, pt, h, y_next);
        lemma_exec_seq(code, code_base, exts, idx, s0, s1, sf, 161, ((total_groups - (grp + 1)) as nat) * 161 + 2);
        assert(spec_mem_eq_outside3(s0.mem, s1.mem, out_base, aligned_len, frame, 64, frame, 0));
        lemma_mem_eq_outside3_trans(s0.mem, s1.mem, sf.mem, out_base, aligned_len, frame, 64, frame, 0);
        sf
    }
}

/// Final GHASH drain + store `[r9]` (`0x77b..0x8ac`, 62 insts).
#[verifier::rlimit(55)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_drain(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
    y_ptr: u64,
    h: (u64, u64),
    y_in: (u64, u64),
    x0: (u64, u64),
    x1: (u64, u64),
    x2: (u64, u64),
    x3: (u64, u64),
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 62,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x77bu64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_R9) == y_ptr,
        frame as nat + 272 <= u64::MAX as nat + 1,
        y_ptr as nat + 16 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_range_writable_ns(s0, y_ptr, 16),
        spec_mem_bytes(s0.mem, frame, 16) == spec_pair_to_xmm(x0.0, x0.1),
        spec_mem_bytes(s0.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(x1.0, x1.1),
        spec_mem_bytes(s0.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(x2.0, x2.1),
        spec_mem_bytes(s0.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(x3.0, x3.1),
        ({
            let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
            spec_xmm(s0, 7u8) == spec_pair_to_xmm(y_in.0, y_in.1)
                && spec_xmm(s0, 8u8) == spec_pair_to_xmm(h1p.0, h1p.1)
                && spec_xmm(s0, 9u8) == spec_pair_to_xmm(h2p.0, h2p.1)
                && spec_xmm(s0, 10u8) == spec_pair_to_xmm(h3p.0, h3p.1)
                && spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1)
                && spec_xmm(s0, 12u8) == spec_bswap128_mask()
                && spec_xmm(s0, 13u8) == spec_pair_to_xmm(1u64, 0xc200_0000_0000_0000u64)
        }),
    ensures
        ({
            let yf = spec_ghash_step4(y_in, h, x0, x1, x2, x3);
            spec_exec_n_from(code, code_base, exts, idx, s0, 62) == Some(sf)
                && sf.regs == s0.regs && sf.ymm.len() == 512
                && sf.rip == code_base.wrapping_add(0x8acu64)
                && spec_perms_eq(s0, sf)
                && spec_mem_eq_outside(s0.mem, sf.mem, y_ptr, 16)
                && spec_read_u64_be(spec_mem_bytes(sf.mem, y_ptr, 16), 0) == yf.1
                && spec_read_u64_be(spec_mem_bytes(sf.mem, y_ptr, 16), 8) == yf.0
        }),
{
    lemma_ghash_vex_bits();
    let (h1p, h2p, h3p, h4p) = spec_stitched_h_powers(h);
    let a0 = (x0.0 ^ y_in.0, x0.1 ^ y_in.1);
    let (l0, m0, hi0) = spec_kmul_parts(a0, h4p);
    let sa = lemma_stitched_ghash_step_a(code, code_base, exts, idx, s0, 0x77bint, frame, y_in, x0, h4p);
    let (l1, m1, hi1) = spec_kmul_parts(x1, h3p);
    let lo1 = (l0.0 ^ l1.0, l0.1 ^ l1.1); let mi1 = (m0.0 ^ m1.0, m0.1 ^ m1.1); let h1a = (hi0.0 ^ hi1.0, hi0.1 ^ hi1.1);
    let sb = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx + 10, sa, 0x7aeint, 0x10u32, 10u8, frame, x1, h3p, l0, m0, hi0);
    lemma_exec_seq(code, code_base, exts, idx, s0, sa, sb, 10, 13);
    let (l2, m2, hi2) = spec_kmul_parts(x2, h2p);
    let lo2 = (lo1.0 ^ l2.0, lo1.1 ^ l2.1); let mi2 = (mi1.0 ^ m2.0, mi1.1 ^ m2.1); let h2a = (h1a.0 ^ hi2.0, h1a.1 ^ hi2.1);
    let sc = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx + 23, sb, 0x7eeint, 0x20u32, 9u8, frame, x2, h2p, lo1, mi1, h1a);
    lemma_exec_seq(code, code_base, exts, idx, s0, sb, sc, 23, 13);
    let (l3, m3, hi3) = spec_kmul_parts(x3, h1p);
    let lo3 = (lo2.0 ^ l3.0, lo2.1 ^ l3.1); let mi3 = (mi2.0 ^ m3.0, mi2.1 ^ m3.1); let h3a = (h2a.0 ^ hi3.0, h2a.1 ^ hi3.1);
    let sd = lemma_stitched_ghash_step_bcd(code, code_base, exts, idx + 36, sc, 0x82eint, 0x30u32, 8u8, frame, x3, h1p, lo2, mi2, h2a);
    lemma_exec_seq(code, code_base, exts, idx, s0, sc, sd, 36, 13);
    let se = lemma_stitched_ghash_reduce(code, code_base, exts, idx + 49, sd, 0x86eint, 7u8, lo3, mi3, h3a);
    lemma_exec_seq(code, code_base, exts, idx, s0, sd, se, 49, 11);
    assert(spec_kmul3_acc(y_in, h, x0, x1, x2) == (lo2, mi2, h2a)) by { reveal(spec_kmul3_acc); };
    lemma_stitched_4block_reduce(y_in, h, x0, x1, x2, x3);
    let yf = spec_ghash_step4(y_in, h, x0, x1, x2, x3);
    // [60] vpshufb xmm7, xmm7, xmm12 (0x8a2, 5 B)
    assert(code[0x8a2] == 0xc4u8 && code[0x8a3] == 0xc2u8 && code[0x8a4] == 0x41u8 && code[0x8a5] == 0x00u8 && code[0x8a6] == 0xfcu8);
    lemma_decode_vex3_bin_rr(code, 0x8a2int, se.rip, 0xc2u8, 0x41u8, 0x00u8, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    let sh = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 60) as int], se, 5usize, SimdAluOp::Vpshufb, false, 7u8, 7u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, se, sh, 60);
    let y_be = Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_pad_zero_32(spec_pair_to_xmm(yf.0, yf.1)), spec_pad_zero_32(spec_bswap128_mask()))[i]);
    assert(spec_xmm(sh, 7u8) =~= y_be) by {
        assert(spec_ymm(se, 7u8).subrange(0, 16) =~= spec_pair_to_xmm(yf.0, yf.1));
        assert(spec_ymm(se, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
        lemma_vpshufb_128_low(spec_ymm(se, 7u8), spec_ymm(se, 12u8));
        let raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(se, 7u8), spec_ymm(se, 12u8));
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(y_be));
        lemma_read_write_xmm_same_128(se.ymm, 7u8, y_be);
    };
    lemma_bswap128_pair_read_be(yf.0, yf.1);
    // [61] vmovdqu [r9], xmm7 (0x8a7, 5 B)
    assert(code[0x8a7] == 0xc4u8 && code[0x8a8] == 0xc1u8 && code[0x8a9] == 0x7au8 && code[0x8aa] == 0x7fu8 && code[0x8ab] == 0x39u8);
    lemma_decode_vex3_vmovdqu_base(code, 0x8a7int, sh.rip, true, 0xc1u8, 0x7au8, false, 7u8, REG_R9, 0u8, 0u32);
    let sf = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 61) as int], sh, 5usize, false, REG_R9, 0i64, 7u8, y_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, sh, sf, 61);
    sf
}

/// Complete Verus machine-code functional-equivalence theorem for
/// `uws_aes128_ctr_ghash_stitched_aesni` (`2,371` bytes).
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn theorem_aes128_ctr_ghash_stitched_aesni_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce_ptr: u64,
    h_ptr: u64,
    y_ptr: u64,
    in_ptr: u64,
    out_ptr: u64,
    bulk_len: usize,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= spec_stitched_steps(bulk_len as nat),
        spec_win64_entry(s0, code_base, ret_addr, 264),
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == nonce_ptr,
        spec_reg64(s0, REG_R8) == h_ptr,
        spec_reg64(s0, REG_R9) == y_ptr,
        entry_rsp as nat >= 264,
        entry_rsp as nat + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (entry_rsp - 264) as u64, 328),
        spec_mem_range_writable_ns(s0, (entry_rsp - 264) as u64, 264),
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x28) as u64) == in_ptr,
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x30) as u64) == out_ptr,
        spec_read_u64_mem(s0.mem, (entry_rsp as int + 0x38) as u64) == bulk_len as u64,
        bulk_len <= 0x1000_0000usize,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        h_ptr as nat + 16 <= u64::MAX as nat + 1,
        y_ptr as nat + 16 <= u64::MAX as nat + 1,
        in_ptr as nat + (((bulk_len as nat) / 64) * 64) <= u64::MAX as nat + 1,
        out_ptr as nat + (((bulk_len as nat) / 64) * 64) <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, h_ptr, 16),
        spec_mem_range_readable(s0, y_ptr, 16),
        spec_mem_range_writable_ns(s0, y_ptr, 16),
        spec_mem_range_readable(s0, in_ptr, ((bulk_len as nat) / 64) * 64),
        spec_mem_range_writable_ns(s0, out_ptr, ((bulk_len as nat) / 64) * 64),
        spec_ranges_disjoint(out_ptr, ((bulk_len as nat) / 64) * 64, in_ptr, ((bulk_len as nat) / 64) * 64),
        spec_ranges_disjoint(out_ptr, ((bulk_len as nat) / 64) * 64, y_ptr, 16),
        spec_ranges_disjoint(out_ptr, ((bulk_len as nat) / 64) * 64, rk_ptr, 176),
        spec_ranges_disjoint(out_ptr, ((bulk_len as nat) / 64) * 64, (entry_rsp - 264) as u64, 328),
        spec_ranges_disjoint(y_ptr, 16, (entry_rsp - 264) as u64, 328),
        spec_ranges_disjoint(y_ptr, 16, rk_ptr, 176),
        spec_ranges_disjoint(y_ptr, 16, h_ptr, 16),
        spec_ranges_disjoint(y_ptr, 16, in_ptr, ((bulk_len as nat) / 64) * 64),
        spec_ranges_disjoint((entry_rsp - 264) as u64, 272, rk_ptr, 176),
        spec_ranges_disjoint((entry_rsp - 264) as u64, 272, nonce_ptr, 12),
        spec_ranges_disjoint((entry_rsp - 264) as u64, 272, h_ptr, 16),
        spec_ranges_disjoint((entry_rsp - 264) as u64, 272, in_ptr, ((bulk_len as nat) / 64) * 64),
    ensures
        ({
            let aligned_len = ((bulk_len as nat) / 64) * 64;
            let rk = spec_mem_bytes(s0.mem, rk_ptr, 176);
            let nonce = spec_mem_bytes(s0.mem, nonce_ptr, 12);
            let h_b = spec_mem_bytes(s0.mem, h_ptr, 16);
            let y_b = spec_mem_bytes(s0.mem, y_ptr, 16);
            spec_exec_n(code, code_base, exts, s0, spec_stitched_steps(bulk_len as nat)) == Some(sf)
                && sf.regs.len() == 128 && sf.ymm.len() == 512 && sf.rip == ret_addr
                && spec_perms_eq(s0, sf)
                && win64_callee_saved_gprs_eq(s0, sf)
                && win64_callee_saved_xmm_eq(s0, sf)
                && ymm_upper_zeroed(sf)
                && ymm_volatile_zeroed(sf)
                && spec_mem_zeroed(sf.mem, (entry_rsp - 264) as u64, 80)
                && spec_mem_eq_outside3(s0.mem, sf.mem, out_ptr, aligned_len, y_ptr, 16, (entry_rsp - 264) as u64, 264)
                && (forall|k: nat| k < aligned_len ==>
                    sf.mem[((out_ptr as nat) + k) as u64]
                        == (s0.mem[((in_ptr as nat) + k) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2u32, k as int)))
                && (spec_read_u64_be(spec_mem_bytes(sf.mem, y_ptr, 16), 0),
                    spec_read_u64_be(spec_mem_bytes(sf.mem, y_ptr, 16), 8))
                    == spec_ghash_update_padded(
                        spec_read_u64_be(y_b, 0),
                        spec_read_u64_be(y_b, 8),
                        spec_read_u64_be(h_b, 0),
                        spec_read_u64_be(h_b, 8),
                        spec_mem_bytes(sf.mem, out_ptr, aligned_len),
                    )
        }),
{
    let frame = (entry_rsp - 264) as u64;
    let total_groups: nat = (bulk_len as nat) / 64;
    let aligned_len: nat = total_groups * 64;
    let rk = spec_mem_bytes(s0.mem, rk_ptr, 176);
    let nonce = spec_mem_bytes(s0.mem, nonce_ptr, 12);
    let h_b = spec_mem_bytes(s0.mem, h_ptr, 16);
    let y_b = spec_mem_bytes(s0.mem, y_ptr, 16);
    let pt = spec_mem_bytes(s0.mem, in_ptr, aligned_len);
    let h = spec_be_block_to_pair(h_b);
    let y0 = spec_be_block_to_pair(y_b);
    let s_guard = lemma_stitched_prologue_save_and_guard(code, code_base, exts, s0, entry_rsp, in_ptr, out_ptr, bulk_len);
    lemma_mem_range_readable_subrange(s_guard, frame, 328, frame, 272);
    if total_groups == 0 {
        let sf = lemma_stitched_epilogue(code, code_base, exts, 19, s0, s_guard, entry_rsp, ret_addr);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_guard, sf, 19, 28);
        lemma_mem_eq_outside_mono(s_guard.mem, sf.mem, frame, 80, frame, 264);
        lemma_mem_eq_outside_to3(s0.mem, s_guard.mem, out_ptr, 0, y_ptr, 16, frame, 264);
        lemma_mem_eq_outside_to3(s_guard.mem, sf.mem, out_ptr, 0, y_ptr, 16, frame, 264);
        lemma_mem_eq_outside3_trans(s0.mem, s_guard.mem, sf.mem, out_ptr, 0, y_ptr, 16, frame, 264);
        assert(spec_mem_bytes(sf.mem, y_ptr, 16) =~= y_b);
        assert(spec_ghash_update_padded(y0.1, y0.0, h.1, h.0, spec_mem_bytes(sf.mem, out_ptr, 0)) == (y0.1, y0.0));
        sf
    } else {
        assert(spec_mem_bytes(s_guard.mem, rk_ptr, 176) =~= rk);
        assert(spec_mem_bytes(s_guard.mem, nonce_ptr, 12) =~= nonce);
        assert(spec_mem_bytes(s_guard.mem, h_ptr, 16) =~= h_b);
        assert(spec_mem_bytes(s_guard.mem, y_ptr, 16) =~= y_b);
        assert(spec_mem_bytes(s_guard.mem, in_ptr, aligned_len) =~= pt);
        let s_setup = lemma_stitched_prologue_setup(code, code_base, exts, s_guard, frame, rk_ptr, nonce_ptr, h_ptr, y_ptr, rk, nonce, h, y0);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_guard, s_setup, 19, 113);
        lemma_mem_eq_outside_mono(s_guard.mem, s_setup.mem, (frame as int + 0x40) as u64, 16, frame, 264);
        assert(spec_mem_bytes(s_setup.mem, rk_ptr, 176) =~= rk);
        assert(spec_mem_bytes(s_setup.mem, in_ptr, aligned_len) =~= pt);
        let s_p0 = lemma_stitched_prime_group0(code, code_base, exts, s_setup, frame, rk_ptr, in_ptr, out_ptr, aligned_len, rk, nonce, pt);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_setup, s_p0, 132, 98);
        lemma_mem_bytes_eq_of_outside3(s_setup.mem, s_p0.mem, out_ptr, 64, frame, 64, frame, 0, rk_ptr, 176);
        lemma_mem_bytes_eq_of_outside3(s_setup.mem, s_p0.mem, out_ptr, 64, frame, 64, frame, 0, in_ptr, aligned_len);
        lemma_mem_bytes_eq_of_outside3(s_setup.mem, s_p0.mem, out_ptr, 64, frame, 64, frame, 0, (frame as int + 0x40) as u64, 16);
        let loop_steps = ((total_groups - 1) as nat) * 161 + 2;
        let s_loop = lemma_stitched_loop(code, code_base, exts, 230, s_p0, frame, rk_ptr, in_ptr, out_ptr, total_groups, 1, rk, nonce, pt, h, y0);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_p0, s_loop, 230, loop_steps);
        let ct = spec_stitched_ct(rk, nonce, pt, aligned_len);
        lemma_stitched_ct_len(rk, nonce, pt, aligned_len);
        let (x0, x1, x2, x3) = spec_ct_group_pairs(ct, ((total_groups - 1) * 64) as int);
        let y_pre_last = choose|yp: (u64, u64)|
            spec_xmm(s_loop, 7u8) == spec_pair_to_xmm(yp.0, yp.1)
            && spec_ghash_update_from(y0.1, y0.0, h.1, h.0, ct, 0)
                == spec_ghash_update_from(yp.1, yp.0, h.1, h.0, ct, ((total_groups - 1) * 64) as nat);
        let s_drain = lemma_stitched_drain(code, code_base, exts, 230 + loop_steps, s_loop, frame, y_ptr, h, y_pre_last, x0, x1, x2, x3);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_loop, s_drain, 230 + loop_steps, 62);
        lemma_ghash_update_from_step4(y_pre_last, h, ct, ((total_groups - 1) * 64) as nat);
        let yf = spec_ghash_step4(y_pre_last, h, x0, x1, x2, x3);
        assert(spec_ghash_update_from(yf.1, yf.0, h.1, h.0, ct, aligned_len) == (yf.1, yf.0));
        lemma_mem_bytes_eq_of_outside(s_loop.mem, s_drain.mem, y_ptr, 16, out_ptr, aligned_len);
        lemma_stitched_combine_framing(s0, s_guard, s_setup, s_p0, s_loop, s_drain, frame, entry_rsp, ret_addr, out_ptr, aligned_len, y_ptr);
        let sf = lemma_stitched_epilogue(code, code_base, exts, 230 + loop_steps + 62, s0, s_drain, entry_rsp, ret_addr);
        lemma_exec_seq(code, code_base, exts, 0, s0, s_drain, sf, 230 + loop_steps + 62, 28);
        lemma_mem_eq_outside_mono(s_drain.mem, sf.mem, frame, 80, frame, 264);
        lemma_mem_eq_outside_to3(s_drain.mem, sf.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264);
        lemma_mem_eq_outside3_trans(s0.mem, s_drain.mem, sf.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264);
        lemma_mem_bytes_eq_of_outside(s_drain.mem, sf.mem, frame, 80, out_ptr, aligned_len);
        lemma_mem_bytes_eq_of_outside(s_drain.mem, sf.mem, frame, 80, y_ptr, 16);
        assert forall|k: nat| k < aligned_len implies
            #[trigger] sf.mem[((out_ptr as nat) + k) as u64]
                == (s0.mem[((in_ptr as nat) + k) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2u32, k as int)) by {
            reveal(spec_stitched_ct);
            assert(sf.mem[((out_ptr as nat) + k) as u64] == spec_mem_bytes(sf.mem, out_ptr, aligned_len)[k as int]);
            assert(pt[k as int] == s0.mem[((in_ptr as nat) + k) as u64]);
        };
        sf
    }
}

/// Separate framing proof connecting `s0..s_drain` for `theorem_aes128_ctr_ghash_stitched_aesni_equiv`.
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_combine_framing(
    s0: SpecConcreteState,
    s_guard: SpecConcreteState,
    s_setup: SpecConcreteState,
    s_p0: SpecConcreteState,
    s_loop: SpecConcreteState,
    s_drain: SpecConcreteState,
    frame: u64,
    entry_rsp: u64,
    ret_addr: u64,
    out_ptr: u64,
    aligned_len: nat,
    y_ptr: u64,
)
    requires
        frame == (entry_rsp - 264) as u64,
        entry_rsp as nat >= 264 && entry_rsp as nat + 64 <= u64::MAX as nat + 1,
        aligned_len >= 64,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        spec_read_u64_mem(s0.mem, entry_rsp) == ret_addr,
        spec_read_u64_mem(s_guard.mem, (entry_rsp - 8) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_guard.mem, (entry_rsp - 16) as u64) == spec_reg64(s0, REG_RDI),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s_guard.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
        spec_ranges_disjoint(out_ptr, aligned_len, frame, 328),
        spec_ranges_disjoint(y_ptr, 16, frame, 328),
        spec_mem_eq_outside(s0.mem, s_guard.mem, frame, 264),
        spec_mem_eq_outside(s_guard.mem, s_setup.mem, (frame as int + 0x40) as u64, 16),
        spec_mem_eq_outside3(s_setup.mem, s_p0.mem, out_ptr, 64, frame, 64, frame, 0),
        spec_mem_eq_outside3(s_p0.mem, s_loop.mem, out_ptr, aligned_len, frame, 64, frame, 0),
        spec_mem_eq_outside(s_loop.mem, s_drain.mem, y_ptr, 16),
    ensures
        spec_mem_eq_outside3(s0.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264),
        spec_read_u64_mem(s_drain.mem, entry_rsp) == ret_addr,
        spec_read_u64_mem(s_drain.mem, (entry_rsp - 8) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_drain.mem, (entry_rsp - 16) as u64) == spec_reg64(s0, REG_RDI),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s_drain.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
{
    lemma_mem_eq_outside_mono(s_guard.mem, s_setup.mem, (frame as int + 0x40) as u64, 16, frame, 80);
    lemma_mem_eq_outside_to3(s0.mem, s_guard.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264);
    lemma_mem_eq_outside_to3(s_guard.mem, s_setup.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80);
    assert(spec_mem_eq_outside3(s_setup.mem, s_p0.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80));
    assert(spec_mem_eq_outside3(s_p0.mem, s_loop.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80));
    lemma_mem_eq_outside_to3(s_loop.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80);
    lemma_mem_eq_outside3_trans(s_guard.mem, s_setup.mem, s_p0.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80);
    lemma_mem_eq_outside3_trans(s_guard.mem, s_p0.mem, s_loop.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80);
    lemma_mem_eq_outside3_trans(s_guard.mem, s_loop.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80);
    assert(spec_mem_eq_outside3(s_guard.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264));
    lemma_mem_eq_outside3_trans(s0.mem, s_guard.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 264);
    assert forall|i: int| 0 <= i < 8 implies #[trigger] s_drain.mem[(entry_rsp as int + i) as u64] == s0.mem[(entry_rsp as int + i) as u64] by {};
    assert forall|i: int| 0 <= i < 8 implies #[trigger] s_drain.mem[((entry_rsp - 8) as int + i) as u64] == s_guard.mem[((entry_rsp - 8) as int + i) as u64] by {};
    assert forall|i: int| 0 <= i < 8 implies #[trigger] s_drain.mem[((entry_rsp - 16) as int + i) as u64] == s_guard.mem[((entry_rsp - 16) as int + i) as u64] by {};
    assert forall|r: u8| 6 <= r < 16u8 implies
        spec_mem_bytes(s_drain.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
        let ra = (frame as int + 0x50 + ((r - 6) as int) * 16) as u64;
        lemma_mem_bytes_eq_of_outside3(s_guard.mem, s_drain.mem, out_ptr, aligned_len, y_ptr, 16, frame, 80, ra, 16);
    };
}

} // verus!
