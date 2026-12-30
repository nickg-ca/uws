//! Verus machine-code functional-equivalence proof for `uws_aes128_expand_key_aesni`
//! (`110` instructions, `515` bytes) directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_aead::aes128_expand_key_aesni`:
//! - Requires valid win64 ABI entry (`rcx = key`, `rdx = rk_out`, 16 B readable `key`,
//!   176 B writable non-sink `rk_out`, disjoint from `key` and return-address slot `[rsp, rsp+8)`).
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= 110`).
//! - Proves `spec_mem_bytes(sf.mem, rk_ptr, 176) == spec_aes128_expand_key(spec_mem_bytes(s0.mem, key_ptr, 16))`.
//! - Proves win64 ABI postconditions: `rsp == entry_rsp + 8`, `rip == ret_addr`,
//!   callee-saved GPRs preserved, `XMM6..XMM15[127:0]` preserved,
//!   `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` zeroed (`ymm_volatile_zeroed`),
//!   and memory framing outside `[rk_ptr, rk_ptr + 176)`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::lemma_decode_ret;
use crate::exec_proof::{
    REG_RCX, REG_RDX, REG_RSP, lemma_exec_seq, lemma_exec_snoc,
    lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, lemma_step_ret, spec_exec_n, spec_exec_n_from,
    spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable, spec_mem_range_writable,
    spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64, spec_win64_entry,
    win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq, ymm_upper_zeroed, ymm_volatile_zeroed,
};
use crate::kernel_bytes::UWS_AES128_EXPAND_KEY_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_aes_keygen_step_matches_expand, lemma_decode_vex2_bin_rr, lemma_decode_vex2_shift_imm,
    lemma_decode_vex2_vmovdqu_load_base, lemma_decode_vex2_vmovdqu_store_base,
    lemma_decode_vex2_vpshufd_rr, lemma_decode_vex3_vaeskeygenassist_rr, lemma_decode_vzeroupper,
    lemma_mem_bytes_eq_of_outside, lemma_mem_eq_outside_write_vec, lemma_mem_range_no_sink_subrange,
    lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff,
    lemma_read_write_ymm_same, lemma_step_simd_bin_rr, lemma_step_simd_shift_imm,
    lemma_step_simd_shuffle_imm_rr, lemma_step_vmovdqu_load, lemma_step_vmovdqu_store,
    lemma_step_vzeroupper, lemma_write_ymm_preserves_other_xmm, spec_aes_keygen_step_16,
    spec_mem_range_writable_ns, spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_tls::aead::aes128_gcm::{spec_aes128_expand_from, spec_aes128_expand_key, spec_aes128_expand_step, spec_aes128_rcon};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdShiftImmOp, SimdShuffleImmOp, spec_eval_simd_bin, spec_eval_simd_shift_imm,
    spec_eval_simd_shuffle_imm, spec_read_ymm_concrete, spec_write_ymm_concrete,
    spec_zero_upper_32,
};

pub const AES128_EXPAND_INSTS: usize = 110;

/// Execute one 10-instruction `UWS_AEAD_AES_KEYGEN_STEP(rcon, round * 16)` block.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_keygen_block(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    round: nat,
    rcon: u8,
    use_disp32: bool,
    rk_ptr: u64,
    key_ptr: u64,
    ghost_rk: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_EXPAND_KEY_AESNI_BYTES@,
        code_base as nat + 515 <= u64::MAX as nat + 1,
        1 <= round <= 10,
        rcon == spec_aes128_rcon((round as int) - 1),
        use_disp32 == (round >= 8),
        0 <= off,
        off + (if use_disp32 { 50int } else { 47int }) <= 515,
        exts.len() >= idx + 10,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RCX) == key_ptr,
        spec_reg64(s0, REG_RDX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        key_ptr as nat + 16 <= u64::MAX as nat + 1,
        spec_ranges_disjoint(rk_ptr, 176, key_ptr, 16),
        spec_mem_range_writable_ns(s0, rk_ptr, 176),
        ghost_rk.len() == 176,
        forall|k: int| 0 <= k < (round as int) * 16 ==> s0.mem[(rk_ptr as int + k) as u64] == ghost_rk[k],
        spec_xmm(s0, 0u8) == Seq::new(16, |i: int| ghost_rk[((round - 1) * 16 + i) as int]),
        // Exact opcode bytes of the 10-instruction step at `code[off..]`.
        code[off] == 0xc4u8 && code[off + 1] == 0xe3u8 && code[off + 2] == 0x79u8
            && code[off + 3] == 0xdfu8 && code[off + 4] == 0xc8u8 && code[off + 5] == rcon,
        code[off + 6] == 0xc5u8 && code[off + 7] == 0xf9u8 && code[off + 8] == 0x70u8
            && code[off + 9] == 0xc9u8 && code[off + 10] == 0xffu8,
        code[off + 11] == 0xc5u8 && code[off + 12] == 0xe9u8 && code[off + 13] == 0x73u8
            && code[off + 14] == 0xf8u8 && code[off + 15] == 0x04u8,
        code[off + 16] == 0xc5u8 && code[off + 17] == 0xf9u8 && code[off + 18] == 0xefu8
            && code[off + 19] == 0xc2u8,
        code[off + 20] == 0xc5u8 && code[off + 21] == 0xe9u8 && code[off + 22] == 0x73u8
            && code[off + 23] == 0xfau8 && code[off + 24] == 0x04u8,
        code[off + 25] == 0xc5u8 && code[off + 26] == 0xf9u8 && code[off + 27] == 0xefu8
            && code[off + 28] == 0xc2u8,
        code[off + 29] == 0xc5u8 && code[off + 30] == 0xe9u8 && code[off + 31] == 0x73u8
            && code[off + 32] == 0xfau8 && code[off + 33] == 0x04u8,
        code[off + 34] == 0xc5u8 && code[off + 35] == 0xf9u8 && code[off + 36] == 0xefu8
            && code[off + 37] == 0xc2u8,
        code[off + 38] == 0xc5u8 && code[off + 39] == 0xf9u8 && code[off + 40] == 0xefu8
            && code[off + 41] == 0xc1u8,
        code[off + 42] == 0xc5u8 && code[off + 43] == 0xfau8 && code[off + 44] == 0x7fu8,
        !use_disp32 ==> (code[off + 45] == 0x42u8 && code[off + 46] == (round * 16) as u8),
        use_disp32 ==> (
            code[off + 45] == 0x82u8
            && code[off + 46] == (round * 16) as u8
            && code[off + 47] == 0u8
            && code[off + 48] == 0u8
            && code[off + 49] == 0u8
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + (if use_disp32 { 50int } else { 47int })) as u64),
        spec_perms_eq(s0, s),
        spec_mem_eq_outside(s0.mem, s.mem, rk_ptr, 176),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
        ({
            let w0 = (round * 4) as nat;
            let r1 = spec_aes128_expand_step(ghost_rk, w0);
            let r2 = spec_aes128_expand_step(r1, w0 + 1);
            let r3 = spec_aes128_expand_step(r2, w0 + 2);
            let r4 = spec_aes128_expand_step(r3, w0 + 3);
            r4.len() == 176
                && (forall|k: int| 0 <= k < ((round + 1) as int) * 16 ==> s.mem[(rk_ptr as int + k) as u64] == r4[k])
                && spec_xmm(s, 0u8) == Seq::new(16, |i: int| r4[(round as int) * 16 + i])
                && spec_aes128_expand_from(r4, w0 + 4) == spec_aes128_expand_from(ghost_rk, w0)
        }),
{
    let k0 = spec_xmm(s0, 0u8);
    // [0] vaeskeygenassist xmm1, xmm0, rcon (len 6)
    lemma_decode_vex3_vaeskeygenassist_rr(code, off, s0.rip, 1u8, 0u8, rcon);
    let s1 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[idx as int], s0, 6usize, SimdShuffleImmOp::Vaeskeygenassist, false, 1u8, 0u8, rcon);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    // [1] vpshufd xmm1, xmm1, 0xff (len 5)
    assert((0xf9u8 | 0u8) == 0xf9u8) by (bit_vector);
    lemma_decode_vex2_vpshufd_rr(code, off + 6, s1.rip, false, 1u8, 1u8, 0xffu8);
    let s2 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShuffleImmOp::Vpshufd, false, 1u8, 1u8, 0xffu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    // [2] vpslldq xmm2, xmm0, 4 (len 5)
    assert((0x81u8 | ((2u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xe9u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, off + 11, s2.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 2u8, 0u8, 4u8);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdShiftImmOp::Vpslldq, false, 2u8, 0u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    // [3] vpxor xmm0, xmm0, xmm2 (len 4)
    assert((0x81u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xf9u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, off + 16, s3.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    // [4] vpslldq xmm2, xmm2, 4 (len 5)
    lemma_decode_vex2_shift_imm(code, off + 20, s4.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 2u8, 2u8, 4u8);
    let s5 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdShiftImmOp::Vpslldq, false, 2u8, 2u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    // [5] vpxor xmm0, xmm0, xmm2 (len 4)
    lemma_decode_vex2_bin_rr(code, off + 25, s5.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    // [6] vpslldq xmm2, xmm2, 4 (len 5)
    lemma_decode_vex2_shift_imm(code, off + 29, s6.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 2u8, 2u8, 4u8);
    let s7 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdShiftImmOp::Vpslldq, false, 2u8, 2u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    // [7] vpxor xmm0, xmm0, xmm2 (len 4)
    lemma_decode_vex2_bin_rr(code, off + 34, s7.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    // [8] vpxor xmm0, xmm0, xmm1 (len 4)
    lemma_decode_vex2_bin_rr(code, off + 38, s8.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 1u8);
    let s9 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 8) as int], s8, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    // Track XMM values through the 9 register ops.
    let v_k0_pad = spec_pad_zero_32(k0);
    let v_k1 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vaeskeygenassist, spec_read_ymm_concrete(s0.ymm, 0u8), rcon), false);
    assert(v_k1 =~= spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vaeskeygenassist, v_k0_pad, rcon));
    let v_k1s = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, v_k1, 0xffu8), false);
    assert(v_k1s =~= spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, v_k1, 0xffu8)) by {
        assert forall|i: int| 16 <= i < 32 implies
            spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, v_k1, 0xffu8)[i] == 0u8
        by {
            let lane = (i / 16) * 16;
            let lo = i % 16;
            let d_idx = lo / 4;
            let sel = ((0xffu8 >> ((d_idx * 2) as u8)) & 3u8) as int;
            assert(lane == 16 && sel == 3 && 16 <= lane + sel * 4 + (lo % 4) < 32) by {
                assert(((0xffu8 >> 0u8) & 3u8) == 3u8
                    && ((0xffu8 >> 2u8) & 3u8) == 3u8
                    && ((0xffu8 >> 4u8) & 3u8) == 3u8
                    && ((0xffu8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
            };
            assert(v_k1[lane + sel * 4 + (lo % 4)] == 0u8);
        };
    };
    let v_t1 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_read_ymm_concrete(s0.ymm, 0u8), 4u8), false);
    assert(v_t1 =~= spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, v_k0_pad, 4u8));
    let v_x1 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(s0.ymm, 0u8), v_t1), false);
    assert(v_x1 =~= spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, v_k0_pad, v_t1), false));
    let v_t2 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, v_t1, 4u8), false);
    assert(v_t2 =~= spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, v_t1, 4u8));
    let v_x2 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, v_x1, v_t2), false);
    let v_t3 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, v_t2, 4u8), false);
    assert(v_t3 =~= spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, v_t2, 4u8));
    let v_x3 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, v_x2, v_t3), false);
    let v_x4 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, v_x3, v_k1s), false);
    lemma_read_write_ymm_same(s0.ymm, 1u8, v_k1);
    lemma_read_write_ymm_same(s1.ymm, 1u8, v_k1s);
    lemma_read_write_ymm_diff(s1.ymm, 1u8, 0u8, v_k1s);
    lemma_read_write_ymm_diff(s0.ymm, 1u8, 0u8, v_k1);
    lemma_read_write_ymm_same(s2.ymm, 2u8, v_t1);
    lemma_read_write_ymm_diff(s2.ymm, 2u8, 0u8, v_t1);
    lemma_read_write_ymm_diff(s2.ymm, 2u8, 1u8, v_t1);
    lemma_read_write_ymm_same(s3.ymm, 0u8, v_x1);
    lemma_read_write_ymm_diff(s3.ymm, 0u8, 1u8, v_x1);
    lemma_read_write_ymm_diff(s3.ymm, 0u8, 2u8, v_x1);
    lemma_read_write_ymm_same(s4.ymm, 2u8, v_t2);
    lemma_read_write_ymm_diff(s4.ymm, 2u8, 0u8, v_t2);
    lemma_read_write_ymm_diff(s4.ymm, 2u8, 1u8, v_t2);
    lemma_read_write_ymm_same(s5.ymm, 0u8, v_x2);
    lemma_read_write_ymm_diff(s5.ymm, 0u8, 1u8, v_x2);
    lemma_read_write_ymm_diff(s5.ymm, 0u8, 2u8, v_x2);
    lemma_read_write_ymm_same(s6.ymm, 2u8, v_t3);
    lemma_read_write_ymm_diff(s6.ymm, 2u8, 0u8, v_t3);
    lemma_read_write_ymm_diff(s6.ymm, 2u8, 1u8, v_t3);
    lemma_read_write_ymm_same(s7.ymm, 0u8, v_x3);
    lemma_read_write_ymm_diff(s7.ymm, 0u8, 1u8, v_x3);
    lemma_read_write_ymm_same(s8.ymm, 0u8, v_x4);
    assert(spec_xmm(s9, 0u8) =~= spec_aes_keygen_step_16(k0, rcon));
    // [9] vmovdqu [rdx + round*16], xmm0 (len 5 or 8)
    let disp_i64 = (round * 16) as i64;
    let ea = (rk_ptr as int + (round * 16) as int) as u64;
    assert(rk_ptr.wrapping_add(disp_i64 as u64) == ea);
    lemma_mem_range_writable_subrange(s9, rk_ptr, 176, ea, 16);
    lemma_mem_range_no_sink_subrange(s9, rk_ptr, 176, ea, 16);
    assert((0xfau8 | 0u8) == 0xfau8) by (bit_vector);
    let s10 = if !use_disp32 {
        lemma_decode_vex2_vmovdqu_store_base(code, off + 42, s9.rip, false, REG_RDX, 0u8, 1u8, (round * 16) as u32);
        let d8: u8 = (round * 16) as u8;
        assert(d8 <= 112u8);
        assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(d8) == disp_i64) by {
            let b64 = d8 as u64;
            assert(((if ((b64 & 0xffu64) & 0x80u64) != 0u64 { (b64 & 0xffu64) | (!0xffu64) } else { b64 & 0xffu64 }) & 0xffff_ffff_ffff_ffffu64) as i64
                == b64 as i64) by (bit_vector)
                requires d8 <= 112u8, b64 == d8 as u64;
        };
        lemma_step_vmovdqu_store(code, code_base, exts[(idx + 9) as int], s9, 5usize, false, REG_RDX, disp_i64, 0u8, ea)
    } else {
        let d32: u32 = (round * 16) as u32;
        assert(d32 <= 160u32);
        assert((d32 & 0xffu32) as u8 == d32 as u8
            && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
            && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8
            && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
            requires d32 <= 160u32;
        lemma_decode_vex2_vmovdqu_store_base(code, off + 42, s9.rip, false, REG_RDX, 0u8, 2u8, d32);
        assert(uws_x86_ct::isa::decoder::spec_sext_u32_to_i64(d32) == disp_i64) by {
            let b64 = d32 as u64;
            assert(((if ((b64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64 { (b64 & 0xffff_ffffu64) | (!0xffff_ffffu64) } else { b64 & 0xffff_ffffu64 }) & 0xffff_ffff_ffff_ffffu64) as i64
                == b64 as i64) by (bit_vector)
                requires d32 <= 160u32, b64 == d32 as u64;
        };
        lemma_step_vmovdqu_store(code, code_base, exts[(idx + 9) as int], s9, 8usize, false, REG_RDX, disp_i64, 0u8, ea)
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_mem_eq_outside_mono(s9.mem, s10.mem, ea, 16, rk_ptr, 176);
    // Preserve XMM6..XMM15.
    assert forall|r: u8| 6 <= r < 16u8 implies spec_xmm(s10, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 1u8, v_k1, r);
        lemma_write_ymm_preserves_other_xmm(s1, s2, 1u8, v_k1s, r);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 2u8, v_t1, r);
        lemma_write_ymm_preserves_other_xmm(s3, s4, 0u8, v_x1, r);
        lemma_write_ymm_preserves_other_xmm(s4, s5, 2u8, v_t2, r);
        lemma_write_ymm_preserves_other_xmm(s5, s6, 0u8, v_x2, r);
        lemma_write_ymm_preserves_other_xmm(s6, s7, 2u8, v_t3, r);
        lemma_write_ymm_preserves_other_xmm(s7, s8, 0u8, v_x3, r);
        lemma_write_ymm_preserves_other_xmm(s8, s9, 0u8, v_x4, r);
    };
    // Bridge to `spec_aes128_expand_step`.
    lemma_aes_keygen_step_matches_expand(ghost_rk, round, rcon);
    let w0 = (round * 4) as nat;
    let r1 = spec_aes128_expand_step(ghost_rk, w0);
    let r2 = spec_aes128_expand_step(r1, w0 + 1);
    let r3 = spec_aes128_expand_step(r2, w0 + 2);
    let r4 = spec_aes128_expand_step(r3, w0 + 3);
    let next16 = spec_aes_keygen_step_16(k0, rcon);
    assert(forall|k: int| 0 <= k < ((round + 1) as int) * 16 ==> s10.mem[(rk_ptr as int + k) as u64] == r4[k]) by {
        assert forall|k: int| 0 <= k < ((round + 1) as int) * 16 implies s10.mem[(rk_ptr as int + k) as u64] == r4[k] by {
            if k < (round as int) * 16 {
                assert(s10.mem[(rk_ptr as int + k) as u64] == s9.mem[(rk_ptr as int + k) as u64]);
            } else {
                let j = k - (round as int) * 16;
                assert(spec_mem_bytes(s10.mem, ea, 16)[j] == next16[j]);
            }
        };
    };
    assert(spec_xmm(s10, 0u8) =~= Seq::new(16, |i: int| r4[(round as int) * 16 + i]));
    assert(spec_aes128_expand_from(ghost_rk, w0) == spec_aes128_expand_from(r1, w0 + 1));
    assert(spec_aes128_expand_from(r1, w0 + 1) == spec_aes128_expand_from(r2, w0 + 2));
    assert(spec_aes128_expand_from(r2, w0 + 2) == spec_aes128_expand_from(r3, w0 + 3));
    assert(spec_aes128_expand_from(r3, w0 + 3) == spec_aes128_expand_from(r4, w0 + 4));
    s10
}

/// Complete Verus machine-code functional-equivalence theorem for `uws_aes128_expand_key_aesni`.
pub proof fn theorem_uws_aes128_expand_key_aesni_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    key_ptr: u64,
    rk_ptr: u64,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_EXPAND_KEY_AESNI_BYTES@,
        code_base as nat + 515 <= u64::MAX as nat + 1,
        exts.len() >= AES128_EXPAND_INSTS,
        spec_win64_entry(s0, code_base, ret_addr, 0),
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == key_ptr,
        spec_reg64(s0, REG_RDX) == rk_ptr,
        spec_mem_range_readable(s0, key_ptr, 16),
        spec_mem_range_writable_ns(s0, rk_ptr, 176),
        spec_ranges_disjoint(rk_ptr, 176, key_ptr, 16),
        spec_ranges_disjoint(rk_ptr, 176, entry_rsp, 8),
    ensures
        spec_exec_n(code, code_base, exts, s0, AES128_EXPAND_INSTS as nat) == Some(sf),
        spec_mem_bytes(sf.mem, rk_ptr, 176)
            == spec_aes128_expand_key(spec_mem_bytes(s0.mem, key_ptr, 16)),
        spec_mem_eq_outside(s0.mem, sf.mem, rk_ptr, 176),
        win64_callee_saved_gprs_eq(s0, sf),
        win64_callee_saved_xmm_eq(s0, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
        sf.rip == ret_addr,
        spec_perms_eq(s0, sf),
{
    let key16 = spec_mem_bytes(s0.mem, key_ptr, 16);
    let rk0 = Seq::new(176, |i: int| if i < 16 { key16[i] } else { 0u8 });
    // [0] off=0 len=4: vmovdqu xmm0, [rcx]
    assert((0xfau8 | 0u8) == 0xfau8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_load_base(code, 0, s0.rip, false, 0u8, REG_RCX, 0u8, 0u32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[0], s0, 4usize, false, 0u8, REG_RCX, 0i64, key_ptr);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s0, s1, 0);
    lemma_read_write_xmm_same_128(s0.ymm, 0u8, key16);
    assert(spec_xmm(s1, 0u8) =~= Seq::new(16, |i: int| rk0[i])) by {
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s1, 0u8)[i] == rk0[i] by {
            assert(s1.ymm[i] == key16[i]);
        };
    };
    // [1] off=4 len=4: vmovdqu [rdx], xmm0
    lemma_mem_range_writable_subrange(s1, rk_ptr, 176, rk_ptr, 16);
    lemma_mem_range_no_sink_subrange(s1, rk_ptr, 176, rk_ptr, 16);
    lemma_decode_vex2_vmovdqu_store_base(code, 4, s1.rip, false, REG_RDX, 0u8, 0u8, 0u32);
    let s2 = lemma_step_vmovdqu_store(code, code_base, exts[1], s1, 4usize, false, REG_RDX, 0i64, 0u8, rk_ptr);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);
    lemma_mem_eq_outside_mono(s1.mem, s2.mem, rk_ptr, 16, rk_ptr, 176);
    assert(forall|k: int| 0 <= k < 16 ==> s2.mem[(rk_ptr as int + k) as u64] == rk0[k]) by {
        assert forall|k: int| 0 <= k < 16 implies s2.mem[(rk_ptr as int + k) as u64] == rk0[k] by {
            assert(spec_mem_bytes(s2.mem, rk_ptr, 16)[k] == spec_xmm(s1, 0u8)[k]);
        };
    };
    let v_load = Seq::new(32, |i: int| if i < 16 { s0.mem[(key_ptr as int + i) as u64] } else { 0u8 });
    assert(v_load =~= spec_pad_zero_32(key16));
    assert(spec_xmm(s2, 0u8) =~= spec_xmm(s1, 0u8));
    assert forall|r: u8| 6 <= r < 16u8 implies spec_xmm(s2, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v_load, r);
    };
    // 10 AES-128 keygen rounds
    assert(spec_xmm(s2, 0u8) =~= Seq::new(16, |i: int| rk0[((1nat - 1nat) * 16nat + i) as int]));
    let s_r1 = lemma_aes_keygen_block(code, code_base, exts, 2, s2, 0x008, 1, 0x01u8, false, rk_ptr, key_ptr, rk0);
    let rk1 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk0, 4), 5), 6), 7);
    let s_r2 = lemma_aes_keygen_block(code, code_base, exts, 12, s_r1, 0x037, 2, 0x02u8, false, rk_ptr, key_ptr, rk1);
    let rk2 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk1, 8), 9), 10), 11);
    let s_r3 = lemma_aes_keygen_block(code, code_base, exts, 22, s_r2, 0x066, 3, 0x04u8, false, rk_ptr, key_ptr, rk2);
    let rk3 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk2, 12), 13), 14), 15);
    let s_r4 = lemma_aes_keygen_block(code, code_base, exts, 32, s_r3, 0x095, 4, 0x08u8, false, rk_ptr, key_ptr, rk3);
    let rk4 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk3, 16), 17), 18), 19);
    let s_r5 = lemma_aes_keygen_block(code, code_base, exts, 42, s_r4, 0x0c4, 5, 0x10u8, false, rk_ptr, key_ptr, rk4);
    let rk5 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk4, 20), 21), 22), 23);
    let s_r6 = lemma_aes_keygen_block(code, code_base, exts, 52, s_r5, 0x0f3, 6, 0x20u8, false, rk_ptr, key_ptr, rk5);
    let rk6 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk5, 24), 25), 26), 27);
    let s_r7 = lemma_aes_keygen_block(code, code_base, exts, 62, s_r6, 0x122, 7, 0x40u8, false, rk_ptr, key_ptr, rk6);
    let rk7 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk6, 28), 29), 30), 31);
    let s_r8 = lemma_aes_keygen_block(code, code_base, exts, 72, s_r7, 0x151, 8, 0x80u8, true, rk_ptr, key_ptr, rk7);
    let rk8 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk7, 32), 33), 34), 35);
    let s_r9 = lemma_aes_keygen_block(code, code_base, exts, 82, s_r8, 0x183, 9, 0x1bu8, true, rk_ptr, key_ptr, rk8);
    let rk9 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk8, 36), 37), 38), 39);
    let s_r10 = lemma_aes_keygen_block(code, code_base, exts, 92, s_r9, 0x1b5, 10, 0x36u8, true, rk_ptr, key_ptr, rk9);
    let rk10 = spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(spec_aes128_expand_step(rk9, 40), 41), 42), 43);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s_r1, 2, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r1, s_r2, 12, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r2, s_r3, 22, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r3, s_r4, 32, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r4, s_r5, 42, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r5, s_r6, 52, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r6, s_r7, 62, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r7, s_r8, 72, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r8, s_r9, 82, 10);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_r9, s_r10, 92, 10);
    // Epilogue: vpxor xmm0..xmm5 (zero), vzeroupper, ret
    let z32 = Seq::new(32, |_i: int| 0u8);
    assert((0x81u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xf9u8
        && (0x81u8 | ((1u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xf1u8
        && (0x81u8 | ((2u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xe9u8
        && (0x81u8 | ((3u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xe1u8
        && (0x81u8 | ((4u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xd9u8
        && (0x81u8 | ((5u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xd1u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x1e7, s_r10.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    let sz0 = lemma_step_simd_bin_rr(code, code_base, exts[102], s_r10, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_r10, sz0, 102);
    lemma_decode_vex2_bin_rr(code, 0x1eb, sz0.rip, 0xefu8, SimdAluOp::Vpxor, false, 1u8, 1u8, 1u8);
    let sz1 = lemma_step_simd_bin_rr(code, code_base, exts[103], sz0, 4usize, SimdAluOp::Vpxor, false, 1u8, 1u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz0, sz1, 103);
    lemma_decode_vex2_bin_rr(code, 0x1ef, sz1.rip, 0xefu8, SimdAluOp::Vpxor, false, 2u8, 2u8, 2u8);
    let sz2 = lemma_step_simd_bin_rr(code, code_base, exts[104], sz1, 4usize, SimdAluOp::Vpxor, false, 2u8, 2u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz1, sz2, 104);
    lemma_decode_vex2_bin_rr(code, 0x1f3, sz2.rip, 0xefu8, SimdAluOp::Vpxor, false, 3u8, 3u8, 3u8);
    let sz3 = lemma_step_simd_bin_rr(code, code_base, exts[105], sz2, 4usize, SimdAluOp::Vpxor, false, 3u8, 3u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz2, sz3, 105);
    lemma_decode_vex2_bin_rr(code, 0x1f7, sz3.rip, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 4u8, 4u8);
    let sz4 = lemma_step_simd_bin_rr(code, code_base, exts[106], sz3, 4usize, SimdAluOp::Vpxor, false, 4u8, 4u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz3, sz4, 106);
    lemma_decode_vex2_bin_rr(code, 0x1fb, sz4.rip, 0xefu8, SimdAluOp::Vpxor, false, 5u8, 5u8, 5u8);
    let sz5 = lemma_step_simd_bin_rr(code, code_base, exts[107], sz4, 4usize, SimdAluOp::Vpxor, false, 5u8, 5u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz4, sz5, 107);
    lemma_decode_vzeroupper(code, 0x1ff, sz5.rip);
    let svz = lemma_step_vzeroupper(code, code_base, exts[108], sz5);
    lemma_exec_snoc(code, code_base, exts, 0, s0, sz5, svz, 108);
    // Memory framing across all 10 rounds + initial store.
    lemma_mem_eq_outside_trans(s0.mem, s2.mem, s_r1.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r1.mem, s_r2.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r2.mem, s_r3.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r3.mem, s_r4.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r4.mem, s_r5.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r5.mem, s_r6.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r6.mem, s_r7.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r7.mem, s_r8.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r8.mem, s_r9.mem, rk_ptr, 176);
    lemma_mem_eq_outside_trans(s0.mem, s_r9.mem, s_r10.mem, rk_ptr, 176);
    assert(spec_read_u64_mem(svz.mem, entry_rsp) == ret_addr) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, svz.mem, rk_ptr, 176, entry_rsp, 8);
    };
    // [109] off=0x202 len=1: ret
    lemma_decode_ret(code, 0x202, svz.rip);
    let sf = lemma_step_ret(code, code_base, exts[109], svz, 1usize);
    lemma_exec_snoc(code, code_base, exts, 0, s0, svz, sf, 109);
    // Final functional equality
    assert(spec_mem_bytes(sf.mem, rk_ptr, 176) =~= spec_aes128_expand_key(key16));
    // Prove volatile zeroing of YMM0..YMM5[255:0] and YMM6..YMM15[255:128].
    assert forall|a: u8| 0 <= a < 256 implies (a ^ a) == 0u8 by {
        assert((a ^ a) == 0u8) by (bit_vector);
    };
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(s_r10.ymm, 0u8), spec_read_ymm_concrete(s_r10.ymm, 0u8)), false) =~= z32);
    assert(sz0.ymm == spec_write_ymm_concrete(s_r10.ymm, 0u8, z32));
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(sz0.ymm, 1u8), spec_read_ymm_concrete(sz0.ymm, 1u8)), false) =~= z32);
    assert(sz1.ymm == spec_write_ymm_concrete(sz0.ymm, 1u8, z32));
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(sz1.ymm, 2u8), spec_read_ymm_concrete(sz1.ymm, 2u8)), false) =~= z32);
    assert(sz2.ymm == spec_write_ymm_concrete(sz1.ymm, 2u8, z32));
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(sz2.ymm, 3u8), spec_read_ymm_concrete(sz2.ymm, 3u8)), false) =~= z32);
    assert(sz3.ymm == spec_write_ymm_concrete(sz2.ymm, 3u8, z32));
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(sz3.ymm, 4u8), spec_read_ymm_concrete(sz3.ymm, 4u8)), false) =~= z32);
    assert(sz4.ymm == spec_write_ymm_concrete(sz3.ymm, 4u8, z32));
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(sz4.ymm, 5u8), spec_read_ymm_concrete(sz4.ymm, 5u8)), false) =~= z32);
    assert(sz5.ymm == spec_write_ymm_concrete(sz4.ymm, 5u8, z32));
    assert(ymm_volatile_zeroed(sf));
    // Callee-saved XMM6..XMM15[127:0] preserved.
    assert(win64_callee_saved_xmm_eq(s0, sf)) by {
        assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16
            implies #[trigger] sf.ymm[r * 32 + k] == s0.ymm[r * 32 + k]
        by {
            let ru = r as u8;
            lemma_write_ymm_preserves_other_xmm(s_r10, sz0, 0u8, z32, ru);
            lemma_write_ymm_preserves_other_xmm(sz0, sz1, 1u8, z32, ru);
            lemma_write_ymm_preserves_other_xmm(sz1, sz2, 2u8, z32, ru);
            lemma_write_ymm_preserves_other_xmm(sz2, sz3, 3u8, z32, ru);
            lemma_write_ymm_preserves_other_xmm(sz3, sz4, 4u8, z32, ru);
            lemma_write_ymm_preserves_other_xmm(sz4, sz5, 5u8, z32, ru);
            assert(spec_xmm(sf, ru)[k] == spec_xmm(s0, ru)[k]);
        };
    };
    sf
}

} // verus!
