//! Reusable AES-CTR 4-lane, GHASH Step A–D, and XMM save/restore/zeroize
//! step lemmas for `uws_aes128_ctr_ghash_stitched_aesni` (`2,371` bytes).

use vstd::prelude::*;

verus! {

use crate::aes_ctr::lemma_aes_round_post;
use crate::aes_gcm_stitched_isa::{
    AES_GCM_STITCHED_LEN, lemma_decode_step_bswap_eax, lemma_decode_step_mov_eax_edx,
    lemma_mem_eq_outside3_trans, lemma_mem_eq_outside_to3, lemma_stitched_ghash_kmul_acc,
    lemma_stitched_ghash_kmul_set, lemma_vmovdqu_load128_xmm, spec_mem_eq_outside3,
};
use crate::decode_lemmas::spec_modrm_byte;
use crate::exec_proof::{
    REG_RAX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, lemma_exec_seq, lemma_exec_snoc,
    lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, spec_exec_n_from, spec_mem_bytes, spec_mem_eq_outside,
    spec_mem_range_readable, spec_mem_zeroed, spec_perms_eq, spec_ranges_disjoint, spec_reg64,
};
use crate::ghash::{
    lemma_bswap128_eq_be_pair, lemma_ghash_sext_u8_small_eq, lemma_ghash_vex_bits,
    lemma_vpshufb_128_low, lemma_vpxor_128_low, lemma_vpxor_pair, spec_bswap128_mask,
    spec_kmul_parts, spec_pair_to_xmm,
};
use crate::kernel_bytes::UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_step_incdec_r32, lemma_decode_vex2_bin_rm_rsp, lemma_decode_vex2_bin_rr,
    lemma_decode_vex2_shift_imm, lemma_decode_vex2_vmovdqu_load_base,
    lemma_decode_vex2_vmovdqu_load_rsp, lemma_decode_vex2_vmovdqu_store_base,
    lemma_decode_vex2_vmovdqu_store_rsp, lemma_decode_vex3_bin_rr,
    lemma_decode_vex_mov_gpr_to_xmm, lemma_mem_bytes_eq_of_outside,
    lemma_mem_range_no_sink_subrange, lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff,
    lemma_read_write_ymm_same, lemma_sext_u32_small_eq, lemma_step_simd_bin_rm,
    lemma_step_simd_bin_rr, lemma_step_simd_shift_imm, lemma_step_vmovd_to_xmm_reg,
    lemma_step_vmovdqu_load, lemma_step_vmovdqu_store, lemma_write_ymm_preserves_other_xmm,
    spec_mem_range_writable_ns, spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_tls::aead::aes128_gcm::{spec_aes128_ctr_block, spec_aes128_round};
use uws_tls::aead::spec_read_u64_be;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::semantics::spec_bswap_concrete;
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdShiftImmOp, spec_eval_simd_bin, spec_eval_simd_shift_imm,
    spec_write_ymm_concrete, spec_zero_upper_32,
};

pub open spec fn spec_xor16(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| a[i] ^ b[i])
}

pub open spec fn spec_nonce_rk0(nonce: Seq<u8>, rk: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| (if i < 12 { nonce[i] } else { 0u8 }) ^ rk[i])
}

pub open spec fn spec_be_block_to_pair(b: Seq<u8>) -> (u64, u64) {
    (spec_read_u64_be(b, 8), spec_read_u64_be(b, 0))
}

/// One lane of `UWS_AEAD_AES_INIT4` (6 insts, 19 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_aes_init4_lane(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    lane: u8,
    ctr: u32,
    nonce: Seq<u8>,
    rk: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        lane < 4u8,
        off == 0x2c7int + (lane as int) * 19 || off == 0x493int + (lane as int) * 19,
        exts.len() >= idx + 6,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RDX) == ctr as u64,
        nonce.len() == 12 && rk.len() == 176,
        spec_xmm(s0, 15u8) == spec_nonce_rk0(nonce, rk),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 6) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.mem == s0.mem,
        s.rip == code_base.wrapping_add((off + 19) as u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RDX) == ctr.wrapping_add(1u32) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, lane) == spec_xor16(spec_aes128_ctr_block(nonce, ctr), rk.subrange(0, 16)),
        forall|r: u8| 0 <= r < 16u8 && r != lane ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let v_ctr: u64 = ctr as u64;
    let swapped = spec_bswap_concrete(Width::W32, v_ctr);
    assert((v_ctr & 0xffff_ffffu64) == v_ctr) by (bit_vector) requires v_ctr == ctr as u64;
    // [0] mov eax, edx (2 B)
    assert(code[off] == 0x89u8 && code[off + 1] == 0xd0u8) by {
        if off == 0x2c7int { assert(code[0x2c7] == 0x89u8 && code[0x2c8] == 0xd0u8); }
        else if off == 0x2daint { assert(code[0x2da] == 0x89u8 && code[0x2db] == 0xd0u8); }
        else if off == 0x2edint { assert(code[0x2ed] == 0x89u8 && code[0x2ee] == 0xd0u8); }
        else if off == 0x300int { assert(code[0x300] == 0x89u8 && code[0x301] == 0xd0u8); }
        else if off == 0x493int { assert(code[0x493] == 0x89u8 && code[0x494] == 0xd0u8); }
        else if off == 0x4a6int { assert(code[0x4a6] == 0x89u8 && code[0x4a7] == 0xd0u8); }
        else if off == 0x4b9int { assert(code[0x4b9] == 0x89u8 && code[0x4ba] == 0xd0u8); }
        else { assert(code[0x4cc] == 0x89u8 && code[0x4cd] == 0xd0u8); }
    };
    let s1 = lemma_decode_step_mov_eax_edx(code, code_base, off, exts[idx as int], s0);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    // [1] bswap eax (2 B)
    assert(code[off + 2] == 0x0fu8 && code[off + 3] == 0xc8u8) by {
        if off == 0x2c7int { assert(code[0x2c9] == 0x0fu8 && code[0x2ca] == 0xc8u8); }
        else if off == 0x2daint { assert(code[0x2dc] == 0x0fu8 && code[0x2dd] == 0xc8u8); }
        else if off == 0x2edint { assert(code[0x2ef] == 0x0fu8 && code[0x2f0] == 0xc8u8); }
        else if off == 0x300int { assert(code[0x302] == 0x0fu8 && code[0x303] == 0xc8u8); }
        else if off == 0x493int { assert(code[0x495] == 0x0fu8 && code[0x496] == 0xc8u8); }
        else if off == 0x4a6int { assert(code[0x4a8] == 0x0fu8 && code[0x4a9] == 0xc8u8); }
        else if off == 0x4b9int { assert(code[0x4bb] == 0x0fu8 && code[0x4bc] == 0xc8u8); }
        else { assert(code[0x4ce] == 0x0fu8 && code[0x4cf] == 0xc8u8); }
    };
    let s2 = lemma_decode_step_bswap_eax(code, code_base, off + 2, exts[(idx + 1) as int], s1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    // [2] vmovd xmm(lane), eax (4 B)
    assert(code[off + 4] == 0xc5u8 && code[off + 5] == 0xf9u8 && code[off + 6] == 0x6eu8
        && code[off + 7] == spec_modrm_byte(3u8, lane, 0u8)) by {
        if off == 0x2c7int { assert(code[0x2cb] == 0xc5u8 && code[0x2cc] == 0xf9u8 && code[0x2cd] == 0x6eu8 && code[0x2ce] == 0xc0u8); }
        else if off == 0x2daint { assert(code[0x2de] == 0xc5u8 && code[0x2df] == 0xf9u8 && code[0x2e0] == 0x6eu8 && code[0x2e1] == 0xc8u8); }
        else if off == 0x2edint { assert(code[0x2f1] == 0xc5u8 && code[0x2f2] == 0xf9u8 && code[0x2f3] == 0x6eu8 && code[0x2f4] == 0xd0u8); }
        else if off == 0x300int { assert(code[0x304] == 0xc5u8 && code[0x305] == 0xf9u8 && code[0x306] == 0x6eu8 && code[0x307] == 0xd8u8); }
        else if off == 0x493int { assert(code[0x497] == 0xc5u8 && code[0x498] == 0xf9u8 && code[0x499] == 0x6eu8 && code[0x49a] == 0xc0u8); }
        else if off == 0x4a6int { assert(code[0x4aa] == 0xc5u8 && code[0x4ab] == 0xf9u8 && code[0x4ac] == 0x6eu8 && code[0x4ad] == 0xc8u8); }
        else if off == 0x4b9int { assert(code[0x4bd] == 0xc5u8 && code[0x4be] == 0xf9u8 && code[0x4bf] == 0x6eu8 && code[0x4c0] == 0xd0u8); }
        else { assert(code[0x4d0] == 0xc5u8 && code[0x4d1] == 0xf9u8 && code[0x4d2] == 0x6eu8 && code[0x4d3] == 0xd8u8); }
    };
    lemma_decode_vex_mov_gpr_to_xmm(code, off + 4, s2.rip, false, lane, REG_RAX);
    let s3 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 2) as int], s2, 4usize, lane, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    // [3] vpslldq xmm(lane), xmm(lane), 12 (5 B)
    let b1_sh = (0x81u8 | ((lane ^ 0x0fu8) << 3u8)) as u8;
    assert(code[off + 8] == 0xc5u8 && code[off + 9] == b1_sh && code[off + 10] == 0x73u8
        && code[off + 11] == spec_modrm_byte(3u8, 7u8, lane) && code[off + 12] == 0x0cu8) by {
        if off == 0x2c7int { assert(code[0x2cf] == 0xc5u8 && code[0x2d0] == 0xf9u8 && code[0x2d1] == 0x73u8 && code[0x2d2] == 0xf8u8 && code[0x2d3] == 0x0cu8); }
        else if off == 0x2daint { assert(code[0x2e2] == 0xc5u8 && code[0x2e3] == 0xf1u8 && code[0x2e4] == 0x73u8 && code[0x2e5] == 0xf9u8 && code[0x2e6] == 0x0cu8); }
        else if off == 0x2edint { assert(code[0x2f5] == 0xc5u8 && code[0x2f6] == 0xe9u8 && code[0x2f7] == 0x73u8 && code[0x2f8] == 0xfau8 && code[0x2f9] == 0x0cu8); }
        else if off == 0x300int { assert(code[0x308] == 0xc5u8 && code[0x309] == 0xe1u8 && code[0x30a] == 0x73u8 && code[0x30b] == 0xfbu8 && code[0x30c] == 0x0cu8); }
        else if off == 0x493int { assert(code[0x49b] == 0xc5u8 && code[0x49c] == 0xf9u8 && code[0x49d] == 0x73u8 && code[0x49e] == 0xf8u8 && code[0x49f] == 0x0cu8); }
        else if off == 0x4a6int { assert(code[0x4ae] == 0xc5u8 && code[0x4af] == 0xf1u8 && code[0x4b0] == 0x73u8 && code[0x4b1] == 0xf9u8 && code[0x4b2] == 0x0cu8); }
        else if off == 0x4b9int { assert(code[0x4c1] == 0xc5u8 && code[0x4c2] == 0xe9u8 && code[0x4c3] == 0x73u8 && code[0x4c4] == 0xfau8 && code[0x4c5] == 0x0cu8); }
        else { assert(code[0x4d4] == 0xc5u8 && code[0x4d5] == 0xe1u8 && code[0x4d6] == 0x73u8 && code[0x4d7] == 0xfbu8 && code[0x4d8] == 0x0cu8); }
    };
    lemma_decode_vex2_shift_imm(code, off + 8, s3.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, lane, lane, 12u8);
    let s4 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdShiftImmOp::Vpslldq, false, lane, lane, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    // [4] vpxor xmm(lane), xmm15, xmm(lane) (4 B)
    assert(code[off + 13] == 0xc5u8 && code[off + 14] == 0x81u8 && code[off + 15] == 0xefu8
        && code[off + 16] == spec_modrm_byte(3u8, lane, lane)) by {
        if off == 0x2c7int { assert(code[0x2d4] == 0xc5u8 && code[0x2d5] == 0x81u8 && code[0x2d6] == 0xefu8 && code[0x2d7] == 0xc0u8); }
        else if off == 0x2daint { assert(code[0x2e7] == 0xc5u8 && code[0x2e8] == 0x81u8 && code[0x2e9] == 0xefu8 && code[0x2ea] == 0xc9u8); }
        else if off == 0x2edint { assert(code[0x2fa] == 0xc5u8 && code[0x2fb] == 0x81u8 && code[0x2fc] == 0xefu8 && code[0x2fd] == 0xd2u8); }
        else if off == 0x300int { assert(code[0x30d] == 0xc5u8 && code[0x30e] == 0x81u8 && code[0x30f] == 0xefu8 && code[0x310] == 0xdbu8); }
        else if off == 0x493int { assert(code[0x4a0] == 0xc5u8 && code[0x4a1] == 0x81u8 && code[0x4a2] == 0xefu8 && code[0x4a3] == 0xc0u8); }
        else if off == 0x4a6int { assert(code[0x4b3] == 0xc5u8 && code[0x4b4] == 0x81u8 && code[0x4b5] == 0xefu8 && code[0x4b6] == 0xc9u8); }
        else if off == 0x4b9int { assert(code[0x4c6] == 0xc5u8 && code[0x4c7] == 0x81u8 && code[0x4c8] == 0xefu8 && code[0x4c9] == 0xd2u8); }
        else { assert(code[0x4d9] == 0xc5u8 && code[0x4da] == 0x81u8 && code[0x4db] == 0xefu8 && code[0x4dc] == 0xdbu8); }
    };
    lemma_decode_vex2_bin_rr(code, off + 13, s4.rip, 0xefu8, SimdAluOp::Vpxor, false, lane, 15u8, lane);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpxor, false, lane, 15u8, lane);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    // [5] inc edx (2 B)
    assert(code[off + 17] == 0xffu8 && code[off + 18] == 0xc2u8) by {
        if off == 0x2c7int { assert(code[0x2d8] == 0xffu8 && code[0x2d9] == 0xc2u8); }
        else if off == 0x2daint { assert(code[0x2eb] == 0xffu8 && code[0x2ec] == 0xc2u8); }
        else if off == 0x2edint { assert(code[0x2fe] == 0xffu8 && code[0x2ff] == 0xc2u8); }
        else if off == 0x300int { assert(code[0x311] == 0xffu8 && code[0x312] == 0xc2u8); }
        else if off == 0x493int { assert(code[0x4a4] == 0xffu8 && code[0x4a5] == 0xc2u8); }
        else if off == 0x4a6int { assert(code[0x4b7] == 0xffu8 && code[0x4b8] == 0xc2u8); }
        else if off == 0x4b9int { assert(code[0x4ca] == 0xffu8 && code[0x4cb] == 0xc2u8); }
        else { assert(code[0x4dd] == 0xffu8 && code[0x4de] == 0xc2u8); }
    };
    let s6 = lemma_decode_step_incdec_r32(code, code_base, off + 17, exts[(idx + 5) as int], s5, REG_RDX, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    // Prove lane result equals `spec_xor16(spec_aes128_ctr_block(nonce, ctr), rk[0..16])`.
    assert(spec_xmm(s4, 15u8) == spec_nonce_rk0(nonce, rk)) by {
        lemma_read_write_ymm_diff(s2.ymm, lane, 15u8, Seq::new(32, |i: int| if i < 4 { spec_extract_byte(swapped, i) } else { 0u8 }));
        lemma_read_write_ymm_diff(s3.ymm, lane, 15u8, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s3, lane), 12u8), false));
    };
    let cb = spec_aes128_ctr_block(nonce, ctr);
    let expected = spec_xor16(cb, rk.subrange(0, 16));
    assert(spec_reg64(s2, REG_RAX) == swapped);
    assert((swapped & 0xffff_ffffu64) == swapped) by {
        let b0 = spec_extract_byte(v_ctr, 3) as u64;
        let b1 = spec_extract_byte(v_ctr, 2) as u64;
        let b2 = spec_extract_byte(v_ctr, 1) as u64;
        let b3 = spec_extract_byte(v_ctr, 0) as u64;
        assert(swapped == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
            | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)));
        assert(((b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
            | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)) & 0xffff_ffffu64)
            == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
                | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64))) by (bit_vector)
            requires b0 < 256u64, b1 < 256u64, b2 < 256u64, b3 < 256u64;
    };
    assert(spec_xmm(s5, lane) =~= expected) by {
        let v3 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(swapped, i) } else { 0u8 });
        let v3_step = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s2, REG_RAX) & 0xffff_ffffu64, i) } else { 0u8 });
        assert(v3 =~= v3_step);
        assert(s3.ymm == spec_write_ymm_concrete(s2.ymm, lane, v3));
        lemma_read_write_ymm_same(s2.ymm, lane, v3);
        let v4_raw = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s3, lane), 12u8);
        let v4 = spec_zero_upper_32(v4_raw, false);
        lemma_read_write_ymm_same(s3.ymm, lane, v4);
        let v5_raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 15u8), spec_ymm(s4, lane));
        let v5 = spec_zero_upper_32(v5_raw, false);
        lemma_read_write_ymm_same(s4.ymm, lane, v5);
        assert(spec_extract_byte(swapped, 0) == ((ctr >> 24u32) & 0xffu32) as u8
            && spec_extract_byte(swapped, 1) == ((ctr >> 16u32) & 0xffu32) as u8
            && spec_extract_byte(swapped, 2) == ((ctr >> 8u32) & 0xffu32) as u8
            && spec_extract_byte(swapped, 3) == (ctr & 0xffu32) as u8) by {
            let b0 = spec_extract_byte(v_ctr, 3);
            let b1 = spec_extract_byte(v_ctr, 2);
            let b2 = spec_extract_byte(v_ctr, 1);
            let b3 = spec_extract_byte(v_ctr, 0);
            assert(b0 == ((ctr >> 24u32) & 0xffu32) as u8
                && b1 == ((ctr >> 16u32) & 0xffu32) as u8
                && b2 == ((ctr >> 8u32) & 0xffu32) as u8
                && b3 == (ctr & 0xffu32) as u8) by (bit_vector)
                requires
                    v_ctr == ctr as u64,
                    b0 == ((v_ctr >> 24u64) & 0xffu64) as u8,
                    b1 == ((v_ctr >> 16u64) & 0xffu64) as u8,
                    b2 == ((v_ctr >> 8u64) & 0xffu64) as u8,
                    b3 == (v_ctr & 0xffu64) as u8;
            let s0b = b0 as u64; let s1b = b1 as u64; let s2b = b2 as u64; let s3b = b3 as u64;
            assert(swapped == (s0b | (s1b << 8u64) | (s2b << 16u64) | (s3b << 24u64)
                | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64)));
            assert((swapped & 0xffu64) == s0b
                && ((swapped >> 8u64) & 0xffu64) == s1b
                && ((swapped >> 16u64) & 0xffu64) == s2b
                && ((swapped >> 24u64) & 0xffu64) == s3b) by (bit_vector)
                requires
                    s0b < 256u64, s1b < 256u64, s2b < 256u64, s3b < 256u64,
                    swapped == (s0b | (s1b << 8u64) | (s2b << 16u64) | (s3b << 24u64)
                        | (0u64 << 32u64) | (0u64 << 40u64) | (0u64 << 48u64) | (0u64 << 56u64));
        };
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s5, lane)[i] == expected[i] by {
            let rk_i = rk[i];
            assert(spec_ymm(s4, 15u8)[i] == spec_xmm(s4, 15u8)[i]);
            assert(spec_ymm(s4, 15u8)[i] == (if i < 12 { nonce[i] } else { 0u8 }) ^ rk_i);
            assert(spec_ymm(s4, lane)[i] == (if i < 12 { 0u8 } else { cb[i] })) by {
                assert(spec_ymm(s4, lane) == v4);
                if i >= 12 {
                    assert(v4_raw[i] == spec_ymm(s3, lane)[i - 12]);
                    assert(spec_ymm(s3, lane) == v3);
                }
            };
            assert(spec_xmm(s5, lane)[i] == (spec_ymm(s4, 15u8)[i] ^ spec_ymm(s4, lane)[i]));
            if i < 12 {
                let n_i = nonce[i];
                assert(((n_i ^ rk_i) ^ 0u8) == (n_i ^ rk_i)) by (bit_vector);
            } else {
                let c_i = cb[i];
                assert(((0u8 ^ rk_i) ^ c_i) == (c_i ^ rk_i)) by (bit_vector);
            }
        };
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != lane implies spec_xmm(s6, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s2.ymm, lane, r, Seq::new(32, |i: int| if i < 4 { spec_extract_byte(swapped, i) } else { 0u8 }));
        lemma_read_write_ymm_diff(s3.ymm, lane, r, spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s3, lane), 12u8), false));
        lemma_read_write_ymm_diff(s4.ymm, lane, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s4, 15u8), spec_ymm(s4, lane)), false));
    };
    s6
}

/// Full `UWS_AEAD_AES_INIT4` (25 insts, 82 bytes, at `0x2c1` or `0x48d`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_aes_init4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    frame: u64,
    ctr: u32,
    nonce: Seq<u8>,
    rk: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        off == 0x2c1int || off == 0x48dint,
        exts.len() >= idx + 25,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RDX) == ctr as u64,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        nonce.len() == 12 && rk.len() == 176,
        spec_mem_bytes(s0.mem, (frame as int + 0x40) as u64, 16) == spec_nonce_rk0(nonce, rk),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.mem == s0.mem,
        s.rip == code_base.wrapping_add((off + 82) as u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RDX) == ctr.wrapping_add(4u32) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, 0u8) == spec_xor16(spec_aes128_ctr_block(nonce, ctr), rk.subrange(0, 16)),
        spec_xmm(s, 1u8) == spec_xor16(spec_aes128_ctr_block(nonce, ctr.wrapping_add(1u32)), rk.subrange(0, 16)),
        spec_xmm(s, 2u8) == spec_xor16(spec_aes128_ctr_block(nonce, ctr.wrapping_add(2u32)), rk.subrange(0, 16)),
        spec_xmm(s, 3u8) == spec_xor16(spec_aes128_ctr_block(nonce, ctr.wrapping_add(3u32)), rk.subrange(0, 16)),
        forall|r: u8| 4 <= r < 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let ea = (frame as int + 0x40) as u64;
    lemma_mem_range_readable_subrange(s0, frame, 272, ea, 16);
    lemma_ghash_sext_u8_small_eq(0x40u8);
    assert(code[off] == 0xc5u8 && code[off + 1] == 0x7au8 && code[off + 2] == 0x6fu8
        && code[off + 3] == 0x7cu8 && code[off + 4] == 0x24u8 && code[off + 5] == 0x40u8) by {
        if off == 0x2c1int {
            assert(code[0x2c1] == 0xc5u8 && code[0x2c2] == 0x7au8 && code[0x2c3] == 0x6fu8
                && code[0x2c4] == 0x7cu8 && code[0x2c5] == 0x24u8 && code[0x2c6] == 0x40u8);
        } else {
            assert(code[0x48d] == 0xc5u8 && code[0x48e] == 0x7au8 && code[0x48f] == 0x6fu8
                && code[0x490] == 0x7cu8 && code[0x491] == 0x24u8 && code[0x492] == 0x40u8);
        }
    };
    lemma_decode_vex2_vmovdqu_load_rsp(code, off, s0.rip, false, 15u8, 1u8, 0x40u32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 6usize, false, 15u8, REG_RSP, 0x40i64, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vmovdqu_load128_xmm(s0, s1, 15u8, ea, spec_nonce_rk0(nonce, rk));
    let s2 = lemma_stitched_aes_init4_lane(code, code_base, exts, idx + 1, s1, off + 6, 0u8, ctr, nonce, rk);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 1, 6);
    let c1 = ctr.wrapping_add(1u32);
    let s3 = lemma_stitched_aes_init4_lane(code, code_base, exts, idx + 7, s2, off + 25, 1u8, c1, nonce, rk);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 7, 6);
    let c2 = c1.wrapping_add(1u32);
    let s4 = lemma_stitched_aes_init4_lane(code, code_base, exts, idx + 13, s3, off + 44, 2u8, c2, nonce, rk);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 13, 6);
    let c3 = c2.wrapping_add(1u32);
    let s5 = lemma_stitched_aes_init4_lane(code, code_base, exts, idx + 19, s4, off + 63, 3u8, c3, nonce, rk);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 19, 6);
    assert(c2 == ctr.wrapping_add(2u32) && c3 == ctr.wrapping_add(3u32) && c3.wrapping_add(1u32) == ctr.wrapping_add(4u32)) by (bit_vector)
        requires c1 == ctr.wrapping_add(1u32), c2 == c1.wrapping_add(1u32), c3 == c2.wrapping_add(1u32);
    s5
}

/// One 4-lane AES round (`vmovdqu xmm14, [rcx+r*16]` + 4× `vaesenc`/`vaesenclast`, 5 insts).
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_aes_round4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    round: nat,
    rk_ptr: u64,
    rk: Seq<u8>,
    st0: Seq<u8>,
    st1: Seq<u8>,
    st2: Seq<u8>,
    st3: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code_base as nat + code.len() <= u64::MAX as nat + 1,
        code.len() <= usize::MAX as int,
        1 <= round <= 10,
        0 <= off,
        off + (if round >= 8 { 28int } else { 25int }) <= code.len(),
        exts.len() >= idx + 5,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        st0.len() == 16 && st1.len() == 16 && st2.len() == 16 && st3.len() == 16,
        spec_xmm(s0, 0u8) == st0 && spec_xmm(s0, 1u8) == st1
            && spec_xmm(s0, 2u8) == st2 && spec_xmm(s0, 3u8) == st3,
        code[off] == 0xc5u8 && code[off + 1] == 0x7au8 && code[off + 2] == 0x6fu8,
        round < 8 ==> (code[off + 3] == 0x71u8 && code[off + 4] == (round * 16) as u8),
        round >= 8 ==> (
            code[off + 3] == 0xb1u8 && code[off + 4] == (round * 16) as u8
            && code[off + 5] == 0u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8
        ),
        ({
            let o = off + (if round >= 8 { 8int } else { 5int });
            let op = if round == 10 { 0xddu8 } else { 0xdcu8 };
            code[o] == 0xc4u8 && code[o + 1] == 0xc2u8 && code[o + 2] == 0x79u8 && code[o + 3] == op && code[o + 4] == 0xc6u8
            && code[o + 5] == 0xc4u8 && code[o + 6] == 0xc2u8 && code[o + 7] == 0x71u8 && code[o + 8] == op && code[o + 9] == 0xceu8
            && code[o + 10] == 0xc4u8 && code[o + 11] == 0xc2u8 && code[o + 12] == 0x69u8 && code[o + 13] == op && code[o + 14] == 0xd6u8
            && code[o + 15] == 0xc4u8 && code[o + 16] == 0xc2u8 && code[o + 17] == 0x61u8 && code[o + 18] == op && code[o + 19] == 0xdeu8
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + (if round >= 8 { 28int } else { 25int })) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, 0u8) == spec_aes128_round(st0, rk, round),
        spec_xmm(s, 1u8) == spec_aes128_round(st1, rk, round),
        spec_xmm(s, 2u8) == spec_aes128_round(st2, rk, round),
        spec_xmm(s, 3u8) == spec_aes128_round(st3, rk, round),
        forall|r: u8| 4 <= r < 16u8 && r != 14u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    lemma_ghash_vex_bits();
    let d32 = (round * 16) as u32;
    let dk: u8 = if round >= 8 { 2u8 } else { 1u8 };
    let llen: usize = if round >= 8 { 8usize } else { 5usize };
    let ea = (rk_ptr as int + (round * 16) as int) as u64;
    let rk_r = Seq::new(16, |i: int| rk[(round * 16) as int + i]);
    lemma_mem_range_readable_subrange(s0, rk_ptr, 176, ea, 16);
    if round < 8 {
        lemma_ghash_sext_u8_small_eq(d32 as u8);
        assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector) requires d32 < 128u32;
    } else {
        lemma_sext_u32_small_eq(d32);
        assert((d32 & 0xffu32) as u8 == d32 as u8 && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
            && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
            requires d32 == 128u32 || d32 == 144u32 || d32 == 160u32;
    }
    assert(code[off + 3] == spec_modrm_byte(dk, 14u8, REG_RCX));
    lemma_decode_vex2_vmovdqu_load_base(code, off, s0.rip, false, 14u8, REG_RCX, dk, d32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, llen, false, 14u8, REG_RCX, d32 as i64, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(spec_mem_bytes(s0.mem, ea, 16) =~= rk_r);
    lemma_vmovdqu_load128_xmm(s0, s1, 14u8, ea, rk_r);
    let o = off + (llen as int);
    let op = if round == 10 { 0xddu8 } else { 0xdcu8 };
    let alu = if round == 10 { SimdAluOp::Vaesenclast } else { SimdAluOp::Vaesenc };
    lemma_decode_vex3_bin_rr(code, o, s1.rip, 0xc2u8, 0x79u8, op, alu, false, 0u8, 0u8, 14u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, alu, false, 0u8, 0u8, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_aes_round_post(s1, s2, 0u8, 14u8, alu, round, st0, rk, rk_r);
    lemma_decode_vex3_bin_rr(code, o + 5, s2.rip, 0xc2u8, 0x71u8, op, alu, false, 1u8, 1u8, 14u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 5usize, alu, false, 1u8, 1u8, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_aes_round_post(s2, s3, 1u8, 14u8, alu, round, st1, rk, rk_r);
    lemma_decode_vex3_bin_rr(code, o + 10, s3.rip, 0xc2u8, 0x69u8, op, alu, false, 2u8, 2u8, 14u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, alu, false, 2u8, 2u8, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_aes_round_post(s3, s4, 2u8, 14u8, alu, round, st2, rk, rk_r);
    lemma_decode_vex3_bin_rr(code, o + 15, s4.rip, 0xc2u8, 0x61u8, op, alu, false, 3u8, 3u8, 14u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 5usize, alu, false, 3u8, 3u8, 14u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_aes_round_post(s4, s5, 3u8, 14u8, alu, round, st3, rk, rk_r);
    s5
}

/// One lane of `UWS_AEAD_AES_XOR_STAGE4` (5 insts, 22 B for lane 0, 25 B for lanes 1..3).
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_aes_xor_stage_lane(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    lane: u8,
    in_ptr: u64,
    out_ptr: u64,
    frame: u64,
    pt: Seq<u8>,
    ks: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        lane < 4u8,
        ({
            let rel = if lane == 0u8 { 0int } else { 22int + ((lane - 1) as int) * 25 };
            off == 0x416int + rel || off == 0x709int + rel
        }),
        exts.len() >= idx + 5,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSI) == in_ptr,
        spec_reg64(s0, REG_RDI) == out_ptr,
        spec_reg64(s0, REG_RSP) == frame,
        in_ptr as nat + 64 <= u64::MAX as nat + 1,
        out_ptr as nat + 64 <= u64::MAX as nat + 1,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, in_ptr, 64),
        spec_mem_range_writable_ns(s0, out_ptr, 64),
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_ranges_disjoint(out_ptr, 64, frame, 272),
        pt.len() == 16 && ks.len() == 16,
        spec_mem_bytes(s0.mem, (in_ptr as int + (lane as int) * 16) as u64, 16) == pt,
        spec_xmm(s0, lane) == ks,
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
    ensures
        ({
            let ct = spec_xor16(pt, ks);
            let p = spec_be_block_to_pair(ct);
            let blen = if lane == 0u8 { 22int } else { 25int };
            spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + blen) as u64)
                && spec_perms_eq(s0, s)
                && spec_mem_bytes(s.mem, (out_ptr as int + (lane as int) * 16) as u64, 16) == ct
                && spec_mem_bytes(s.mem, (frame as int + (lane as int) * 16) as u64, 16) == spec_pair_to_xmm(p.0, p.1)
                && spec_mem_eq_outside3(
                    s0.mem, s.mem,
                    (out_ptr as int + (lane as int) * 16) as u64, 16,
                    (frame as int + (lane as int) * 16) as u64, 16,
                    frame, 0,
                )
                && (forall|r: u8| 0 <= r < 16u8 && r != lane && r != 14u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    lemma_ghash_vex_bits();
    let d32: u32 = ((lane as int) * 16) as u32;
    let dk: u8 = if lane == 0u8 { 0u8 } else { 1u8 };
    let l_in: usize = if lane == 0u8 { 4usize } else { 5usize };
    let l_st: usize = if lane == 0u8 { 5usize } else { 6usize };
    let ea_in = (in_ptr as int + (lane as int) * 16) as u64;
    let ea_out = (out_ptr as int + (lane as int) * 16) as u64;
    let ea_st = (frame as int + (lane as int) * 16) as u64;
    if lane > 0u8 {
        lemma_ghash_sext_u8_small_eq(d32 as u8);
        assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector) requires d32 < 128u32;
    }
    lemma_mem_range_readable_subrange(s0, in_ptr, 64, ea_in, 16);
    lemma_mem_range_writable_subrange(s0, out_ptr, 64, ea_out, 16);
    lemma_mem_range_no_sink_subrange(s0, out_ptr, 64, ea_out, 16);
    lemma_mem_range_writable_subrange(s0, frame, 264, ea_st, 16);
    lemma_mem_range_no_sink_subrange(s0, frame, 264, ea_st, 16);
    assert(spec_modrm_byte(0u8, 14u8, REG_RSI) == 0x36u8
        && spec_modrm_byte(1u8, 14u8, REG_RSI) == 0x76u8
        && spec_modrm_byte(0u8, 0u8, REG_RDI) == 0x07u8
        && spec_modrm_byte(1u8, 1u8, REG_RDI) == 0x4fu8
        && spec_modrm_byte(1u8, 2u8, REG_RDI) == 0x57u8
        && spec_modrm_byte(1u8, 3u8, REG_RDI) == 0x5fu8) by (compute_only);
    let b2_sh = (0x79u8 - (lane * 8u8) as u8) as u8;
    assert(code[off] == 0xc5u8 && code[off + 1] == 0x7au8 && code[off + 2] == 0x6fu8
        && code[off + 3] == spec_modrm_byte(dk, 14u8, REG_RSI)
        && (lane == 0u8 || code[off + 4] == d32 as u8)
        && code[off + l_in as int] == 0xc5u8 && code[off + l_in as int + 1] == 0x89u8
        && code[off + l_in as int + 2] == 0xefu8 && code[off + l_in as int + 3] == spec_modrm_byte(3u8, lane, lane)
        && code[off + l_in as int + 4] == 0xc5u8 && code[off + l_in as int + 5] == 0xfau8
        && code[off + l_in as int + 6] == 0x7fu8 && code[off + l_in as int + 7] == spec_modrm_byte(dk, lane, REG_RDI)
        && (lane == 0u8 || code[off + l_in as int + 8] == d32 as u8)
        && code[off + 2 * l_in as int + 4] == 0xc4u8 && code[off + 2 * l_in as int + 5] == 0xc2u8
        && code[off + 2 * l_in as int + 6] == b2_sh && code[off + 2 * l_in as int + 7] == 0x00u8
        && code[off + 2 * l_in as int + 8] == spec_modrm_byte(3u8, lane, 12u8)
        && code[off + 2 * l_in as int + 9] == 0xc5u8 && code[off + 2 * l_in as int + 10] == 0xfau8
        && code[off + 2 * l_in as int + 11] == 0x7fu8 && code[off + 2 * l_in as int + 12] == spec_modrm_byte(dk, lane, 4u8)
        && code[off + 2 * l_in as int + 13] == 0x24u8
        && (lane == 0u8 || code[off + 2 * l_in as int + 14] == d32 as u8)) by {
        if off == 0x416int {
            assert(code[0x416] == 0xc5u8 && code[0x417] == 0x7au8 && code[0x418] == 0x6fu8 && code[0x419] == 0x36u8
                && code[0x41a] == 0xc5u8 && code[0x41b] == 0x89u8 && code[0x41c] == 0xefu8 && code[0x41d] == 0xc0u8
                && code[0x41e] == 0xc5u8 && code[0x41f] == 0xfau8 && code[0x420] == 0x7fu8 && code[0x421] == 0x07u8
                && code[0x422] == 0xc4u8 && code[0x423] == 0xc2u8 && code[0x424] == 0x79u8 && code[0x425] == 0x00u8 && code[0x426] == 0xc4u8
                && code[0x427] == 0xc5u8 && code[0x428] == 0xfau8 && code[0x429] == 0x7fu8 && code[0x42a] == 0x04u8 && code[0x42b] == 0x24u8);
        } else if off == 0x42cint {
            assert(code[0x42c] == 0xc5u8 && code[0x42d] == 0x7au8 && code[0x42e] == 0x6fu8 && code[0x42f] == 0x76u8 && code[0x430] == 0x10u8
                && code[0x431] == 0xc5u8 && code[0x432] == 0x89u8 && code[0x433] == 0xefu8 && code[0x434] == 0xc9u8
                && code[0x435] == 0xc5u8 && code[0x436] == 0xfau8 && code[0x437] == 0x7fu8 && code[0x438] == 0x4fu8 && code[0x439] == 0x10u8
                && code[0x43a] == 0xc4u8 && code[0x43b] == 0xc2u8 && code[0x43c] == 0x71u8 && code[0x43d] == 0x00u8 && code[0x43e] == 0xccu8
                && code[0x43f] == 0xc5u8 && code[0x440] == 0xfau8 && code[0x441] == 0x7fu8 && code[0x442] == 0x4cu8 && code[0x443] == 0x24u8 && code[0x444] == 0x10u8);
        } else if off == 0x445int {
            assert(code[0x445] == 0xc5u8 && code[0x446] == 0x7au8 && code[0x447] == 0x6fu8 && code[0x448] == 0x76u8 && code[0x449] == 0x20u8
                && code[0x44a] == 0xc5u8 && code[0x44b] == 0x89u8 && code[0x44c] == 0xefu8 && code[0x44d] == 0xd2u8
                && code[0x44e] == 0xc5u8 && code[0x44f] == 0xfau8 && code[0x450] == 0x7fu8 && code[0x451] == 0x57u8 && code[0x452] == 0x20u8
                && code[0x453] == 0xc4u8 && code[0x454] == 0xc2u8 && code[0x455] == 0x69u8 && code[0x456] == 0x00u8 && code[0x457] == 0xd4u8
                && code[0x458] == 0xc5u8 && code[0x459] == 0xfau8 && code[0x45a] == 0x7fu8 && code[0x45b] == 0x54u8 && code[0x45c] == 0x24u8 && code[0x45d] == 0x20u8);
        } else if off == 0x45eint {
            assert(code[0x45e] == 0xc5u8 && code[0x45f] == 0x7au8 && code[0x460] == 0x6fu8 && code[0x461] == 0x76u8 && code[0x462] == 0x30u8
                && code[0x463] == 0xc5u8 && code[0x464] == 0x89u8 && code[0x465] == 0xefu8 && code[0x466] == 0xdbu8
                && code[0x467] == 0xc5u8 && code[0x468] == 0xfau8 && code[0x469] == 0x7fu8 && code[0x46a] == 0x5fu8 && code[0x46b] == 0x30u8
                && code[0x46c] == 0xc4u8 && code[0x46d] == 0xc2u8 && code[0x46e] == 0x61u8 && code[0x46f] == 0x00u8 && code[0x470] == 0xdcu8
                && code[0x471] == 0xc5u8 && code[0x472] == 0xfau8 && code[0x473] == 0x7fu8 && code[0x474] == 0x5cu8 && code[0x475] == 0x24u8 && code[0x476] == 0x30u8);
        } else if off == 0x709int {
            assert(code[0x709] == 0xc5u8 && code[0x70a] == 0x7au8 && code[0x70b] == 0x6fu8 && code[0x70c] == 0x36u8
                && code[0x70d] == 0xc5u8 && code[0x70e] == 0x89u8 && code[0x70f] == 0xefu8 && code[0x710] == 0xc0u8
                && code[0x711] == 0xc5u8 && code[0x712] == 0xfau8 && code[0x713] == 0x7fu8 && code[0x714] == 0x07u8
                && code[0x715] == 0xc4u8 && code[0x716] == 0xc2u8 && code[0x717] == 0x79u8 && code[0x718] == 0x00u8 && code[0x719] == 0xc4u8
                && code[0x71a] == 0xc5u8 && code[0x71b] == 0xfau8 && code[0x71c] == 0x7fu8 && code[0x71d] == 0x04u8 && code[0x71e] == 0x24u8);
        } else if off == 0x71fint {
            assert(code[0x71f] == 0xc5u8 && code[0x720] == 0x7au8 && code[0x721] == 0x6fu8 && code[0x722] == 0x76u8 && code[0x723] == 0x10u8
                && code[0x724] == 0xc5u8 && code[0x725] == 0x89u8 && code[0x726] == 0xefu8 && code[0x727] == 0xc9u8
                && code[0x728] == 0xc5u8 && code[0x729] == 0xfau8 && code[0x72a] == 0x7fu8 && code[0x72b] == 0x4fu8 && code[0x72c] == 0x10u8
                && code[0x72d] == 0xc4u8 && code[0x72e] == 0xc2u8 && code[0x72f] == 0x71u8 && code[0x730] == 0x00u8 && code[0x731] == 0xccu8
                && code[0x732] == 0xc5u8 && code[0x733] == 0xfau8 && code[0x734] == 0x7fu8 && code[0x735] == 0x4cu8 && code[0x736] == 0x24u8 && code[0x737] == 0x10u8);
        } else if off == 0x738int {
            assert(code[0x738] == 0xc5u8 && code[0x739] == 0x7au8 && code[0x73a] == 0x6fu8 && code[0x73b] == 0x76u8 && code[0x73c] == 0x20u8
                && code[0x73d] == 0xc5u8 && code[0x73e] == 0x89u8 && code[0x73f] == 0xefu8 && code[0x740] == 0xd2u8
                && code[0x741] == 0xc5u8 && code[0x742] == 0xfau8 && code[0x743] == 0x7fu8 && code[0x744] == 0x57u8 && code[0x745] == 0x20u8
                && code[0x746] == 0xc4u8 && code[0x747] == 0xc2u8 && code[0x748] == 0x69u8 && code[0x749] == 0x00u8 && code[0x74a] == 0xd4u8
                && code[0x74b] == 0xc5u8 && code[0x74c] == 0xfau8 && code[0x74d] == 0x7fu8 && code[0x74e] == 0x54u8 && code[0x74f] == 0x24u8 && code[0x750] == 0x20u8);
        } else {
            assert(code[0x751] == 0xc5u8 && code[0x752] == 0x7au8 && code[0x753] == 0x6fu8 && code[0x754] == 0x76u8 && code[0x755] == 0x30u8
                && code[0x756] == 0xc5u8 && code[0x757] == 0x89u8 && code[0x758] == 0xefu8 && code[0x759] == 0xdbu8
                && code[0x75a] == 0xc5u8 && code[0x75b] == 0xfau8 && code[0x75c] == 0x7fu8 && code[0x75d] == 0x5fu8 && code[0x75e] == 0x30u8
                && code[0x75f] == 0xc4u8 && code[0x760] == 0xc2u8 && code[0x761] == 0x61u8 && code[0x762] == 0x00u8 && code[0x763] == 0xdcu8
                && code[0x764] == 0xc5u8 && code[0x765] == 0xfau8 && code[0x766] == 0x7fu8 && code[0x767] == 0x5cu8 && code[0x768] == 0x24u8 && code[0x769] == 0x30u8);
        }
    };
    // [0] vmovdqu xmm14, [rsi + lane*16]
    lemma_decode_vex2_vmovdqu_load_base(code, off, s0.rip, false, 14u8, REG_RSI, dk, d32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, l_in, false, 14u8, REG_RSI, d32 as i64, ea_in);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vmovdqu_load128_xmm(s0, s1, 14u8, ea_in, pt);
    // [1] vpxor xmm(lane), xmm14, xmm(lane)
    lemma_decode_vex2_bin_rr(code, off + l_in as int, s1.rip, 0xefu8, SimdAluOp::Vpxor, false, lane, 14u8, lane);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, false, lane, 14u8, lane);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let ct = spec_xor16(pt, ks);
    assert(spec_xmm(s2, lane) =~= ct) by {
        let raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, 14u8), spec_ymm(s1, lane));
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(ct));
        lemma_read_write_xmm_same_128(s1.ymm, lane, ct);
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != lane implies spec_xmm(s2, r) == spec_xmm(s1, r) by {
        lemma_write_ymm_preserves_other_xmm(s1, s2, lane, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, 14u8), spec_ymm(s1, lane)), false), r);
    };
    // [2] vmovdqu [rdi + lane*16], xmm(lane)
    lemma_decode_vex2_vmovdqu_store_base(code, off + l_in as int + 4, s2.rip, false, REG_RDI, lane, dk, d32);
    let s3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s2, l_in, false, REG_RDI, d32 as i64, lane, ea_out);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    // [3] vpshufb xmm(lane), xmm(lane), xmm12
    lemma_decode_vex3_bin_rr(code, off + 2 * l_in as int + 4, s3.rip, 0xc2u8, b2_sh, 0x00u8, SimdAluOp::Vpshufb, false, lane, lane, 12u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdAluOp::Vpshufb, false, lane, lane, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    let p = spec_be_block_to_pair(ct);
    assert(spec_xmm(s4, lane) =~= spec_pair_to_xmm(p.0, p.1)) by {
        assert(spec_ymm(s3, lane).subrange(0, 16) =~= ct);
        assert(spec_ymm(s3, 12u8).subrange(0, 16) =~= spec_bswap128_mask());
        lemma_vpshufb_128_low(spec_ymm(s3, lane), spec_ymm(s3, 12u8));
        lemma_bswap128_eq_be_pair(ct);
        let raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s3, lane), spec_ymm(s3, 12u8));
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(spec_pair_to_xmm(p.0, p.1)));
        lemma_read_write_xmm_same_128(s3.ymm, lane, spec_pair_to_xmm(p.0, p.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != lane implies spec_xmm(s4, r) == spec_xmm(s3, r) by {
        lemma_write_ymm_preserves_other_xmm(s3, s4, lane, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s3, lane), spec_ymm(s3, 12u8)), false), r);
    };
    // [4] vmovdqu [rsp + lane*16], xmm(lane)
    lemma_decode_vex2_vmovdqu_store_rsp(code, off + 2 * l_in as int + 9, s4.rip, false, lane, dk, d32);
    let s5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s4, l_st, false, REG_RSP, d32 as i64, lane, ea_st);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_mem_bytes_eq_of_outside(s3.mem, s5.mem, ea_st, 16, ea_out, 16);
    lemma_mem_eq_outside_to3(s0.mem, s3.mem, ea_out, 16, ea_st, 16, frame, 0);
    lemma_mem_eq_outside_to3(s3.mem, s5.mem, ea_out, 16, ea_st, 16, frame, 0);
    lemma_mem_eq_outside3_trans(s0.mem, s3.mem, s5.mem, ea_out, 16, ea_st, 16, frame, 0);
    s5
}

/// Full 4-lane `UWS_AEAD_AES_XOR_STAGE4` (20 insts, 97 bytes, at `0x416` or `0x709`).
#[verifier::rlimit(80)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_aes_xor_stage4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    in_ptr: u64,
    out_ptr: u64,
    frame: u64,
    pt_all: Seq<u8>,
    ks0: Seq<u8>,
    ks1: Seq<u8>,
    ks2: Seq<u8>,
    ks3: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        off == 0x416int || off == 0x709int,
        exts.len() >= idx + 20,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSI) == in_ptr,
        spec_reg64(s0, REG_RDI) == out_ptr,
        spec_reg64(s0, REG_RSP) == frame,
        in_ptr as nat + 64 <= u64::MAX as nat + 1,
        out_ptr as nat + 64 <= u64::MAX as nat + 1,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, in_ptr, 64),
        spec_mem_range_writable_ns(s0, out_ptr, 64),
        spec_mem_range_writable_ns(s0, frame, 264),
        spec_ranges_disjoint(out_ptr, 64, in_ptr, 64),
        spec_ranges_disjoint(out_ptr, 64, frame, 272),
        spec_ranges_disjoint(in_ptr, 64, frame, 272),
        pt_all.len() == 64 && spec_mem_bytes(s0.mem, in_ptr, 64) == pt_all,
        ks0.len() == 16 && ks1.len() == 16 && ks2.len() == 16 && ks3.len() == 16,
        spec_xmm(s0, 0u8) == ks0 && spec_xmm(s0, 1u8) == ks1
            && spec_xmm(s0, 2u8) == ks2 && spec_xmm(s0, 3u8) == ks3,
        spec_xmm(s0, 12u8) == spec_bswap128_mask(),
    ensures
        ({
            let ct0 = spec_xor16(pt_all.subrange(0, 16), ks0);
            let ct1 = spec_xor16(pt_all.subrange(16, 32), ks1);
            let ct2 = spec_xor16(pt_all.subrange(32, 48), ks2);
            let ct3 = spec_xor16(pt_all.subrange(48, 64), ks3);
            let p0 = spec_be_block_to_pair(ct0);
            let p1 = spec_be_block_to_pair(ct1);
            let p2 = spec_be_block_to_pair(ct2);
            let p3 = spec_be_block_to_pair(ct3);
            spec_exec_n_from(code, code_base, exts, idx, s0, 20) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + 97) as u64)
                && spec_perms_eq(s0, s)
                && spec_mem_bytes(s.mem, out_ptr, 16) == ct0
                && spec_mem_bytes(s.mem, (out_ptr as int + 16) as u64, 16) == ct1
                && spec_mem_bytes(s.mem, (out_ptr as int + 32) as u64, 16) == ct2
                && spec_mem_bytes(s.mem, (out_ptr as int + 48) as u64, 16) == ct3
                && spec_mem_bytes(s.mem, frame, 16) == spec_pair_to_xmm(p0.0, p0.1)
                && spec_mem_bytes(s.mem, (frame as int + 16) as u64, 16) == spec_pair_to_xmm(p1.0, p1.1)
                && spec_mem_bytes(s.mem, (frame as int + 32) as u64, 16) == spec_pair_to_xmm(p2.0, p2.1)
                && spec_mem_bytes(s.mem, (frame as int + 48) as u64, 16) == spec_pair_to_xmm(p3.0, p3.1)
                && spec_mem_eq_outside3(s0.mem, s.mem, out_ptr, 64, frame, 64, frame, 0)
                && (forall|r: u8| 4 <= r < 16u8 && r != 14u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    let pt0 = pt_all.subrange(0, 16);
    let pt1 = pt_all.subrange(16, 32);
    let pt2 = pt_all.subrange(32, 48);
    let pt3 = pt_all.subrange(48, 64);
    assert(spec_mem_bytes(s0.mem, in_ptr, 16) =~= pt0);
    let s1 = lemma_stitched_aes_xor_stage_lane(code, code_base, exts, idx, s0, off, 0u8, in_ptr, out_ptr, frame, pt0, ks0);
    assert(spec_mem_bytes(s1.mem, (in_ptr as int + 16) as u64, 16) =~= pt1) by {
        assert forall|k: int| 0 <= k < 16 implies s1.mem[((in_ptr as int + 16 + k) as u64)] == pt1[k] by {
            assert(s0.mem[((in_ptr as int + 16 + k) as u64)] == pt_all[16 + k]);
        };
    };
    let s2 = lemma_stitched_aes_xor_stage_lane(code, code_base, exts, idx + 5, s1, off + 22, 1u8, in_ptr, out_ptr, frame, pt1, ks1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 5, 5);
    assert(spec_mem_bytes(s2.mem, (in_ptr as int + 32) as u64, 16) =~= pt2) by {
        assert forall|k: int| 0 <= k < 16 implies s2.mem[((in_ptr as int + 32 + k) as u64)] == pt2[k] by {
            assert(s0.mem[((in_ptr as int + 32 + k) as u64)] == pt_all[32 + k]);
        };
    };
    let s3 = lemma_stitched_aes_xor_stage_lane(code, code_base, exts, idx + 10, s2, off + 47, 2u8, in_ptr, out_ptr, frame, pt2, ks2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 10, 5);
    assert(spec_mem_bytes(s3.mem, (in_ptr as int + 48) as u64, 16) =~= pt3) by {
        assert forall|k: int| 0 <= k < 16 implies s3.mem[((in_ptr as int + 48 + k) as u64)] == pt3[k] by {
            assert(s0.mem[((in_ptr as int + 48 + k) as u64)] == pt_all[48 + k]);
        };
    };
    let s4 = lemma_stitched_aes_xor_stage_lane(code, code_base, exts, idx + 15, s3, off + 72, 3u8, in_ptr, out_ptr, frame, pt3, ks3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 15, 5);
    assert(spec_mem_eq_outside3(s0.mem, s4.mem, out_ptr, 64, frame, 64, frame, 0));
    let ct0 = spec_xor16(pt0, ks0);
    let ct1 = spec_xor16(pt1, ks1);
    let ct2 = spec_xor16(pt2, ks2);
    let p0 = spec_be_block_to_pair(ct0);
    let p1 = spec_be_block_to_pair(ct1);
    let p2 = spec_be_block_to_pair(ct2);
    assert(spec_mem_bytes(s4.mem, out_ptr, 16) =~= ct0);
    assert(spec_mem_bytes(s4.mem, (out_ptr as int + 16) as u64, 16) =~= ct1);
    assert(spec_mem_bytes(s4.mem, (out_ptr as int + 32) as u64, 16) =~= ct2);
    assert(spec_mem_bytes(s4.mem, frame, 16) =~= spec_pair_to_xmm(p0.0, p0.1));
    assert(spec_mem_bytes(s4.mem, (frame as int + 16) as u64, 16) =~= spec_pair_to_xmm(p1.0, p1.1));
    assert(spec_mem_bytes(s4.mem, (frame as int + 32) as u64, 16) =~= spec_pair_to_xmm(p2.0, p2.1));
    s4
}

/// GHASH Step A (`vpxor xmm7, xmm7, [rsp]` + `KMUL_SET(xmm7, xmm11)`, 10 insts, 51 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_step_a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    frame: u64,
    y: (u64, u64),
    x0: (u64, u64),
    h4p: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        off == 0x4dfint || off == 0x77bint,
        exts.len() >= idx + 10,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_bytes(s0.mem, frame, 16) == spec_pair_to_xmm(x0.0, x0.1),
        spec_xmm(s0, 7u8) == spec_pair_to_xmm(y.0, y.1),
        spec_xmm(s0, 11u8) == spec_pair_to_xmm(h4p.0, h4p.1),
    ensures
        ({
            let a0 = (x0.0 ^ y.0, x0.1 ^ y.1);
            let (lo, mid, hi) = spec_kmul_parts(a0, h4p);
            spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + 51) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 4u8) == spec_pair_to_xmm(lo.0, lo.1)
                && spec_xmm(s, 5u8) == spec_pair_to_xmm(mid.0, mid.1)
                && spec_xmm(s, 6u8) == spec_pair_to_xmm(hi.0, hi.1)
                && (forall|r: u8| 0 <= r < 16u8 && r != 4u8 && r != 5u8 && r != 6u8 && r != 7u8 && r != 14u8 && r != 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    lemma_ghash_vex_bits();
    lemma_mem_range_readable_subrange(s0, frame, 272, frame, 16);
    assert(code[off] == 0xc5u8 && code[off + 1] == 0xc1u8 && code[off + 2] == 0xefu8
        && code[off + 3] == 0x3cu8 && code[off + 4] == 0x24u8) by {
        if off == 0x4dfint { assert(code[0x4df] == 0xc5u8 && code[0x4e0] == 0xc1u8 && code[0x4e1] == 0xefu8 && code[0x4e2] == 0x3cu8 && code[0x4e3] == 0x24u8); }
        else { assert(code[0x77b] == 0xc5u8 && code[0x77c] == 0xc1u8 && code[0x77d] == 0xefu8 && code[0x77e] == 0x3cu8 && code[0x77f] == 0x24u8); }
    };
    lemma_decode_vex2_bin_rm_rsp(code, off, s0.rip, 0xefu8, SimdAluOp::Vpxor, false, 7u8, 7u8, 0u8, 0u32);
    let s1 = lemma_step_simd_bin_rm(code, code_base, exts[idx as int], s0, 5usize, SimdAluOp::Vpxor, false, 7u8, 7u8, REG_RSP, 0i64, frame);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let a0 = (x0.0 ^ y.0, x0.1 ^ y.1);
    assert(spec_xmm(s1, 7u8) =~= spec_pair_to_xmm(a0.0, a0.1)) by {
        let mvec = spec_pad_zero_32(spec_mem_bytes(s0.mem, frame, 16));
        assert(spec_ymm(s0, 7u8).subrange(0, 16) =~= spec_pair_to_xmm(y.0, y.1));
        assert(mvec.subrange(0, 16) =~= spec_pair_to_xmm(x0.0, x0.1));
        lemma_vpxor_128_low(spec_ymm(s0, 7u8), mvec);
        lemma_vpxor_pair(y, x0);
        let y0 = y.0; let y1 = y.1; let x00 = x0.0; let x01 = x0.1;
        assert((y0 ^ x00) == (x00 ^ y0) && (y1 ^ x01) == (x01 ^ y1)) by (bit_vector);
        let raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, 7u8), mvec);
        assert(spec_zero_upper_32(raw, false) =~= spec_pad_zero_32(spec_pair_to_xmm(a0.0, a0.1)));
        lemma_read_write_xmm_same_128(s0.ymm, 7u8, spec_pair_to_xmm(a0.0, a0.1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 7u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 7u8, r, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, 7u8), spec_pad_zero_32(spec_mem_bytes(s0.mem, frame, 16))), false));
    };
    let s2 = lemma_stitched_ghash_kmul_set(code, code_base, exts, idx + 1, s1, off + 5, 7u8, 11u8, a0, h4p);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 1, 9);
    s2
}

/// GHASH Step B/C/D (`vmovdqu xmm7, [rsp+disp]` + `KMUL_ACC(xmm7, b_reg)`, 13 insts, 64 bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_ghash_step_bcd(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    disp: u32,
    b_reg: u8,
    frame: u64,
    xk: (u64, u64),
    hkp: (u64, u64),
    acc_lo: (u64, u64),
    acc_mid: (u64, u64),
    acc_hi: (u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        ((off == 0x544int || off == 0x7aeint) && disp == 0x10u32 && b_reg == 10u8)
            || ((off == 0x5b6int || off == 0x7eeint) && disp == 0x20u32 && b_reg == 9u8)
            || ((off == 0x628int || off == 0x82eint) && disp == 0x30u32 && b_reg == 8u8),
        exts.len() >= idx + 13,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        spec_mem_bytes(s0.mem, (frame as int + disp as int) as u64, 16) == spec_pair_to_xmm(xk.0, xk.1),
        spec_xmm(s0, b_reg) == spec_pair_to_xmm(hkp.0, hkp.1),
        spec_xmm(s0, 4u8) == spec_pair_to_xmm(acc_lo.0, acc_lo.1),
        spec_xmm(s0, 5u8) == spec_pair_to_xmm(acc_mid.0, acc_mid.1),
        spec_xmm(s0, 6u8) == spec_pair_to_xmm(acc_hi.0, acc_hi.1),
    ensures
        ({
            let (lo, mid, hi) = spec_kmul_parts(xk, hkp);
            spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + 64) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 4u8) == spec_pair_to_xmm(acc_lo.0 ^ lo.0, acc_lo.1 ^ lo.1)
                && spec_xmm(s, 5u8) == spec_pair_to_xmm(acc_mid.0 ^ mid.0, acc_mid.1 ^ mid.1)
                && spec_xmm(s, 6u8) == spec_pair_to_xmm(acc_hi.0 ^ hi.0, acc_hi.1 ^ hi.1)
                && (forall|r: u8| 0 <= r < 16u8 && r != 4u8 && r != 5u8 && r != 6u8 && r != 7u8 && r != 14u8 && r != 15u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    lemma_ghash_vex_bits();
    let ea = (frame as int + disp as int) as u64;
    lemma_mem_range_readable_subrange(s0, frame, 272, ea, 16);
    lemma_ghash_sext_u8_small_eq(disp as u8);
    assert((disp as u8) as i8 as i64 == disp as i64) by (bit_vector) requires disp < 128u32;
    assert(code[off] == 0xc5u8 && code[off + 1] == 0xfau8 && code[off + 2] == 0x6fu8
        && code[off + 3] == 0x7cu8 && code[off + 4] == 0x24u8 && code[off + 5] == disp as u8) by {
        if off == 0x544int { assert(code[0x544] == 0xc5u8 && code[0x545] == 0xfau8 && code[0x546] == 0x6fu8 && code[0x547] == 0x7cu8 && code[0x548] == 0x24u8 && code[0x549] == 0x10u8); }
        else if off == 0x5b6int { assert(code[0x5b6] == 0xc5u8 && code[0x5b7] == 0xfau8 && code[0x5b8] == 0x6fu8 && code[0x5b9] == 0x7cu8 && code[0x5ba] == 0x24u8 && code[0x5bb] == 0x20u8); }
        else if off == 0x628int { assert(code[0x628] == 0xc5u8 && code[0x629] == 0xfau8 && code[0x62a] == 0x6fu8 && code[0x62b] == 0x7cu8 && code[0x62c] == 0x24u8 && code[0x62d] == 0x30u8); }
        else if off == 0x7aeint { assert(code[0x7ae] == 0xc5u8 && code[0x7af] == 0xfau8 && code[0x7b0] == 0x6fu8 && code[0x7b1] == 0x7cu8 && code[0x7b2] == 0x24u8 && code[0x7b3] == 0x10u8); }
        else if off == 0x7eeint { assert(code[0x7ee] == 0xc5u8 && code[0x7ef] == 0xfau8 && code[0x7f0] == 0x6fu8 && code[0x7f1] == 0x7cu8 && code[0x7f2] == 0x24u8 && code[0x7f3] == 0x20u8); }
        else { assert(code[0x82e] == 0xc5u8 && code[0x82f] == 0xfau8 && code[0x830] == 0x6fu8 && code[0x831] == 0x7cu8 && code[0x832] == 0x24u8 && code[0x833] == 0x30u8); }
    };
    lemma_decode_vex2_vmovdqu_load_rsp(code, off, s0.rip, false, 7u8, 1u8, disp);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 6usize, false, 7u8, REG_RSP, disp as i64, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vmovdqu_load128_xmm(s0, s1, 7u8, ea, spec_pair_to_xmm(xk.0, xk.1));
    let s2 = lemma_stitched_ghash_kmul_acc(code, code_base, exts, idx + 1, s1, off + 6, b_reg, xk, hkp, acc_lo, acc_mid, acc_hi);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 1, 12);
    s2
}

/// Save `xmm6..xmm15` to `[frame+0x50..frame+0xf0)` (`0x009..0x05a`, 10 insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_save_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= idx + 10,
        cur.regs == s0.regs,
        cur.regs.len() == 128,
        cur.ymm == s_entry.ymm,
        s_entry.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(cur, frame, 264),
        cur.rip == code_base.wrapping_add((if k <= 3 { 0x009int + (k as int) * 6 } else { 0x01bint + ((k - 3) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, k) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, (frame as int + 0x50) as u64, 160),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==>
            spec_mem_bytes(cur.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(sf),
        sf.regs == s0.regs,
        sf.ymm == s_entry.ymm,
        sf.rip == code_base.wrapping_add(0x05au64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, (frame as int + 0x50) as u64, 160),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(sf.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        lemma_ghash_vex_bits();
        let reg = (6 + k) as u8;
        let off = if k <= 3 { 0x009int + (k as int) * 6 } else { 0x01bint + ((k - 3) as int) * 9 };
        let dk: u8 = if k < 3 { 1u8 } else { 2u8 };
        let d32 = (0x50 + k * 16) as u32;
        let slen: usize = if k < 3 { 6usize } else { 9usize };
        let ea = (frame as int + d32 as int) as u64;
        lemma_mem_range_writable_subrange(cur, frame, 264, ea, 16);
        lemma_mem_range_no_sink_subrange(cur, frame, 264, ea, 16);
        if dk == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector) requires d32 < 128u32;
            lemma_ghash_sext_u8_small_eq(d32 as u8);
        } else {
            lemma_sext_u32_small_eq(d32);
            assert((d32 & 0xffu32) as u8 == d32 as u8 && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
                requires 0x80u32 <= d32 && d32 <= 0xe0u32;
        }
        assert(code[off] == 0xc5u8 && code[off + 1] == (if reg >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x7fu8 && code[off + 3] == spec_modrm_byte(dk, reg, 4u8)
            && code[off + 4] == 0x24u8 && code[off + 5] == d32 as u8
            && (dk == 1u8 || (code[off + 6] == 0u8 && code[off + 7] == 0u8 && code[off + 8] == 0u8))) by {
            if k == 0 { assert(code[0x009] == 0xc5u8 && code[0x00a] == 0xfau8 && code[0x00b] == 0x7fu8 && code[0x00c] == 0x74u8 && code[0x00d] == 0x24u8 && code[0x00e] == 0x50u8); }
            else if k == 1 { assert(code[0x00f] == 0xc5u8 && code[0x010] == 0xfau8 && code[0x011] == 0x7fu8 && code[0x012] == 0x7cu8 && code[0x013] == 0x24u8 && code[0x014] == 0x60u8); }
            else if k == 2 { assert(code[0x015] == 0xc5u8 && code[0x016] == 0x7au8 && code[0x017] == 0x7fu8 && code[0x018] == 0x44u8 && code[0x019] == 0x24u8 && code[0x01a] == 0x70u8); }
            else if k == 3 { assert(code[0x01b] == 0xc5u8 && code[0x01c] == 0x7au8 && code[0x01d] == 0x7fu8 && code[0x01e] == 0x8cu8 && code[0x01f] == 0x24u8 && code[0x020] == 0x80u8 && code[0x021] == 0u8 && code[0x022] == 0u8 && code[0x023] == 0u8); }
            else if k == 4 { assert(code[0x024] == 0xc5u8 && code[0x025] == 0x7au8 && code[0x026] == 0x7fu8 && code[0x027] == 0x94u8 && code[0x028] == 0x24u8 && code[0x029] == 0x90u8 && code[0x02a] == 0u8 && code[0x02b] == 0u8 && code[0x02c] == 0u8); }
            else if k == 5 { assert(code[0x02d] == 0xc5u8 && code[0x02e] == 0x7au8 && code[0x02f] == 0x7fu8 && code[0x030] == 0x9cu8 && code[0x031] == 0x24u8 && code[0x032] == 0xa0u8 && code[0x033] == 0u8 && code[0x034] == 0u8 && code[0x035] == 0u8); }
            else if k == 6 { assert(code[0x036] == 0xc5u8 && code[0x037] == 0x7au8 && code[0x038] == 0x7fu8 && code[0x039] == 0xa4u8 && code[0x03a] == 0x24u8 && code[0x03b] == 0xb0u8 && code[0x03c] == 0u8 && code[0x03d] == 0u8 && code[0x03e] == 0u8); }
            else if k == 7 { assert(code[0x03f] == 0xc5u8 && code[0x040] == 0x7au8 && code[0x041] == 0x7fu8 && code[0x042] == 0xacu8 && code[0x043] == 0x24u8 && code[0x044] == 0xc0u8 && code[0x045] == 0u8 && code[0x046] == 0u8 && code[0x047] == 0u8); }
            else if k == 8 { assert(code[0x048] == 0xc5u8 && code[0x049] == 0x7au8 && code[0x04a] == 0x7fu8 && code[0x04b] == 0xb4u8 && code[0x04c] == 0x24u8 && code[0x04d] == 0xd0u8 && code[0x04e] == 0u8 && code[0x04f] == 0u8 && code[0x050] == 0u8); }
            else { assert(code[0x051] == 0xc5u8 && code[0x052] == 0x7au8 && code[0x053] == 0x7fu8 && code[0x054] == 0xbcu8 && code[0x055] == 0x24u8 && code[0x056] == 0xe0u8 && code[0x057] == 0u8 && code[0x058] == 0u8 && code[0x059] == 0u8); }
        };
        lemma_decode_vex2_vmovdqu_store_rsp(code, off, cur.rip, false, reg, dk, d32);
        let nxt = lemma_step_vmovdqu_store(code, code_base, exts[(idx + k) as int], cur, slen, false, REG_RSP, d32 as i64, reg, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, k);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 16, (frame as int + 0x50) as u64, 160);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, (frame as int + 0x50) as u64, 160);
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies
            spec_mem_bytes(nxt.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r) by {
            let ra = (frame as int + 0x50 + ((r - 6) as int) * 16) as u64;
            if r < reg { lemma_mem_bytes_eq_of_outside(cur.mem, nxt.mem, ea, 16, ra, 16); }
        };
        lemma_stitched_save_xmm(code, code_base, exts, idx, s_entry, s0, nxt, frame, k + 1)
    }
}

/// Zero `[frame..frame+0x50)` and `ymm0..ymm5` (`0x8ac..0x8e1`, 11 insts).
#[verifier::rlimit(45)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_zero_scratch_and_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 11,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x8acu64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 264),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(sf),
        sf.regs == s0.regs,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x8e1u64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, frame, 80),
        spec_mem_zeroed(sf.mem, frame, 80),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(sf, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
{
    lemma_ghash_vex_bits();
    let z16 = Seq::new(16, |_i: int| 0u8);
    let z32 = spec_pad_zero_32(z16);
    // [0] vpxor xmm0, xmm0, xmm0 (0x8ac, 4 B)
    assert(code[0x8ac] == 0xc5u8 && code[0x8ad] == 0xf9u8 && code[0x8ae] == 0xefu8 && code[0x8af] == 0xc0u8);
    lemma_decode_vex2_bin_rr(code, 0x8acint, s0.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, 0u8), spec_ymm(s0, 0u8)), false) =~= z32) by {
        assert forall|i: int| 0 <= i < 16 implies (spec_ymm(s0, 0u8)[i] ^ spec_ymm(s0, 0u8)[i]) == 0u8 by {
            let x = spec_ymm(s0, 0u8)[i]; assert((x ^ x) == 0u8) by (bit_vector);
        };
    };
    lemma_read_write_ymm_same(s0.ymm, 0u8, z32);
    lemma_read_write_xmm_same_128(s0.ymm, 0u8, z16);
    // [1..6] 5x vmovdqu [rsp + 0x00..0x40], xmm0
    lemma_mem_range_writable_subrange(s1, frame, 264, frame, 16);
    lemma_mem_range_no_sink_subrange(s1, frame, 264, frame, 16);
    assert(code[0x8b0] == 0xc5u8 && code[0x8b1] == 0xfau8 && code[0x8b2] == 0x7fu8 && code[0x8b3] == 0x04u8 && code[0x8b4] == 0x24u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x8b0int, s1.rip, false, 0u8, 0u8, 0u32);
    let s2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s1, 5usize, false, REG_RSP, 0i64, 0u8, frame);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_ghash_sext_u8_small_eq(0x10u8); lemma_ghash_sext_u8_small_eq(0x20u8);
    lemma_ghash_sext_u8_small_eq(0x30u8); lemma_ghash_sext_u8_small_eq(0x40u8);
    lemma_mem_range_writable_subrange(s2, frame, 264, (frame as int + 0x10) as u64, 16);
    lemma_mem_range_no_sink_subrange(s2, frame, 264, (frame as int + 0x10) as u64, 16);
    assert(code[0x8b5] == 0xc5u8 && code[0x8b6] == 0xfau8 && code[0x8b7] == 0x7fu8 && code[0x8b8] == 0x44u8 && code[0x8b9] == 0x24u8 && code[0x8ba] == 0x10u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x8b5int, s2.rip, false, 0u8, 1u8, 0x10u32);
    let s3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s2, 6usize, false, REG_RSP, 0x10i64, 0u8, (frame as int + 0x10) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_mem_range_writable_subrange(s3, frame, 264, (frame as int + 0x20) as u64, 16);
    lemma_mem_range_no_sink_subrange(s3, frame, 264, (frame as int + 0x20) as u64, 16);
    assert(code[0x8bb] == 0xc5u8 && code[0x8bc] == 0xfau8 && code[0x8bd] == 0x7fu8 && code[0x8be] == 0x44u8 && code[0x8bf] == 0x24u8 && code[0x8c0] == 0x20u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x8bbint, s3.rip, false, 0u8, 1u8, 0x20u32);
    let s4 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s3, 6usize, false, REG_RSP, 0x20i64, 0u8, (frame as int + 0x20) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_mem_range_writable_subrange(s4, frame, 264, (frame as int + 0x30) as u64, 16);
    lemma_mem_range_no_sink_subrange(s4, frame, 264, (frame as int + 0x30) as u64, 16);
    assert(code[0x8c1] == 0xc5u8 && code[0x8c2] == 0xfau8 && code[0x8c3] == 0x7fu8 && code[0x8c4] == 0x44u8 && code[0x8c5] == 0x24u8 && code[0x8c6] == 0x30u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x8c1int, s4.rip, false, 0u8, 1u8, 0x30u32);
    let s5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s4, 6usize, false, REG_RSP, 0x30i64, 0u8, (frame as int + 0x30) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_mem_range_writable_subrange(s5, frame, 264, (frame as int + 0x40) as u64, 16);
    lemma_mem_range_no_sink_subrange(s5, frame, 264, (frame as int + 0x40) as u64, 16);
    assert(code[0x8c7] == 0xc5u8 && code[0x8c8] == 0xfau8 && code[0x8c9] == 0x7fu8 && code[0x8ca] == 0x44u8 && code[0x8cb] == 0x24u8 && code[0x8cc] == 0x40u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x8c7int, s5.rip, false, 0u8, 1u8, 0x40u32);
    let s6 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 5) as int], s5, 6usize, false, REG_RSP, 0x40i64, 0u8, (frame as int + 0x40) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_mem_eq_outside(s0.mem, s6.mem, frame, 80));
    assert(spec_mem_bytes(s2.mem, frame, 16) == z16);
    assert(spec_mem_bytes(s3.mem, (frame as int + 0x10) as u64, 16) == z16);
    assert(spec_mem_bytes(s4.mem, (frame as int + 0x20) as u64, 16) == z16);
    assert(spec_mem_bytes(s5.mem, (frame as int + 0x30) as u64, 16) == z16);
    assert(spec_mem_bytes(s6.mem, (frame as int + 0x40) as u64, 16) == z16);
    assert(spec_mem_zeroed(s6.mem, frame, 80)) by {
        assert forall|k: nat| k < 80 implies #[trigger] s6.mem[((frame as nat) + k) as u64] == 0u8 by {
            let addr = ((frame as nat) + k) as u64;
            if k < 16 { assert(s2.mem[addr] == spec_mem_bytes(s2.mem, frame, 16)[k as int]); }
            else if k < 32 { assert(s3.mem[addr] == spec_mem_bytes(s3.mem, (frame as int + 0x10) as u64, 16)[(k - 16) as int]); }
            else if k < 48 { assert(s4.mem[addr] == spec_mem_bytes(s4.mem, (frame as int + 0x20) as u64, 16)[(k - 32) as int]); }
            else if k < 64 { assert(s5.mem[addr] == spec_mem_bytes(s5.mem, (frame as int + 0x30) as u64, 16)[(k - 48) as int]); }
            else { assert(s6.mem[addr] == spec_mem_bytes(s6.mem, (frame as int + 0x40) as u64, 16)[(k - 64) as int]); }
        };
    };
    // [6..11] vpxor xmm1..5
    lemma_stitched_zero_xmm1_5(code, code_base, exts, idx, s0, s6, 1)
}

#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
proof fn lemma_stitched_zero_xmm1_5(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    j: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        1 <= j <= 6,
        exts.len() >= idx + 11,
        cur.regs == s0.regs,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0x8cdint + ((j - 1) as int) * 4) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (5 + j) as nat) == Some(cur),
        forall|r: u8| 0 <= r < j as u8 ==> spec_ymm(cur, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == cur.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x8e1u64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(sf, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
    decreases 6 - j,
{
    if j == 6 {
        cur
    } else {
        lemma_ghash_vex_bits();
        let z32 = spec_pad_zero_32(Seq::new(16, |_i: int| 0u8));
        let ju = j as u8;
        let off = 0x8cdint + ((j - 1) as int) * 4;
        assert(code[off] == 0xc5u8 && code[off + 1] == (0xf9u8 - (ju * 8u8) as u8)
            && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, ju, ju)) by {
            if j == 1 { assert(code[0x8cd] == 0xc5u8 && code[0x8ce] == 0xf1u8 && code[0x8cf] == 0xefu8 && code[0x8d0] == 0xc9u8); }
            else if j == 2 { assert(code[0x8d1] == 0xc5u8 && code[0x8d2] == 0xe9u8 && code[0x8d3] == 0xefu8 && code[0x8d4] == 0xd2u8); }
            else if j == 3 { assert(code[0x8d5] == 0xc5u8 && code[0x8d6] == 0xe1u8 && code[0x8d7] == 0xefu8 && code[0x8d8] == 0xdbu8); }
            else if j == 4 { assert(code[0x8d9] == 0xc5u8 && code[0x8da] == 0xd9u8 && code[0x8db] == 0xefu8 && code[0x8dc] == 0xe4u8); }
            else { assert(code[0x8dd] == 0xc5u8 && code[0x8de] == 0xd1u8 && code[0x8df] == 0xefu8 && code[0x8e0] == 0xedu8); }
        };
        lemma_decode_vex2_bin_rr(code, off, cur.rip, 0xefu8, SimdAluOp::Vpxor, false, ju, ju, ju);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5 + j) as int], cur, 4usize, SimdAluOp::Vpxor, false, ju, ju, ju);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (5 + j) as nat);
        assert(spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(cur, ju), spec_ymm(cur, ju)), false) =~= z32) by {
            assert forall|i: int| 0 <= i < 16 implies (spec_ymm(cur, ju)[i] ^ spec_ymm(cur, ju)[i]) == 0u8 by {
                let x = spec_ymm(cur, ju)[i]; assert((x ^ x) == 0u8) by (bit_vector);
            };
        };
        assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, ju, z32));
        lemma_read_write_ymm_same(cur.ymm, ju, z32);
        assert forall|r: u8| 0 <= r < j as u8 implies spec_ymm(nxt, r) == z32 by {
            assert(spec_ymm(cur, r) == z32);
            lemma_read_write_ymm_diff(cur.ymm, ju, r, z32);
            assert(spec_ymm(nxt, r) =~= spec_ymm(cur, r));
        };
        lemma_stitched_zero_xmm1_5(code, code_base, exts, idx, s0, nxt, j + 1)
    }
}

/// Restore `xmm6..xmm15` from `[frame+0x50..frame+0xf0)` (`0x8e1..0x932`, 10 insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_stitched_restore_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_GHASH_STITCHED_AESNI_BYTES@,
        code_base as nat + AES_GCM_STITCHED_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= idx + 10,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 272 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 272),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, (frame as int + 0x50 + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        cur.rip == code_base.wrapping_add((if k <= 3 { 0x8e1int + (k as int) * 6 } else { 0x8f3int + ((k - 3) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, k) == Some(cur),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(cur, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x932u64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(sf, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        lemma_ghash_vex_bits();
        let reg = (6 + k) as u8;
        let off = if k <= 3 { 0x8e1int + (k as int) * 6 } else { 0x8f3int + ((k - 3) as int) * 9 };
        let dk: u8 = if k < 3 { 1u8 } else { 2u8 };
        let d32 = (0x50 + k * 16) as u32;
        let slen: usize = if k < 3 { 6usize } else { 9usize };
        let ea = (frame as int + d32 as int) as u64;
        lemma_mem_range_readable_subrange(s0, frame, 272, ea, 16);
        if dk == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector) requires d32 < 128u32;
            lemma_ghash_sext_u8_small_eq(d32 as u8);
        } else {
            lemma_sext_u32_small_eq(d32);
            assert((d32 & 0xffu32) as u8 == d32 as u8 && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
                && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
                requires 0x80u32 <= d32 && d32 <= 0xe0u32;
        }
        assert(code[off] == 0xc5u8 && code[off + 1] == (if reg >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x6fu8 && code[off + 3] == spec_modrm_byte(dk, reg, 4u8)
            && code[off + 4] == 0x24u8 && code[off + 5] == d32 as u8
            && (dk == 1u8 || (code[off + 6] == 0u8 && code[off + 7] == 0u8 && code[off + 8] == 0u8))) by {
            if k == 0 { assert(code[0x8e1] == 0xc5u8 && code[0x8e2] == 0xfau8 && code[0x8e3] == 0x6fu8 && code[0x8e4] == 0x74u8 && code[0x8e5] == 0x24u8 && code[0x8e6] == 0x50u8); }
            else if k == 1 { assert(code[0x8e7] == 0xc5u8 && code[0x8e8] == 0xfau8 && code[0x8e9] == 0x6fu8 && code[0x8ea] == 0x7cu8 && code[0x8eb] == 0x24u8 && code[0x8ec] == 0x60u8); }
            else if k == 2 { assert(code[0x8ed] == 0xc5u8 && code[0x8ee] == 0x7au8 && code[0x8ef] == 0x6fu8 && code[0x8f0] == 0x44u8 && code[0x8f1] == 0x24u8 && code[0x8f2] == 0x70u8); }
            else if k == 3 { assert(code[0x8f3] == 0xc5u8 && code[0x8f4] == 0x7au8 && code[0x8f5] == 0x6fu8 && code[0x8f6] == 0x8cu8 && code[0x8f7] == 0x24u8 && code[0x8f8] == 0x80u8 && code[0x8f9] == 0u8 && code[0x8fa] == 0u8 && code[0x8fb] == 0u8); }
            else if k == 4 { assert(code[0x8fc] == 0xc5u8 && code[0x8fd] == 0x7au8 && code[0x8fe] == 0x6fu8 && code[0x8ff] == 0x94u8 && code[0x900] == 0x24u8 && code[0x901] == 0x90u8 && code[0x902] == 0u8 && code[0x903] == 0u8 && code[0x904] == 0u8); }
            else if k == 5 { assert(code[0x905] == 0xc5u8 && code[0x906] == 0x7au8 && code[0x907] == 0x6fu8 && code[0x908] == 0x9cu8 && code[0x909] == 0x24u8 && code[0x90a] == 0xa0u8 && code[0x90b] == 0u8 && code[0x90c] == 0u8 && code[0x90d] == 0u8); }
            else if k == 6 { assert(code[0x90e] == 0xc5u8 && code[0x90f] == 0x7au8 && code[0x910] == 0x6fu8 && code[0x911] == 0xa4u8 && code[0x912] == 0x24u8 && code[0x913] == 0xb0u8 && code[0x914] == 0u8 && code[0x915] == 0u8 && code[0x916] == 0u8); }
            else if k == 7 { assert(code[0x917] == 0xc5u8 && code[0x918] == 0x7au8 && code[0x919] == 0x6fu8 && code[0x91a] == 0xacu8 && code[0x91b] == 0x24u8 && code[0x91c] == 0xc0u8 && code[0x91d] == 0u8 && code[0x91e] == 0u8 && code[0x91f] == 0u8); }
            else if k == 8 { assert(code[0x920] == 0xc5u8 && code[0x921] == 0x7au8 && code[0x922] == 0x6fu8 && code[0x923] == 0xb4u8 && code[0x924] == 0x24u8 && code[0x925] == 0xd0u8 && code[0x926] == 0u8 && code[0x927] == 0u8 && code[0x928] == 0u8); }
            else { assert(code[0x929] == 0xc5u8 && code[0x92a] == 0x7au8 && code[0x92b] == 0x6fu8 && code[0x92c] == 0xbcu8 && code[0x92d] == 0x24u8 && code[0x92e] == 0xe0u8 && code[0x92f] == 0u8 && code[0x930] == 0u8 && code[0x931] == 0u8); }
        };
        lemma_decode_vex2_vmovdqu_load_rsp(code, off, cur.rip, false, reg, dk, d32);
        let nxt = lemma_step_vmovdqu_load(code, code_base, exts[(idx + k) as int], cur, slen, false, reg, REG_RSP, d32 as i64, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, k);
        lemma_vmovdqu_load128_xmm(cur, nxt, reg, ea, spec_xmm(s_entry, reg));
        lemma_stitched_restore_xmm(code, code_base, exts, idx, s_entry, s0, nxt, frame, k + 1)
    }
}

} // verus!
