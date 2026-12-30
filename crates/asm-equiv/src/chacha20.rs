//! Verus machine-code functional-equivalence proof for `uws_chacha20_xor_avx2`
//! (`3,615` bytes, 8-block parallel `AVX2` `YMM` + 1-block `XMM` loop + tail byte loop
//! + 35-`YMM` stack scrub) directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_aead::chacha20_xor_avx2`:
//! - Requires valid win64 ABI entry (`rcx = key`, `edx = start_ctr`, `r8 = nonce`, `r9 = input`,
//!   `[entry_rsp+40] = len`, `[entry_rsp+48] = out`), `len <= 0x1000_0000`, non-aliasing regions.
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= spec_chacha20_steps(len)`).
//! - Proves for all `0 <= k < len`:
//!   `sf.mem[out_ptr + k] == s0.mem[in_ptr + k] ^ spec_chacha20_stream_byte(key, start_ctr, nonce, k)`.
//! - Proves win64 ABI postconditions: `rsp == entry_rsp + 8`, `rip == ret_addr`,
//!   callee-saved GPRs preserved, `XMM6..XMM15[127:0]` preserved,
//!   `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` zeroed (`ymm_volatile_zeroed`),
//!   and memory framing outside `[out_ptr, out_ptr + len) ∪ [entry_rsp - 1384, entry_rsp)`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::{
    lemma_decode_addsub_r64_imm8, lemma_decode_mov_abs_ri64, lemma_decode_mov_ri32,
    lemma_decode_mov_rm64_rsp_disp, lemma_decode_ret, lemma_decode_xor_rr32, spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R10, REG_R11, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX, REG_RSP, lemma_exec_seq,
    lemma_exec_snoc, lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans,
    lemma_mem_range_readable_subrange, lemma_mem_range_writable_subrange,
    lemma_read_write_reg64_diff, lemma_read_write_reg64_same, lemma_read_write_reg64_w32_same,
    lemma_step_alu_reg_dst, lemma_step_mov_ri, lemma_step_mov_rm64, lemma_step_ret,
    spec_exec_n, spec_exec_n_from, spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable,
    spec_mem_range_writable, spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64,
    spec_step_bytes, spec_win64_entry, win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq,
    ymm_upper_zeroed,
    ymm_volatile_zeroed,
};
use crate::kernel_bytes::UWS_CHACHA20_XOR_AVX2_BYTES;
use crate::simd_exec_aead::{
    lemma_decode_step_add_r32_imm8, lemma_decode_step_addsub_r64_imm32,
    lemma_decode_step_addsub_rsp_imm32, lemma_decode_step_cmp_r64_imm,
    lemma_decode_step_cmp_rax_r64, lemma_decode_step_inc_r64, lemma_decode_step_incdec_r32,
    lemma_decode_step_jcc, lemma_decode_step_jmp, lemma_decode_step_mov_byte_r11_rax_dl,
    lemma_decode_step_movzx_byte_base_rax, lemma_decode_step_test_r64_self,
    lemma_decode_step_xor_dl_rsp_rax_disp, lemma_decode_vex2_bin_rm_rsp, lemma_decode_vex2_bin_rr,
    lemma_decode_vex2_payload, lemma_decode_vex2_shift_imm, lemma_decode_vex2_vmovdqa_rr,
    lemma_decode_vex2_vmovdqu_load_base, lemma_decode_vex2_vmovdqu_load_rsp,
    lemma_decode_vex2_vmovdqu_store_rsp, lemma_decode_vex2_vpshufd_rr,
    lemma_decode_vex3_bin_rm_base, lemma_decode_vex3_bin_rm_rsp, lemma_decode_vex3_bin_rr,
    lemma_decode_vex3_vextracti128_rr, lemma_decode_vex3_vinserti128_rr,
    lemma_decode_vex3_vmovdqu_base, lemma_decode_vex3_vpbroadcastd_mem,
    lemma_decode_vex3_vpbroadcastd_reg, lemma_decode_vex_mov_gpr_to_xmm,
    lemma_decode_vex_mov_mem_to_xmm, lemma_decode_vzeroupper, lemma_mem_bytes_eq_of_outside,
    lemma_mem_eq_outside_write_vec, lemma_mem_range_no_sink_subrange, lemma_modrm_sib_rsp_disp,
    lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff, lemma_read_write_ymm_same,
    lemma_sext_u32_small_eq, lemma_step_simd_bin_imm_rr, lemma_step_simd_bin_rm,
    lemma_step_simd_bin_rr, lemma_step_simd_shift_imm, lemma_step_simd_shuffle_imm_rr,
    lemma_step_vextracti128_rr, lemma_step_vmovd_to_xmm_mem, lemma_step_vmovd_to_xmm_reg,
    lemma_step_vmovdqa_rr, lemma_step_vmovdqu_load, lemma_step_vmovdqu_store,
    lemma_step_vmovq_to_xmm_mem, lemma_step_vmovq_to_xmm_reg, lemma_step_vpbroadcastd_mem,
    lemma_step_vpbroadcastd_reg, lemma_step_vzeroupper, lemma_write_ymm_preserves_other_xmm,
    spec_mem_range_writable_ns, spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_tls::aead::chacha20_poly1305::{
    spec_chacha20_block, spec_chacha20_double_round, spec_chacha20_init,
    spec_chacha20_rounds_from, spec_chacha20_stream_byte, spec_quarter_round,
};
use uws_tls::aead::{spec_read_u32_le, spec_rotl32, spec_u32_add, spec_u32_le_byte, spec_u32_wrapping_add};
use uws_x86_ct::isa::decoder::{
    spec_sext_u32_to_i64, spec_sext_u32_to_u64, spec_sext_u8_to_i64, spec_sext_u8_to_u64,
    spec_vex_bin_op_map1_66,
};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdInst, SimdShiftImmOp, SimdShuffleImmOp, spec_eval_simd_bin,
    spec_eval_simd_bin_imm, spec_eval_simd_shift_imm, spec_eval_simd_shuffle_imm, spec_get_u32_le,
    spec_read_ymm_concrete, spec_u32_byte, spec_write_ymm_concrete, spec_zero_upper_32,
};

pub const CHACHA20_LEN: usize = 3615;

/// Exact instruction count executed by `uws_chacha20_xor_avx2` for input length `len`.
pub open spec fn spec_chacha20_steps(len: nat) -> nat {
    if len == 0 {
        34
    } else {
        let q8 = len / 512;
        let r8 = len % 512;
        let pre8 = if q8 > 0 { 58nat + q8 * 1566 } else { 0nat };
        let q1 = r8 / 64;
        let rem = r8 % 64;
        let loop1 = if r8 == 0 {
            2nat
        } else {
            let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
            2nat + 12nat + q1 * 432 + tail
        };
        31 + pre8 + loop1 + 37 + 19
    }
}

/// Two-range memory framing helper: `m1` agrees with `m0` outside `[a1, a1+n1) ∪ [a2, a2+n2)`.
pub open spec fn spec_mem_eq_outside2(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
) -> bool {
    forall|a: u64|
        !((a1 as int) <= (a as int) && (a as int) < (a1 as int) + (n1 as int))
            && !((a2 as int) <= (a as int) && (a as int) < (a2 as int) + (n2 as int))
            ==> m1[a] == m0[a]
}

// ============================================================================
// ChaCha20 Vector / Word Representation & Byte-Shuffle Rotation Masks
// ============================================================================

/// Encode 4 little-endian `u32` words as a 16-byte `XMM` vector.
pub open spec fn spec_words4_to_xmm(w0: u32, w1: u32, w2: u32, w3: u32) -> Seq<u8> {
    Seq::new(16, |i: int| {
        let w = if i < 4 { w0 } else if i < 8 { w1 } else if i < 12 { w2 } else { w3 };
        spec_u32_byte(w, i % 4)
    })
}

/// Encode 8 little-endian `u32` words as a 32-byte `YMM` vector.
pub open spec fn spec_words8_to_ymm(w: Seq<u32>) -> Seq<u8> {
    Seq::new(32, |i: int| spec_u32_byte(w[i / 4], i % 4))
}

proof fn lemma_xmm_eq_ymm_lo(s: SpecConcreteState, r: u8, v: Seq<u8>)
    requires
        s.ymm.len() == 512,
        r < 16u8,
        v.len() == 32,
        spec_ymm(s, r) == v,
    ensures
        spec_xmm(s, r) == v.subrange(0, 16),
{
    assert forall|i: int| 0 <= i < 16 implies spec_xmm(s, r)[i] == v[i] by {
        assert(spec_ymm(s, r)[i] == s.ymm[r as int * 32 + i]);
    };
    assert(spec_xmm(s, r) =~= v.subrange(0, 16));
}

/// `rotl32(x, 16)` byte-shuffle mask (`[2,3,0,1, 6,7,4,5, 10,11,8,9, 14,15,12,13]`).
pub open spec fn spec_rot16_mask16() -> Seq<u8> {
    Seq::new(16, |i: int| (((i / 4) * 4) + ((i + 2) % 4)) as u8)
}

/// `rotl32(x, 8)` byte-shuffle mask (`[3,0,1,2, 7,4,5,6, 11,8,9,10, 15,12,13,14]`).
pub open spec fn spec_rot8_mask16() -> Seq<u8> {
    Seq::new(16, |i: int| (((i / 4) * 4) + ((i + 3) % 4)) as u8)
}

pub open spec fn spec_rot16_mask32() -> Seq<u8> {
    Seq::new(32, |i: int| spec_rot16_mask16()[i % 16])
}

pub open spec fn spec_rot8_mask32() -> Seq<u8> {
    Seq::new(32, |i: int| spec_rot8_mask16()[i % 16])
}

proof fn lemma_u32_byte_eq_shift(x: u32, i: int)
    requires
        0 <= i < 4,
    ensures
        spec_u32_byte(x, i) == ((x >> (i * 8) as u32) & 0xffu32) as u8,
{
    if i == 0 {
        assert((x & 0xffu32) == ((x >> 0u32) & 0xffu32)) by (bit_vector);
    }
}

proof fn lemma_cc_sext_u8_small_eq(b: u8)
    requires
        b < 128u8,
    ensures
        spec_sext_u8_to_i64(b) == b as i64,
        spec_sext_u8_to_u64(b) == b as u64,
{
    let b64 = b as u64;
    assert((b64 & 0xffu64) == b64 && ((b64 & 0xffu64) & 0x80u64) == 0u64 && (b64 & 0xffff_ffff_ffff_ffffu64) == b64) by (bit_vector)
        requires b64 < 128u64;
}

proof fn lemma_cc_sext_u8_neg_eq(b: u8, delta: i64)
    requires
        b >= 128u8,
        delta == (b as i64) - 256i64,
    ensures
        spec_sext_u8_to_u64(b) == delta as u64,
{
    let b64 = b as u64;
    assert(((b64 & 0xffu64) & 0x80u64) != 0u64
        && (((b64 & 0xffu64) | (!0xffu64)) & 0xffff_ffff_ffff_ffffu64) == delta as u64) by (bit_vector)
        requires b64 >= 128u64, b64 < 256u64, delta == (b64 as i64) - 256i64;
}

proof fn lemma_cc_sext_u32_neg_eq(d: u32, delta: i64)
    requires
        d >= 0x8000_0000u32,
        delta == (d as i64) - 0x1_0000_0000i64,
    ensures
        spec_sext_u32_to_u64(d) == delta as u64,
{
    let d64 = d as u64;
    assert(((d64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64
        && (((d64 & 0xffff_ffffu64) | (!0xffff_ffffu64)) & 0xffff_ffff_ffff_ffffu64) == delta as u64) by (bit_vector)
        requires d64 >= 0x8000_0000u64, d64 <= 0xffff_ffffu64, delta == (d64 as i64) - 0x1_0000_0000i64;
}

proof fn lemma_cc_vex_bits()
    ensures
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(0u8, r, 4u8) == (((r & 7u8) << 3u8) | 4u8),
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(1u8, r, 4u8) == (0x44u8 | ((r & 7u8) << 3u8)),
        forall|r: u8| r < 16u8 ==> spec_modrm_byte(2u8, r, 4u8) == (0x84u8 | ((r & 7u8) << 3u8)),
        forall|d: u8, s: u8| d < 16u8 && s < 16u8 ==> spec_modrm_byte(3u8, d, s) == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8)),
        forall|d: u8, s: u8| d < 16u8 && s < 16u8 ==> spec_modrm_byte(0u8, d, s) == (((d & 7u8) << 3u8) | (s & 7u8)),
        forall|d: u8, s: u8| d < 16u8 && s < 16u8 ==> spec_modrm_byte(1u8, d, s) == (0x40u8 | ((d & 7u8) << 3u8) | (s & 7u8)),
        forall|r: u8| r < 16u8 ==> ((0x01u8 | ((r ^ 0x0fu8) << 3u8)) == (0x79u8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x81u8 | ((r ^ 0x0fu8) << 3u8)) == (0xf9u8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x05u8 | ((r ^ 0x0fu8) << 3u8)) == (0x7du8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x85u8 | ((r ^ 0x0fu8) << 3u8)) == (0xfdu8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0x79u8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0xf9u8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0x7du8 - (r * 8u8) as u8)),
        forall|r: u8| r < 16u8 ==> ((0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0xfdu8 - (r * 8u8) as u8)),
        (0xfau8 | 0x04u8) == 0xfeu8,
        (0x7au8 | 0x04u8) == 0x7eu8,
        (0xfau8 | 0u8) == 0xfau8,
        (0x7au8 | 0u8) == 0x7au8,
        (0xf9u8 | 0u8) == 0xf9u8,
        (0x79u8 | 0u8) == 0x79u8,
        forall|a: u8| a < 8u8 ==> ((0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) == (0xfdu8 - (a * 8u8) as u8)),
        forall|c: u8| c >= 8u8 && c < 16u8 ==> ((0x80u8 | ((c ^ 0x0fu8) << 3u8) | 0x05u8) == (0xbdu8 - ((c - 8u8) * 8u8) as u8)),
        forall|d: u8| d >= 8u8 && d < 16u8 ==> ((0u8 | ((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8)),
        forall|d: u8| d >= 8u8 && d < 16u8 ==> ((((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8)),
        (0x61u8 & 0xffu8) == 0x61u8,
        (0xe1u8 & 0xffu8) == 0xe1u8,
        (0x61u8 & 0xdfu8) == 0x41u8,
        (0xe1u8 & 0xdfu8) == 0xc1u8,
        (0x79u8 | 0x04u8) == 0x7du8,
        (0xf9u8 | 0x04u8) == 0xfdu8,
        (0x81u8 | 0x04u8) == 0x85u8,
        (0x01u8 | 0x04u8) == 0x05u8,
        (0x81u8 | 0u8) == 0x81u8,
        (0x01u8 | 0u8) == 0x01u8,
{
    assert((0xfau8 | 0x04u8) == 0xfeu8 && (0x7au8 | 0x04u8) == 0x7eu8
        && (0xfau8 | 0u8) == 0xfau8 && (0x7au8 | 0u8) == 0x7au8
        && (0xf9u8 | 0u8) == 0xf9u8 && (0x79u8 | 0u8) == 0x79u8
        && (0x61u8 & 0xffu8) == 0x61u8 && (0xe1u8 & 0xffu8) == 0xe1u8
        && (0x61u8 & 0xdfu8) == 0x41u8 && (0xe1u8 & 0xdfu8) == 0xc1u8
        && (0x79u8 | 0x04u8) == 0x7du8 && (0xf9u8 | 0x04u8) == 0xfdu8
        && (0x81u8 | 0x04u8) == 0x85u8 && (0x01u8 | 0x04u8) == 0x05u8
        && (0x81u8 | 0u8) == 0x81u8 && (0x01u8 | 0u8) == 0x01u8) by (bit_vector);
    assert forall|d: u8, s: u8| d < 16u8 && s < 16u8 implies spec_modrm_byte(0u8, d, s) == (((d & 7u8) << 3u8) | (s & 7u8)) by {
        assert(((0u8 % 4u8) * 64u8 + (d % 8u8) * 8u8 + (s % 8u8)) as u8 == (((d & 7u8) << 3u8) | (s & 7u8))) by (bit_vector)
            requires d < 16u8, s < 16u8;
    };
    assert forall|d: u8, s: u8| d < 16u8 && s < 16u8 implies spec_modrm_byte(1u8, d, s) == (0x40u8 | ((d & 7u8) << 3u8) | (s & 7u8)) by {
        assert(((1u8 % 4u8) * 64u8 + (d % 8u8) * 8u8 + (s % 8u8)) as u8 == (0x40u8 | ((d & 7u8) << 3u8) | (s & 7u8))) by (bit_vector)
            requires d < 16u8, s < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(0u8, r, 4u8) == (((r & 7u8) << 3u8) | 4u8) by {
        assert(((0u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (((r & 7u8) << 3u8) | 4u8)) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(1u8, r, 4u8) == (0x44u8 | ((r & 7u8) << 3u8)) by {
        assert(((1u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (0x44u8 | ((r & 7u8) << 3u8))) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies spec_modrm_byte(2u8, r, 4u8) == (0x84u8 | ((r & 7u8) << 3u8)) by {
        assert(((2u8 % 4u8) * 64u8 + (r % 8u8) * 8u8 + (4u8 % 8u8)) as u8 == (0x84u8 | ((r & 7u8) << 3u8))) by (bit_vector)
            requires r < 16u8;
    };
    assert forall|d: u8, s: u8| d < 16u8 && s < 16u8 implies spec_modrm_byte(3u8, d, s) == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8)) by {
        assert(((3u8 % 4u8) * 64u8 + (d % 8u8) * 8u8 + (s % 8u8)) as u8 == (0xc0u8 | ((d & 7u8) << 3u8) | (s & 7u8))) by (bit_vector)
            requires d < 16u8, s < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x01u8 | ((r ^ 0x0fu8) << 3u8)) == (0x79u8 - (r * 8u8) as u8) by {
        assert((0x01u8 | ((r ^ 0x0fu8) << 3u8)) == (0x79u8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x81u8 | ((r ^ 0x0fu8) << 3u8)) == (0xf9u8 - (r * 8u8) as u8) by {
        assert((0x81u8 | ((r ^ 0x0fu8) << 3u8)) == (0xf9u8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x05u8 | ((r ^ 0x0fu8) << 3u8)) == (0x7du8 - (r * 8u8) as u8) by {
        assert((0x05u8 | ((r ^ 0x0fu8) << 3u8)) == (0x7du8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x85u8 | ((r ^ 0x0fu8) << 3u8)) == (0xfdu8 - (r * 8u8) as u8) by {
        assert((0x85u8 | ((r ^ 0x0fu8) << 3u8)) == (0xfdu8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0x79u8 - (r * 8u8) as u8) by {
        assert((0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0x79u8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0xf9u8 - (r * 8u8) as u8) by {
        assert((0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0xf9u8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0x7du8 - (r * 8u8) as u8) by {
        assert((0x01u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0x7du8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|r: u8| r < 16u8 implies (0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0xfdu8 - (r * 8u8) as u8) by {
        assert((0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0x04u8) == (0xfdu8 - (r * 8u8) as u8)) by (bit_vector) requires r < 16u8;
    };
    assert forall|a: u8| a < 8u8 implies (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) == (0xfdu8 - (a * 8u8) as u8) by {
        assert((0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) == (0xfdu8 - (a * 8u8) as u8)) by (bit_vector) requires a < 8u8;
    };
    assert forall|d: u8| d >= 8u8 && d < 16u8 implies (0u8 | ((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8) by {
        assert((0u8 | ((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8)) by (bit_vector) requires d >= 8u8, d < 16u8;
    };
    assert forall|d: u8| d >= 8u8 && d < 16u8 implies (((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8) by {
        assert((((d ^ 0x0fu8) << 3u8) | 0x05u8) == (0x3du8 - ((d - 8u8) * 8u8) as u8)) by (bit_vector) requires d >= 8u8, d < 16u8;
    };
    assert forall|c: u8| c >= 8u8 && c < 16u8 implies (0x80u8 | ((c ^ 0x0fu8) << 3u8) | 0x05u8) == (0xbdu8 - ((c - 8u8) * 8u8) as u8) by {
        assert((0x80u8 | ((c ^ 0x0fu8) << 3u8) | 0x05u8) == (0xbdu8 - ((c - 8u8) * 8u8) as u8)) by (bit_vector) requires c >= 8u8, c < 16u8;
    };
}

/// Exact-byte helper for `0xC5` VEX2 `SimdBin` with `[rsp + disp]` supporting `dst in 0..16`.
proof fn lemma_decode_vex2_bin_rm_rsp_any(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    alu_op: SimdAluOp,
    is_256: bool,
    dst: u8,
    src1: u8,
    disp_kind: u8,
    d32: u32,
)
    requires
        disp_kind <= 2u8,
        0 <= off,
        off + 5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src1 < 16u8,
        spec_vex_bin_op_map1_66(op_byte) == Some(alu_op),
        disp_kind != 1u8 || d32 < 256u32,
        code[off] == 0xc5u8,
        code[off + 1] == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 })
            | ((src1 ^ 0x0fu8) << 3u8)
            | (if is_256 { 0x04u8 } else { 0u8 })),
        code[off + 2] == op_byte,
        code[off + 3] == spec_modrm_byte(disp_kind, dst, 4u8),
        code[off + 4] == 0x24u8,
        disp_kind != 1u8 || code[off + 5] == d32 as u8,
        disp_kind != 2u8 || (
            code[off + 5] == (d32 & 0xffu32) as u8
            && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8
        ),
    ensures
        uws_x86_ct::isa::decoder::spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(SimdInst::SimdBin {
                op: alu_op,
                is_256,
                dst,
                src1,
                src2_is_mem: true,
                src2_reg: 0u8,
                src2_mem: MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: if disp_kind == 0u8 {
                        0i64
                    } else if disp_kind == 1u8 {
                        spec_sext_u8_to_i64(d32 as u8)
                    } else {
                        spec_sext_u32_to_i64(d32)
                    },
                    rip_rel: false,
                },
            }),
            (5 + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as usize,
        )),
{
    let b1 = code[off + 1];
    let vex_r = dst >= 8u8;
    assert(((b1 & 0x80u8) == 0u8) == vex_r
        && (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1
        && ((b1 & 0x04u8) != 0u8) == is_256
        && (b1 & 0x03u8) == 1u8) by (bit_vector)
        requires
            dst < 16u8,
            src1 < 16u8,
            vex_r == (dst >= 8u8),
            b1 == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 })
                | ((src1 ^ 0x0fu8) << 3u8)
                | (if is_256 { 0x04u8 } else { 0u8 }));
    lemma_decode_vex2_payload(code, off, rip, b1, vex_r, src1, is_256, 1u8);
    lemma_modrm_sib_rsp_disp(code, off + 3, vex_r, false, false, dst, disp_kind, d32);
}

proof fn lemma_pack_u32_bytes(w: u32)
    ensures
        ((spec_u32_byte(w, 0) as u32)
            | ((spec_u32_byte(w, 1) as u32) << 8u32)
            | ((spec_u32_byte(w, 2) as u32) << 16u32)
            | ((spec_u32_byte(w, 3) as u32) << 24u32)) == w,
{
    lemma_u32_byte_eq_shift(w, 0);
    lemma_u32_byte_eq_shift(w, 1);
    lemma_u32_byte_eq_shift(w, 2);
    lemma_u32_byte_eq_shift(w, 3);
    let b0 = spec_u32_byte(w, 0);
    let b1 = spec_u32_byte(w, 1);
    let b2 = spec_u32_byte(w, 2);
    let b3 = spec_u32_byte(w, 3);
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == w) by (bit_vector)
        requires
            b0 == ((w >> 0u32) & 0xffu32) as u8,
            b1 == ((w >> 8u32) & 0xffu32) as u8,
            b2 == ((w >> 16u32) & 0xffu32) as u8,
            b3 == ((w >> 24u32) & 0xffu32) as u8;
}

proof fn lemma_read_u32_le_bytes(s: Seq<u8>, off: int)
    requires
        0 <= off && off + 4 <= s.len(),
    ensures
        spec_u32_byte(spec_read_u32_le(s, off), 0) == s[off],
        spec_u32_byte(spec_read_u32_le(s, off), 1) == s[off + 1],
        spec_u32_byte(spec_read_u32_le(s, off), 2) == s[off + 2],
        spec_u32_byte(spec_read_u32_le(s, off), 3) == s[off + 3],
{
    let b0 = s[off];
    let b1 = s[off + 1];
    let b2 = s[off + 2];
    let b3 = s[off + 3];
    let w = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
    assert(spec_read_u32_le(s, off) == w);
    lemma_u32_byte_eq_shift(w, 0);
    lemma_u32_byte_eq_shift(w, 1);
    lemma_u32_byte_eq_shift(w, 2);
    lemma_u32_byte_eq_shift(w, 3);
    assert(((w >> 0u32) & 0xffu32) as u8 == b0
        && ((w >> 8u32) & 0xffu32) as u8 == b1
        && ((w >> 16u32) & 0xffu32) as u8 == b2
        && ((w >> 24u32) & 0xffu32) as u8 == b3) by (bit_vector)
        requires w == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32));
}

proof fn lemma_get_u32_le_bytes4(w0: u32, w1: u32, w2: u32, w3: u32)
    ensures
        spec_get_u32_le(spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)), 0) == w0,
        spec_get_u32_le(spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)), 4) == w1,
        spec_get_u32_le(spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)), 8) == w2,
        spec_get_u32_le(spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)), 12) == w3,
{
    lemma_pack_u32_bytes(w0);
    lemma_pack_u32_bytes(w1);
    lemma_pack_u32_bytes(w2);
    lemma_pack_u32_bytes(w3);
}

proof fn lemma_get_u32_le_bytes8(w: Seq<u32>, lane: int)
    requires
        w.len() == 8,
        0 <= lane < 8,
    ensures
        spec_get_u32_le(spec_words8_to_ymm(w), lane * 4) == w[lane],
{
    lemma_pack_u32_bytes(w[lane]);
}

proof fn lemma_vpshufb_rot16_xmm(w0: u32, w1: u32, w2: u32, w3: u32)
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpshufb,
                spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)),
                spec_pad_zero_32(spec_rot16_mask16()),
            )[i],
        ) == spec_words4_to_xmm(
            spec_rotl32(w0, 16),
            spec_rotl32(w1, 16),
            spec_rotl32(w2, 16),
            spec_rotl32(w3, 16),
        ),
{
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpshufb,
            spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)),
            spec_pad_zero_32(spec_rot16_mask16()),
        )[i],
    );
    assert forall|w: u32|
        spec_u32_byte(spec_rotl32(w, 16), 0) == spec_u32_byte(w, 2)
        && spec_u32_byte(spec_rotl32(w, 16), 1) == spec_u32_byte(w, 3)
        && spec_u32_byte(spec_rotl32(w, 16), 2) == spec_u32_byte(w, 0)
        && spec_u32_byte(spec_rotl32(w, 16), 3) == spec_u32_byte(w, 1) by {
        let rw = spec_rotl32(w, 16);
        assert(rw == ((w << 16u32) | (w >> 16u32)));
        lemma_u32_byte_eq_shift(rw, 0); lemma_u32_byte_eq_shift(rw, 1);
        lemma_u32_byte_eq_shift(rw, 2); lemma_u32_byte_eq_shift(rw, 3);
        lemma_u32_byte_eq_shift(w, 0); lemma_u32_byte_eq_shift(w, 1);
        lemma_u32_byte_eq_shift(w, 2); lemma_u32_byte_eq_shift(w, 3);
        assert(
            (((w << 16u32) | (w >> 16u32)) >> 0u32) & 0xffu32 == (w >> 16u32) & 0xffu32
            && (((w << 16u32) | (w >> 16u32)) >> 8u32) & 0xffu32 == (w >> 24u32) & 0xffu32
            && (((w << 16u32) | (w >> 16u32)) >> 16u32) & 0xffu32 == (w >> 0u32) & 0xffu32
            && (((w << 16u32) | (w >> 16u32)) >> 24u32) & 0xffu32 == (w >> 8u32) & 0xffu32
        ) by (bit_vector);
    };
    assert(out =~= spec_words4_to_xmm(
        spec_rotl32(w0, 16),
        spec_rotl32(w1, 16),
        spec_rotl32(w2, 16),
        spec_rotl32(w3, 16),
    )) by {
        assert forall|i: int| 0 <= i < 16 implies out[i] == spec_words4_to_xmm(
            spec_rotl32(w0, 16),
            spec_rotl32(w1, 16),
            spec_rotl32(w2, 16),
            spec_rotl32(w3, 16),
        )[i] by {
            let m = spec_rot16_mask16()[i];
            assert((m & 0x80u8) == 0u8 && (m & 0x0fu8) == m) by (bit_vector) requires m < 16u8;
        };
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_vpshufb_rot8_xmm(w0: u32, w1: u32, w2: u32, w3: u32)
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpshufb,
                spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)),
                spec_pad_zero_32(spec_rot8_mask16()),
            )[i],
        ) == spec_words4_to_xmm(
            spec_rotl32(w0, 8),
            spec_rotl32(w1, 8),
            spec_rotl32(w2, 8),
            spec_rotl32(w3, 8),
        ),
{
    let out = Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpshufb,
            spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3)),
            spec_pad_zero_32(spec_rot8_mask16()),
        )[i],
    );
    assert forall|w: u32|
        spec_u32_byte(spec_rotl32(w, 8), 0) == spec_u32_byte(w, 3)
        && spec_u32_byte(spec_rotl32(w, 8), 1) == spec_u32_byte(w, 0)
        && spec_u32_byte(spec_rotl32(w, 8), 2) == spec_u32_byte(w, 1)
        && spec_u32_byte(spec_rotl32(w, 8), 3) == spec_u32_byte(w, 2) by {
        let rw = spec_rotl32(w, 8);
        assert(rw == ((w << 8u32) | (w >> 24u32)));
        lemma_u32_byte_eq_shift(rw, 0); lemma_u32_byte_eq_shift(rw, 1);
        lemma_u32_byte_eq_shift(rw, 2); lemma_u32_byte_eq_shift(rw, 3);
        lemma_u32_byte_eq_shift(w, 0); lemma_u32_byte_eq_shift(w, 1);
        lemma_u32_byte_eq_shift(w, 2); lemma_u32_byte_eq_shift(w, 3);
        assert(
            (((w << 8u32) | (w >> 24u32)) >> 0u32) & 0xffu32 == (w >> 24u32) & 0xffu32
            && (((w << 8u32) | (w >> 24u32)) >> 8u32) & 0xffu32 == (w >> 0u32) & 0xffu32
            && (((w << 8u32) | (w >> 24u32)) >> 16u32) & 0xffu32 == (w >> 8u32) & 0xffu32
            && (((w << 8u32) | (w >> 24u32)) >> 24u32) & 0xffu32 == (w >> 16u32) & 0xffu32
        ) by (bit_vector);
    };
    assert(out =~= spec_words4_to_xmm(
        spec_rotl32(w0, 8),
        spec_rotl32(w1, 8),
        spec_rotl32(w2, 8),
        spec_rotl32(w3, 8),
    )) by {
        assert forall|i: int| 0 <= i < 16 implies out[i] == spec_words4_to_xmm(
            spec_rotl32(w0, 8),
            spec_rotl32(w1, 8),
            spec_rotl32(w2, 8),
            spec_rotl32(w3, 8),
        )[i] by {
            let m = spec_rot8_mask16()[i];
            assert((m & 0x80u8) == 0u8 && (m & 0x0fu8) == m) by (bit_vector) requires m < 16u8;
        };
    };
}

proof fn lemma_rotl32_shift_or(w: u32, l: u8, r: u8)
    requires
        (l == 12u8 && r == 20u8) || (l == 7u8 && r == 25u8),
    ensures
        ((w << (l as u32)) | (w >> (r as u32))) == spec_rotl32(w, l as u32),
        ((w >> (r as u32)) | (w << (l as u32))) == spec_rotl32(w, l as u32),
{
    assert(((w << (l as u32)) | (w >> (r as u32))) == ((w << (l as u32)) | (w >> ((32 - l) as u32)))
        && ((w >> (r as u32)) | (w << (l as u32))) == ((w << (l as u32)) | (w >> ((32 - l) as u32))))
        by (bit_vector)
        requires (l == 12u8 && r == 20u8) || (l == 7u8 && r == 25u8);
}

// ============================================================================
// Shared Epilogue (0xdbb..0xe1f), 35-YMM Scrub (0xc7a..0xdbb), and Tail Loop
// ============================================================================

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_save_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= 13,
        cur.regs.len() == 128,
        cur.ymm == s0.ymm,
        s0.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(cur, frame, 1384nat),
        cur.rip == code_base.wrapping_add((if k == 0 { 0x11int } else if k <= 8 { 0x11int + 5 + ((k - 1) as int) * 6 } else { 0x40int + ((k - 8) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, 0, s0, (3 + k) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, frame, 160),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==>
            spec_mem_bytes(cur.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 13) == Some(sf),
        sf.regs == cur.regs,
        sf.ymm == s0.ymm,
        sf.rip == code_base.wrapping_add(0x52u64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, frame, 160),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(sf.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0x11int } else if k <= 8 { 0x11int + 5 + ((k - 1) as int) * 6 } else { 0x40int + ((k - 8) as int) * 9 };
        let disp_kind: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let d32 = (k * 16) as u32;
        let slen: usize = if k == 0 { 5usize } else if k < 8 { 6usize } else { 9usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_writable_subrange(cur, frame, 1384nat, ea, 16);
        lemma_mem_range_no_sink_subrange(cur, frame, 1384nat, ea, 16);
        if disp_kind == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
        }
        lemma_cc_vex_bits();
        assert(code[off] == 0xc5u8
            && code[off + 1] == (if reg >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x7fu8
            && code[off + 3] == spec_modrm_byte(disp_kind, reg, 4u8)
            && code[off + 4] == 0x24u8) by {
            if k == 0 {
                assert(code[0x11] == 0xc5u8 && code[0x12] == 0xfau8 && code[0x13] == 0x7fu8 && code[0x14] == 0x34u8 && code[0x15] == 0x24u8);
            } else if k == 1 {
                assert(code[0x16] == 0xc5u8 && code[0x17] == 0xfau8 && code[0x18] == 0x7fu8 && code[0x19] == 0x7cu8 && code[0x1a] == 0x24u8 && code[0x1b] == 0x10u8);
            } else if k == 2 {
                assert(code[0x1c] == 0xc5u8 && code[0x1d] == 0x7au8 && code[0x1e] == 0x7fu8 && code[0x1f] == 0x44u8 && code[0x20] == 0x24u8 && code[0x21] == 0x20u8);
            } else if k == 3 {
                assert(code[0x22] == 0xc5u8 && code[0x23] == 0x7au8 && code[0x24] == 0x7fu8 && code[0x25] == 0x4cu8 && code[0x26] == 0x24u8 && code[0x27] == 0x30u8);
            } else if k == 4 {
                assert(code[0x28] == 0xc5u8 && code[0x29] == 0x7au8 && code[0x2a] == 0x7fu8 && code[0x2b] == 0x54u8 && code[0x2c] == 0x24u8 && code[0x2d] == 0x40u8);
            } else if k == 5 {
                assert(code[0x2e] == 0xc5u8 && code[0x2f] == 0x7au8 && code[0x30] == 0x7fu8 && code[0x31] == 0x5cu8 && code[0x32] == 0x24u8 && code[0x33] == 0x50u8);
            } else if k == 6 {
                assert(code[0x34] == 0xc5u8 && code[0x35] == 0x7au8 && code[0x36] == 0x7fu8 && code[0x37] == 0x64u8 && code[0x38] == 0x24u8 && code[0x39] == 0x60u8);
            } else if k == 7 {
                assert(code[0x3a] == 0xc5u8 && code[0x3b] == 0x7au8 && code[0x3c] == 0x7fu8 && code[0x3d] == 0x6cu8 && code[0x3e] == 0x24u8 && code[0x3f] == 0x70u8);
            } else if k == 8 {
                assert(code[0x40] == 0xc5u8 && code[0x41] == 0x7au8 && code[0x42] == 0x7fu8 && code[0x43] == 0xb4u8 && code[0x44] == 0x24u8
                    && code[0x45] == 0x80u8 && code[0x46] == 0u8 && code[0x47] == 0u8 && code[0x48] == 0u8);
            } else {
                assert(code[0x49] == 0xc5u8 && code[0x4a] == 0x7au8 && code[0x4b] == 0x7fu8 && code[0x4c] == 0xbcu8 && code[0x4d] == 0x24u8
                    && code[0x4e] == 0x90u8 && code[0x4f] == 0u8 && code[0x50] == 0u8 && code[0x51] == 0u8);
            }
        };
        if disp_kind == 1u8 {
            assert(code[off + 5] == d32 as u8) by {
                if k == 1 { assert(code[0x1b] == 0x10u8); }
                else if k == 2 { assert(code[0x21] == 0x20u8); }
                else if k == 3 { assert(code[0x27] == 0x30u8); }
                else if k == 4 { assert(code[0x2d] == 0x40u8); }
                else if k == 5 { assert(code[0x33] == 0x50u8); }
                else if k == 6 { assert(code[0x39] == 0x60u8); }
                else { assert(code[0x3f] == 0x70u8); }
            };
        } else if disp_kind == 2u8 {
            assert(code[off + 5] == (d32 & 0xffu32) as u8
                && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
                && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
                && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8) by {
                assert((0x80u32 & 0xffu32) as u8 == 0x80u8 && ((0x80u32 >> 8u32) & 0xffu32) as u8 == 0u8
                    && ((0x80u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x80u32 >> 24u32) & 0xffu32) as u8 == 0u8
                    && (0x90u32 & 0xffu32) as u8 == 0x90u8 && ((0x90u32 >> 8u32) & 0xffu32) as u8 == 0u8
                    && ((0x90u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x90u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
                if k == 8 {
                    assert(code[0x45] == 0x80u8 && code[0x46] == 0u8 && code[0x47] == 0u8 && code[0x48] == 0u8);
                } else {
                    assert(code[0x4e] == 0x90u8 && code[0x4f] == 0u8 && code[0x50] == 0u8 && code[0x51] == 0u8);
                }
            };
        }
        assert(frame.wrapping_add(d32 as u64) == ea);
        if disp_kind == 1u8 {
            assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(d32 as u8) == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
        }
        lemma_decode_vex2_vmovdqu_store_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_store(code, code_base, exts[(3 + k) as int], cur, slen, false, REG_RSP, d32 as i64, reg, ea);
        lemma_exec_snoc(code, code_base, exts, 0, s0, cur, nxt, (3 + k) as nat);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 16, frame, 160);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, frame, 160);
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies
            spec_mem_bytes(nxt.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
            if r < reg {
                lemma_mem_bytes_eq_of_outside(cur.mem, nxt.mem, ea, 16, (frame as int + ((r - 6) as int) * 16) as u64, 16);
            } else {
                assert(spec_mem_bytes(nxt.mem, ea, 16) =~= spec_xmm(cur, reg));
                assert(cur.ymm == s0.ymm);
            }
        };
        lemma_cc_save_xmm(code, code_base, exts, s0, nxt, frame, k + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_restore_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= k <= 10,
        exts.len() >= idx + 10,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        cur.rip == code_base.wrapping_add((if k == 0 { 0xdbbint } else if k <= 8 { 0xdbbint + 5 + ((k - 1) as int) * 6 } else { 0xdeaint + ((k - 8) as int) * 9 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, k) == Some(cur),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0xdfcu64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0xdbbint } else if k <= 8 { 0xdbbint + 5 + ((k - 1) as int) * 6 } else { 0xdeaint + ((k - 8) as int) * 9 };
        let disp_kind: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let d32 = (k * 16) as u32;
        let slen: usize = if k == 0 { 5usize } else if k < 8 { 6usize } else { 9usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_readable_subrange(s0, frame, 1392nat, ea, 16);
        if disp_kind == 1u8 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
        }
        lemma_cc_vex_bits();
        assert(code[off] == 0xc5u8
            && code[off + 1] == (if reg >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x6fu8
            && code[off + 3] == spec_modrm_byte(disp_kind, reg, 4u8)
            && code[off + 4] == 0x24u8) by {
            if k == 0 {
                assert(code[0xdbb] == 0xc5u8 && code[0xdbc] == 0xfau8 && code[0xdbd] == 0x6fu8 && code[0xdbe] == 0x34u8 && code[0xdbf] == 0x24u8);
            } else if k == 1 {
                assert(code[0xdc0] == 0xc5u8 && code[0xdc1] == 0xfau8 && code[0xdc2] == 0x6fu8 && code[0xdc3] == 0x7cu8 && code[0xdc4] == 0x24u8 && code[0xdc5] == 0x10u8);
            } else if k == 2 {
                assert(code[0xdc6] == 0xc5u8 && code[0xdc7] == 0x7au8 && code[0xdc8] == 0x6fu8 && code[0xdc9] == 0x44u8 && code[0xdca] == 0x24u8 && code[0xdcb] == 0x20u8);
            } else if k == 3 {
                assert(code[0xdcc] == 0xc5u8 && code[0xdcd] == 0x7au8 && code[0xdce] == 0x6fu8 && code[0xdcf] == 0x4cu8 && code[0xdd0] == 0x24u8 && code[0xdd1] == 0x30u8);
            } else if k == 4 {
                assert(code[0xdd2] == 0xc5u8 && code[0xdd3] == 0x7au8 && code[0xdd4] == 0x6fu8 && code[0xdd5] == 0x54u8 && code[0xdd6] == 0x24u8 && code[0xdd7] == 0x40u8);
            } else if k == 5 {
                assert(code[0xdd8] == 0xc5u8 && code[0xdd9] == 0x7au8 && code[0xdda] == 0x6fu8 && code[0xddb] == 0x5cu8 && code[0xddc] == 0x24u8 && code[0xddd] == 0x50u8);
            } else if k == 6 {
                assert(code[0xdde] == 0xc5u8 && code[0xddf] == 0x7au8 && code[0xde0] == 0x6fu8 && code[0xde1] == 0x64u8 && code[0xde2] == 0x24u8 && code[0xde3] == 0x60u8);
            } else if k == 7 {
                assert(code[0xde4] == 0xc5u8 && code[0xde5] == 0x7au8 && code[0xde6] == 0x6fu8 && code[0xde7] == 0x6cu8 && code[0xde8] == 0x24u8 && code[0xde9] == 0x70u8);
            } else if k == 8 {
                assert(code[0xdea] == 0xc5u8 && code[0xdeb] == 0x7au8 && code[0xdec] == 0x6fu8 && code[0xded] == 0xb4u8 && code[0xdee] == 0x24u8
                    && code[0xdef] == 0x80u8 && code[0xdf0] == 0u8 && code[0xdf1] == 0u8 && code[0xdf2] == 0u8);
            } else {
                assert(code[0xdf3] == 0xc5u8 && code[0xdf4] == 0x7au8 && code[0xdf5] == 0x6fu8 && code[0xdf6] == 0xbcu8 && code[0xdf7] == 0x24u8
                    && code[0xdf8] == 0x90u8 && code[0xdf9] == 0u8 && code[0xdfa] == 0u8 && code[0xdfb] == 0u8);
            }
        };
        if disp_kind == 1u8 {
            assert(code[off + 5] == d32 as u8) by {
                if k == 1 { assert(code[0xdc5] == 0x10u8); }
                else if k == 2 { assert(code[0xdcb] == 0x20u8); }
                else if k == 3 { assert(code[0xdd1] == 0x30u8); }
                else if k == 4 { assert(code[0xdd7] == 0x40u8); }
                else if k == 5 { assert(code[0xddd] == 0x50u8); }
                else if k == 6 { assert(code[0xde3] == 0x60u8); }
                else { assert(code[0xde9] == 0x70u8); }
            };
        } else if disp_kind == 2u8 {
            assert(code[off + 5] == (d32 & 0xffu32) as u8
                && code[off + 6] == ((d32 >> 8u32) & 0xffu32) as u8
                && code[off + 7] == ((d32 >> 16u32) & 0xffu32) as u8
                && code[off + 8] == ((d32 >> 24u32) & 0xffu32) as u8) by {
                assert((0x80u32 & 0xffu32) as u8 == 0x80u8 && ((0x80u32 >> 8u32) & 0xffu32) as u8 == 0u8
                    && ((0x80u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x80u32 >> 24u32) & 0xffu32) as u8 == 0u8
                    && (0x90u32 & 0xffu32) as u8 == 0x90u8 && ((0x90u32 >> 8u32) & 0xffu32) as u8 == 0u8
                    && ((0x90u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x90u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
                if k == 8 {
                    assert(code[0xdef] == 0x80u8 && code[0xdf0] == 0u8 && code[0xdf1] == 0u8 && code[0xdf2] == 0u8);
                } else {
                    assert(code[0xdf8] == 0x90u8 && code[0xdf9] == 0u8 && code[0xdfa] == 0u8 && code[0xdfb] == 0u8);
                }
            };
        }
        assert(frame.wrapping_add(d32 as u64) == ea);
        if disp_kind == 1u8 {
            assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(d32 as u8) == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        } else if disp_kind == 2u8 {
            lemma_sext_u32_small_eq(d32);
        }
        lemma_decode_vex2_vmovdqu_load_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_load(code, code_base, exts[(idx + k) as int], cur, slen, false, reg, REG_RSP, d32 as i64, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, k);
        let ld_v = Seq::new(32, |i: int| if i < (if false { 32int } else { 16int }) { cur.mem[(ea as int + i) as u64] } else { 0u8 });
        assert(ld_v =~= spec_pad_zero_32(spec_mem_bytes(cur.mem, ea, 16)));
        assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, reg, spec_pad_zero_32(spec_mem_bytes(cur.mem, ea, 16))));
        lemma_read_write_xmm_same_128(cur.ymm, reg, spec_mem_bytes(cur.mem, ea, 16));
        assert(spec_xmm(nxt, reg) =~= spec_mem_bytes(s0.mem, ea, 16));
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies spec_xmm(nxt, r) == spec_xmm(s_entry, r) by {
            if r < reg {
                lemma_read_write_ymm_diff(cur.ymm, reg, r, spec_pad_zero_32(spec_mem_bytes(cur.mem, ea, 16)));
            } else {
                assert(spec_xmm(nxt, reg) == spec_xmm(s_entry, reg));
            }
        };
        lemma_cc_restore_xmm(code, code_base, exts, idx, s0, s_entry, nxt, frame, k + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_zero_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    cur: SpecConcreteState,
    j: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= j <= 6,
        exts.len() >= idx + 16,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0xdfcint + (j as int) * 4) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (10 + j) as nat) == Some(cur),
        forall|r: u8| 0 <= r < j as u8 ==> spec_ymm(cur, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0xe14u64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 0 <= r < 6u8 ==> spec_ymm(sf, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 6 - j,
{
    if j == 6 {
        cur
    } else {
        let z32 = spec_pad_zero_32(Seq::new(16, |_i: int| 0u8));
        let ju = j as u8;
        let off = 0xdfcint + (j as int) * 4;
        lemma_cc_vex_bits();
        assert(code[off] == 0xc5u8
            && code[off + 1] == (0x81u8 | ((ju ^ 0x0fu8) << 3u8))
            && code[off + 2] == 0xefu8
            && code[off + 3] == spec_modrm_byte(3u8, ju, ju)) by {
            if j == 0 {
                assert(code[0xdfc] == 0xc5u8 && code[0xdfd] == 0xf9u8 && code[0xdfe] == 0xefu8 && code[0xdff] == 0xc0u8);
            } else if j == 1 {
                assert(code[0xe00] == 0xc5u8 && code[0xe01] == 0xf1u8 && code[0xe02] == 0xefu8 && code[0xe03] == 0xc9u8);
            } else if j == 2 {
                assert(code[0xe04] == 0xc5u8 && code[0xe05] == 0xe9u8 && code[0xe06] == 0xefu8 && code[0xe07] == 0xd2u8);
            } else if j == 3 {
                assert(code[0xe08] == 0xc5u8 && code[0xe09] == 0xe1u8 && code[0xe0a] == 0xefu8 && code[0xe0b] == 0xdbu8);
            } else if j == 4 {
                assert(code[0xe0c] == 0xc5u8 && code[0xe0d] == 0xd9u8 && code[0xe0e] == 0xefu8 && code[0xe0f] == 0xe4u8);
            } else {
                assert(code[0xe10] == 0xc5u8 && code[0xe11] == 0xd1u8 && code[0xe12] == 0xefu8 && code[0xe13] == 0xedu8);
            }
        };
        assert(((0x81u8 | ((ju ^ 0x0fu8) << 3u8)) | 0u8) == (0x81u8 | ((ju ^ 0x0fu8) << 3u8))) by (bit_vector);
        lemma_decode_vex2_bin_rr(code, off, cur.rip, 0xefu8, SimdAluOp::Vpxor, false, ju, ju, ju);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10 + j) as int], cur, 4usize, SimdAluOp::Vpxor, false, ju, ju, ju);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (10 + j) as nat);
        let raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(cur, ju), spec_ymm(cur, ju));
        let zv = spec_zero_upper_32(raw, false);
        assert forall|i: int| 0 <= i < 32 implies zv[i] == 0u8 by {
            if i < 16 {
                let x = spec_ymm(cur, ju)[i];
                assert((x ^ x) == 0u8) by (bit_vector);
            }
        };
        assert(zv =~= z32);
        lemma_read_write_ymm_same(cur.ymm, ju, z32);
        assert forall|r: u8| 0 <= r < 16u8 && r != ju implies spec_ymm(nxt, r) == spec_ymm(cur, r) by {
            lemma_read_write_ymm_diff(cur.ymm, ju, r, z32);
        };
        assert forall|r: u8| 6 <= r < 16u8 implies spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            assert(spec_ymm(nxt, r) == spec_ymm(cur, r));
        };
        lemma_cc_zero_ymm(code, code_base, exts, idx, s0, s_entry, nxt, j + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_scrub35_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s1: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= k <= 35,
        exts.len() >= idx + 36,
        cur.regs == s0.regs,
        cur.ymm == s1.ymm,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(cur, frame, 1384nat),
        cur.rip == code_base.wrapping_add((0xc7eint + (k as int) * 9) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (1 + k) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, (frame + 0xa0) as u64, 0x4c0),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 36) == Some(sf),
        sf.regs == s0.regs,
        sf.ymm == s1.ymm,
        sf.rip == code_base.wrapping_add(0xdb9u64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, (frame + 0xa0) as u64, 0x4c0),
    decreases 35 - k,
{
    if k == 35 {
        cur
    } else {
        let disp: u32 = if k < 16 { (0xa0 + k * 0x20) as u32 } else { (0x300 + (k - 16) * 0x20) as u32 };
        let ea = (frame as int + disp as int) as u64;
        lemma_mem_range_writable_subrange(cur, frame, 1384nat, ea, 32);
        lemma_mem_range_no_sink_subrange(cur, frame, 1384nat, ea, 32);
        lemma_sext_u32_small_eq(disp);
        lemma_cc_vex_bits();
        assert(code[0xc7eint + (k as int) * 9] == 0xc5u8
            && code[0xc7eint + (k as int) * 9 + 1] == 0xfeu8
            && code[0xc7eint + (k as int) * 9 + 2] == 0x7fu8
            && code[0xc7eint + (k as int) * 9 + 3] == 0x84u8
            && code[0xc7eint + (k as int) * 9 + 4] == 0x24u8
            && code[0xc7eint + (k as int) * 9 + 5] == (disp & 0xffu32) as u8
            && code[0xc7eint + (k as int) * 9 + 6] == ((disp >> 8u32) & 0xffu32) as u8
            && code[0xc7eint + (k as int) * 9 + 7] == ((disp >> 16u32) & 0xffu32) as u8
            && code[0xc7eint + (k as int) * 9 + 8] == ((disp >> 24u32) & 0xffu32) as u8) by {
            let lb = (disp & 0xffu32) as u8;
            let hb = ((disp >> 8u32) & 0xffu32) as u8;
            assert(((disp >> 16u32) & 0xffu32) as u8 == 0u8 && ((disp >> 24u32) & 0xffu32) as u8 == 0u8
                && (disp & 0xffu32) as u8 == (disp % 256u32) as u8
                && ((disp >> 8u32) & 0xffu32) as u8 == (disp / 256u32) as u8) by (bit_vector)
                requires disp < 0x1000u32;
            if k < 16 {
                let d_lo = (((0xa0u32 + ((k as u32) * 0x20u32) as u32) as u32) & 0xffu32) as u8;
                let d_hi = ((((0xa0u32 + ((k as u32) * 0x20u32) as u32) as u32) >> 8u32) & 0xffu32) as u8;
                assert(lb == d_lo && hb == d_hi);
                if k == 0 { assert(code[0xc7e] == 0xc5u8 && code[0xc7f] == 0xfeu8 && code[0xc80] == 0x7fu8 && code[0xc81] == 0x84u8 && code[0xc82] == 0x24u8 && code[0xc83] == 0xa0u8 && code[0xc84] == 0x00u8 && code[0xc85] == 0u8 && code[0xc86] == 0u8); }
                else if k == 1 { assert(code[0xc87] == 0xc5u8 && code[0xc88] == 0xfeu8 && code[0xc89] == 0x7fu8 && code[0xc8a] == 0x84u8 && code[0xc8b] == 0x24u8 && code[0xc8c] == 0xc0u8 && code[0xc8d] == 0x00u8 && code[0xc8e] == 0u8 && code[0xc8f] == 0u8); }
                else if k == 2 { assert(code[0xc90] == 0xc5u8 && code[0xc91] == 0xfeu8 && code[0xc92] == 0x7fu8 && code[0xc93] == 0x84u8 && code[0xc94] == 0x24u8 && code[0xc95] == 0xe0u8 && code[0xc96] == 0x00u8 && code[0xc97] == 0u8 && code[0xc98] == 0u8); }
                else if k == 3 { assert(code[0xc99] == 0xc5u8 && code[0xc9a] == 0xfeu8 && code[0xc9b] == 0x7fu8 && code[0xc9c] == 0x84u8 && code[0xc9d] == 0x24u8 && code[0xc9e] == 0x00u8 && code[0xc9f] == 0x01u8 && code[0xca0] == 0u8 && code[0xca1] == 0u8); }
                else if k == 4 { assert(code[0xca2] == 0xc5u8 && code[0xca3] == 0xfeu8 && code[0xca4] == 0x7fu8 && code[0xca5] == 0x84u8 && code[0xca6] == 0x24u8 && code[0xca7] == 0x20u8 && code[0xca8] == 0x01u8 && code[0xca9] == 0u8 && code[0xcaa] == 0u8); }
                else if k == 5 { assert(code[0xcab] == 0xc5u8 && code[0xcac] == 0xfeu8 && code[0xcad] == 0x7fu8 && code[0xcae] == 0x84u8 && code[0xcaf] == 0x24u8 && code[0xcb0] == 0x40u8 && code[0xcb1] == 0x01u8 && code[0xcb2] == 0u8 && code[0xcb3] == 0u8); }
                else if k == 6 { assert(code[0xcb4] == 0xc5u8 && code[0xcb5] == 0xfeu8 && code[0xcb6] == 0x7fu8 && code[0xcb7] == 0x84u8 && code[0xcb8] == 0x24u8 && code[0xcb9] == 0x60u8 && code[0xcba] == 0x01u8 && code[0xcbb] == 0u8 && code[0xcbc] == 0u8); }
                else if k == 7 { assert(code[0xcbd] == 0xc5u8 && code[0xcbe] == 0xfeu8 && code[0xcbf] == 0x7fu8 && code[0xcc0] == 0x84u8 && code[0xcc1] == 0x24u8 && code[0xcc2] == 0x80u8 && code[0xcc3] == 0x01u8 && code[0xcc4] == 0u8 && code[0xcc5] == 0u8); }
                else if k == 8 { assert(code[0xcc6] == 0xc5u8 && code[0xcc7] == 0xfeu8 && code[0xcc8] == 0x7fu8 && code[0xcc9] == 0x84u8 && code[0xcca] == 0x24u8 && code[0xccb] == 0xa0u8 && code[0xccc] == 0x01u8 && code[0xccd] == 0u8 && code[0xcce] == 0u8); }
                else if k == 9 { assert(code[0xccf] == 0xc5u8 && code[0xcd0] == 0xfeu8 && code[0xcd1] == 0x7fu8 && code[0xcd2] == 0x84u8 && code[0xcd3] == 0x24u8 && code[0xcd4] == 0xc0u8 && code[0xcd5] == 0x01u8 && code[0xcd6] == 0u8 && code[0xcd7] == 0u8); }
                else if k == 10 { assert(code[0xcd8] == 0xc5u8 && code[0xcd9] == 0xfeu8 && code[0xcda] == 0x7fu8 && code[0xcdb] == 0x84u8 && code[0xcdc] == 0x24u8 && code[0xcdd] == 0xe0u8 && code[0xcde] == 0x01u8 && code[0xcdf] == 0u8 && code[0xce0] == 0u8); }
                else if k == 11 { assert(code[0xce1] == 0xc5u8 && code[0xce2] == 0xfeu8 && code[0xce3] == 0x7fu8 && code[0xce4] == 0x84u8 && code[0xce5] == 0x24u8 && code[0xce6] == 0x00u8 && code[0xce7] == 0x02u8 && code[0xce8] == 0u8 && code[0xce9] == 0u8); }
                else if k == 12 { assert(code[0xcea] == 0xc5u8 && code[0xceb] == 0xfeu8 && code[0xcec] == 0x7fu8 && code[0xced] == 0x84u8 && code[0xcee] == 0x24u8 && code[0xcef] == 0x20u8 && code[0xcf0] == 0x02u8 && code[0xcf1] == 0u8 && code[0xcf2] == 0u8); }
                else if k == 13 { assert(code[0xcf3] == 0xc5u8 && code[0xcf4] == 0xfeu8 && code[0xcf5] == 0x7fu8 && code[0xcf6] == 0x84u8 && code[0xcf7] == 0x24u8 && code[0xcf8] == 0x40u8 && code[0xcf9] == 0x02u8 && code[0xcfa] == 0u8 && code[0xcfb] == 0u8); }
                else if k == 14 { assert(code[0xcfc] == 0xc5u8 && code[0xcfd] == 0xfeu8 && code[0xcfe] == 0x7fu8 && code[0xcff] == 0x84u8 && code[0xd00] == 0x24u8 && code[0xd01] == 0x60u8 && code[0xd02] == 0x02u8 && code[0xd03] == 0u8 && code[0xd04] == 0u8); }
                else { assert(code[0xd05] == 0xc5u8 && code[0xd06] == 0xfeu8 && code[0xd07] == 0x7fu8 && code[0xd08] == 0x84u8 && code[0xd09] == 0x24u8 && code[0xd0a] == 0x80u8 && code[0xd0b] == 0x02u8 && code[0xd0c] == 0u8 && code[0xd0d] == 0u8); }
            } else {
                if k == 16 { assert(code[0xd0e] == 0xc5u8 && code[0xd0f] == 0xfeu8 && code[0xd10] == 0x7fu8 && code[0xd11] == 0x84u8 && code[0xd12] == 0x24u8 && code[0xd13] == 0x00u8 && code[0xd14] == 0x03u8 && code[0xd15] == 0u8 && code[0xd16] == 0u8); }
                else if k == 17 { assert(code[0xd17] == 0xc5u8 && code[0xd18] == 0xfeu8 && code[0xd19] == 0x7fu8 && code[0xd1a] == 0x84u8 && code[0xd1b] == 0x24u8 && code[0xd1c] == 0x20u8 && code[0xd1d] == 0x03u8 && code[0xd1e] == 0u8 && code[0xd1f] == 0u8); }
                else if k == 18 { assert(code[0xd20] == 0xc5u8 && code[0xd21] == 0xfeu8 && code[0xd22] == 0x7fu8 && code[0xd23] == 0x84u8 && code[0xd24] == 0x24u8 && code[0xd25] == 0x40u8 && code[0xd26] == 0x03u8 && code[0xd27] == 0u8 && code[0xd28] == 0u8); }
                else if k == 19 { assert(code[0xd29] == 0xc5u8 && code[0xd2a] == 0xfeu8 && code[0xd2b] == 0x7fu8 && code[0xd2c] == 0x84u8 && code[0xd2d] == 0x24u8 && code[0xd2e] == 0x60u8 && code[0xd2f] == 0x03u8 && code[0xd30] == 0u8 && code[0xd31] == 0u8); }
                else if k == 20 { assert(code[0xd32] == 0xc5u8 && code[0xd33] == 0xfeu8 && code[0xd34] == 0x7fu8 && code[0xd35] == 0x84u8 && code[0xd36] == 0x24u8 && code[0xd37] == 0x80u8 && code[0xd38] == 0x03u8 && code[0xd39] == 0u8 && code[0xd3a] == 0u8); }
                else if k == 21 { assert(code[0xd3b] == 0xc5u8 && code[0xd3c] == 0xfeu8 && code[0xd3d] == 0x7fu8 && code[0xd3e] == 0x84u8 && code[0xd3f] == 0x24u8 && code[0xd40] == 0xa0u8 && code[0xd41] == 0x03u8 && code[0xd42] == 0u8 && code[0xd43] == 0u8); }
                else if k == 22 { assert(code[0xd44] == 0xc5u8 && code[0xd45] == 0xfeu8 && code[0xd46] == 0x7fu8 && code[0xd47] == 0x84u8 && code[0xd48] == 0x24u8 && code[0xd49] == 0xc0u8 && code[0xd4a] == 0x03u8 && code[0xd4b] == 0u8 && code[0xd4c] == 0u8); }
                else if k == 23 { assert(code[0xd4d] == 0xc5u8 && code[0xd4e] == 0xfeu8 && code[0xd4f] == 0x7fu8 && code[0xd50] == 0x84u8 && code[0xd51] == 0x24u8 && code[0xd52] == 0xe0u8 && code[0xd53] == 0x03u8 && code[0xd54] == 0u8 && code[0xd55] == 0u8); }
                else if k == 24 { assert(code[0xd56] == 0xc5u8 && code[0xd57] == 0xfeu8 && code[0xd58] == 0x7fu8 && code[0xd59] == 0x84u8 && code[0xd5a] == 0x24u8 && code[0xd5b] == 0x00u8 && code[0xd5c] == 0x04u8 && code[0xd5d] == 0u8 && code[0xd5e] == 0u8); }
                else if k == 25 { assert(code[0xd5f] == 0xc5u8 && code[0xd60] == 0xfeu8 && code[0xd61] == 0x7fu8 && code[0xd62] == 0x84u8 && code[0xd63] == 0x24u8 && code[0xd64] == 0x20u8 && code[0xd65] == 0x04u8 && code[0xd66] == 0u8 && code[0xd67] == 0u8); }
                else if k == 26 { assert(code[0xd68] == 0xc5u8 && code[0xd69] == 0xfeu8 && code[0xd6a] == 0x7fu8 && code[0xd6b] == 0x84u8 && code[0xd6c] == 0x24u8 && code[0xd6d] == 0x40u8 && code[0xd6e] == 0x04u8 && code[0xd6f] == 0u8 && code[0xd70] == 0u8); }
                else if k == 27 { assert(code[0xd71] == 0xc5u8 && code[0xd72] == 0xfeu8 && code[0xd73] == 0x7fu8 && code[0xd74] == 0x84u8 && code[0xd75] == 0x24u8 && code[0xd76] == 0x60u8 && code[0xd77] == 0x04u8 && code[0xd78] == 0u8 && code[0xd79] == 0u8); }
                else if k == 28 { assert(code[0xd7a] == 0xc5u8 && code[0xd7b] == 0xfeu8 && code[0xd7c] == 0x7fu8 && code[0xd7d] == 0x84u8 && code[0xd7e] == 0x24u8 && code[0xd7f] == 0x80u8 && code[0xd80] == 0x04u8 && code[0xd81] == 0u8 && code[0xd82] == 0u8); }
                else if k == 29 { assert(code[0xd83] == 0xc5u8 && code[0xd84] == 0xfeu8 && code[0xd85] == 0x7fu8 && code[0xd86] == 0x84u8 && code[0xd87] == 0x24u8 && code[0xd88] == 0xa0u8 && code[0xd89] == 0x04u8 && code[0xd8a] == 0u8 && code[0xd8b] == 0u8); }
                else if k == 30 { assert(code[0xd8c] == 0xc5u8 && code[0xd8d] == 0xfeu8 && code[0xd8e] == 0x7fu8 && code[0xd8f] == 0x84u8 && code[0xd90] == 0x24u8 && code[0xd91] == 0xc0u8 && code[0xd92] == 0x04u8 && code[0xd93] == 0u8 && code[0xd94] == 0u8); }
                else if k == 31 { assert(code[0xd95] == 0xc5u8 && code[0xd96] == 0xfeu8 && code[0xd97] == 0x7fu8 && code[0xd98] == 0x84u8 && code[0xd99] == 0x24u8 && code[0xd9a] == 0xe0u8 && code[0xd9b] == 0x04u8 && code[0xd9c] == 0u8 && code[0xd9d] == 0u8); }
                else if k == 32 { assert(code[0xd9e] == 0xc5u8 && code[0xd9f] == 0xfeu8 && code[0xda0] == 0x7fu8 && code[0xda1] == 0x84u8 && code[0xda2] == 0x24u8 && code[0xda3] == 0x00u8 && code[0xda4] == 0x05u8 && code[0xda5] == 0u8 && code[0xda6] == 0u8); }
                else if k == 33 { assert(code[0xda7] == 0xc5u8 && code[0xda8] == 0xfeu8 && code[0xda9] == 0x7fu8 && code[0xdaa] == 0x84u8 && code[0xdab] == 0x24u8 && code[0xdac] == 0x20u8 && code[0xdad] == 0x05u8 && code[0xdae] == 0u8 && code[0xdaf] == 0u8); }
                else { assert(code[0xdb0] == 0xc5u8 && code[0xdb1] == 0xfeu8 && code[0xdb2] == 0x7fu8 && code[0xdb3] == 0x84u8 && code[0xdb4] == 0x24u8 && code[0xdb5] == 0x40u8 && code[0xdb6] == 0x05u8 && code[0xdb7] == 0u8 && code[0xdb8] == 0u8); }
            }
        };
        assert(frame.wrapping_add(disp as u64) == ea);
        lemma_decode_vex2_vmovdqu_store_rsp(code, 0xc7eint + (k as int) * 9, cur.rip, true, 0u8, 2u8, disp);
        let nxt = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1 + k) as int], cur, 9usize, true, REG_RSP, disp as i64, 0u8, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (1 + k) as nat);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 32, (frame + 0xa0) as u64, 0x4c0);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, (frame + 0xa0) as u64, 0x4c0);
        lemma_cc_scrub35_loop(code, code_base, exts, idx, s0, s1, nxt, frame, k + 1)
    }
}

/// Epilogue (`0xdbb..0xe1f`, `19` instructions): restores `xmm6..xmm15`, zeroes `xmm0..xmm5`,
/// executes `vzeroupper`, `add rsp, 0x568`, `ret`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_epilogue(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 19,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s_entry.regs.len() == 128,
        s_entry.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xdbbu64),
        entry_rsp as nat >= 1384nat,
        entry_rsp as nat + 8 <= u64::MAX as nat + 1,
        spec_reg64(s_entry, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RSP) == (entry_rsp - 1384u64) as u64,
        spec_mem_range_readable(s0, (entry_rsp - 1384u64) as u64, 1392nat),
        spec_read_u64_mem(s0.mem, entry_rsp) == ret_addr,
        forall|r: u8| 6 <= r < 16u8 ==>
            spec_mem_bytes(s0.mem, ((entry_rsp - 1384u64) + ((r - 6) as int) * 16) as u64, 16)
                == spec_xmm(s_entry, r),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s0, r) == spec_reg64(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 19) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.mem == s0.mem,
        spec_perms_eq(s0, sf),
        sf.rip == ret_addr,
        win64_callee_saved_gprs_eq(s_entry, sf),
        win64_callee_saved_xmm_eq(s_entry, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
{
    let frame = (entry_rsp - 1384u64) as u64;
    let s10 = lemma_cc_restore_xmm(code, code_base, exts, idx, s0, s_entry, s0, frame, 0);
    let cur = lemma_cc_zero_ymm(code, code_base, exts, idx, s0, s_entry, s10, 0);
    lemma_decode_vzeroupper(code, 0xe14int, cur.rip);
    let s17 = lemma_step_vzeroupper(code, code_base, exts[(idx + 16) as int], cur);
    lemma_exec_snoc(code, code_base, exts, idx, s0, cur, s17, 16);
    assert((0x568u32 & 0xffu32) as u8 == 0x68u8
        && ((0x568u32 >> 8u32) & 0xffu32) as u8 == 0x05u8
        && ((0x568u32 >> 16u32) & 0xffu32) as u8 == 0u8
        && ((0x568u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s18 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0xe17int, exts[(idx + 17) as int], s17, false, 0x568u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    assert(spec_reg64(s18, REG_RSP) == entry_rsp);
    lemma_decode_ret(code, 0xe1eint, s18.rip);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, entry_rsp, 8);
    let sf = lemma_step_ret(code, code_base, exts[(idx + 18) as int], s18, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, sf, 18);
    assert(ymm_upper_zeroed(sf));
    assert(ymm_volatile_zeroed(sf)) by {
        assert forall|r: int, bi: int| 0 <= r < 6 && 0 <= bi < 32 implies #[trigger] sf.ymm[r * 32 + bi] == 0u8 by {
            assert(spec_ymm(cur, r as u8)[bi] == 0u8);
            assert(spec_ymm(s17, r as u8)[bi] == 0u8);
        };
    };
    assert(win64_callee_saved_xmm_eq(s_entry, sf)) by {
        assert forall|r: int, bi: int| 6 <= r < 16 && 0 <= bi < 16 implies #[trigger] sf.ymm[r * 32 + bi] == s_entry.ymm[r * 32 + bi] by {
            assert(spec_xmm(cur, r as u8)[bi] == spec_xmm(s_entry, r as u8)[bi]);
            assert(spec_xmm(s17, r as u8)[bi] == spec_xmm(cur, r as u8)[bi]);
        };
    };
    assert(win64_callee_saved_gprs_eq(s_entry, sf)) by {
        assert forall|r: u8| r == 3u8 || r == 5u8 || r == 6u8 || r == 7u8 || (12u8 <= r && r <= 15u8)
            implies spec_reg64(sf, r) == spec_reg64(s_entry, r) by {
            assert(spec_reg64(s18, r) == spec_reg64(s17, r));
            assert(spec_reg64(s0, r) == spec_reg64(s_entry, r));
        };
    };
    sf
}

/// 35-YMM stack scrub (`0xc7a..0xdbb`, `37` instructions): scrubs `[frame+0xa0..frame+0x2a0)` and
/// `[frame+0x300..frame+0x560)` while preserving saved `xmm6..xmm15` at `[frame..frame+0xa0)`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_scrub35(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 37,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xc7au64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 37) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xdbbu64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0xa0) as u64, 0x4c0),
        forall|k: int| 0 <= k < 0xa0 ==> #[trigger] s.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64],
{
    lemma_cc_vex_bits();
    assert((0x81u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0x04u8) == 0xfdu8) by (bit_vector);
    assert(code[0xc7a] == 0xc5u8 && code[0xc7b] == 0xfdu8 && code[0xc7c] == 0xefu8 && code[0xc7d] == 0xc0u8);
    lemma_decode_vex2_bin_rr(code, 0xc7aint, s0.rip, 0xefu8, SimdAluOp::Vpxor, true, 0u8, 0u8, 0u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpxor, true, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let cur = lemma_cc_scrub35_loop(code, code_base, exts, idx, s0, s1, s1, frame, 0);
    lemma_decode_xor_rr32(code, 0xdb9int, cur.rip, REG_RAX, REG_RAX);
    let sf = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 36) as int], cur, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(cur.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, cur, sf, 36);
    lemma_read_write_reg64_w32_same(cur.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(sf, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(cur.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    sf
}

/// Tail byte-by-byte XOR loop (`0xc62..0xc7a`, `6 * (rem - i)` instructions).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_tail_byte_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    in_p: u64,
    out_p: u64,
    scratch: u64,
    rem: nat,
    i: nat,
    ks: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        1 <= rem < 64,
        i < rem,
        exts.len() >= idx + 6 * (rem - i),
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xc62u64),
        spec_reg64(s0, REG_RAX) == i as u64,
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R10) == rem as u64,
        spec_reg64(s0, REG_R11) == out_p,
        spec_reg64(s0, REG_RSP) == (scratch as int - 0x320) as u64,
        in_p as nat + rem <= u64::MAX as nat + 1,
        out_p as nat + rem <= u64::MAX as nat + 1,
        scratch as nat + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, in_p, rem),
        spec_mem_range_readable(s0, scratch, 64),
        spec_mem_range_writable(s0, out_p, rem),
        spec_ranges_disjoint(out_p, rem, in_p, rem),
        spec_ranges_disjoint(out_p, rem, scratch, 64),
        ks.len() == 64,
        spec_mem_bytes(s0.mem, scratch, 64) == ks,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (6 * (rem - i)) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(0xc7au64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (out_p as int + i as int) as u64, (rem - i) as nat),
        forall|k: int| 0 <= k < (rem - i) as int ==>
            #[trigger] s.mem[(out_p as int + i as int + k) as u64]
                == (s0.mem[(in_p as int + i as int + k) as u64] ^ ks[i as int + k]),
    decreases rem - i,
{
    let in_ea = (in_p as int + i as int) as u64;
    let sc_ea = (scratch as int + i as int) as u64;
    let out_ea = (out_p as int + i as int) as u64;
    lemma_mem_range_readable_subrange(s0, in_p, rem, in_ea, 1);
    lemma_mem_range_readable_subrange(s0, scratch, 64, sc_ea, 1);
    lemma_mem_range_writable_subrange(s0, out_p, rem, out_ea, 1);
    lemma_cc_vex_bits();
    assert(code[0xc62] == 0x41u8 && code[0xc63] == 0x0fu8 && code[0xc64] == 0xb6u8 && code[0xc65] == 0x14u8 && code[0xc66] == 0x01u8);
    assert(((0u8 << 3u8) | (REG_R9 & 7u8)) == 0x01u8) by (bit_vector);
    assert(in_ea == spec_reg64(s0, REG_R9).wrapping_add(spec_reg64(s0, 0u8)));
    let s1 = lemma_decode_step_movzx_byte_base_rax(code, code_base, 0xc62int, exts[idx as int], s0, REG_RDX, REG_R9, in_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(code[0xc67] == 0x32u8 && code[0xc68] == 0x94u8 && code[0xc69] == 0x04u8
        && code[0xc6a] == 0x20u8 && code[0xc6b] == 0x03u8 && code[0xc6c] == 0u8 && code[0xc6d] == 0u8);
    assert((0x320u32 & 0xffu32) as u8 == 0x20u8 && ((0x320u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x320u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x320u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let iu = i as u64;
    let sc_sub = scratch.wrapping_sub(0x320u64);
    let s0_rsp = spec_reg64(s0, 4u8);
    assert(s0_rsp == (scratch as int - 0x320) as u64);
    assert(s0_rsp == sc_sub) by (bit_vector)
        requires s0_rsp == (scratch as int - 0x320) as u64,
                 sc_sub == scratch.wrapping_sub(0x320u64);
    assert(spec_reg64(s1, 4u8) == sc_sub && spec_reg64(s1, 0u8) == iu && sc_ea == scratch.wrapping_add(iu));
    assert(sc_sub.wrapping_add(iu).wrapping_add(0x320u64) == scratch.wrapping_add(iu)) by (bit_vector)
        requires sc_sub == scratch.wrapping_sub(0x320u64);
    let s2 = lemma_decode_step_xor_dl_rsp_rax_disp(code, code_base, 0xc67int, exts[(idx + 1) as int], s1, 2u8, 0x320u32, sc_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(code[0xc6e] == 0x41u8 && code[0xc6f] == 0x88u8 && code[0xc70] == 0x14u8 && code[0xc71] == 0x03u8);
    assert(out_ea == spec_reg64(s2, 11u8).wrapping_add(spec_reg64(s2, 0u8)));
    let s3 = lemma_decode_step_mov_byte_r11_rax_dl(code, code_base, 0xc6eint, exts[(idx + 2) as int], s2, out_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(code[0xc72] == 0x48u8 && code[0xc73] == 0xffu8 && code[0xc74] == 0xc0u8);
    let s4 = lemma_decode_step_inc_r64(code, code_base, 0xc72int, exts[(idx + 3) as int], s3, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert(code[0xc75] == 0x4cu8 && code[0xc76] == 0x39u8 && code[0xc77] == 0xd0u8);
    let s5 = lemma_decode_step_cmp_rax_r64(code, code_base, 0xc75int, exts[(idx + 4) as int], s4, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    let cont = i + 1 < rem;
    assert(code[0xc78] == 0x72u8 && code[0xc79] == 0xe8u8);
    lemma_cc_sext_u8_neg_eq(0xe8u8, -0x18i64);
    assert((-0x18i64) as u64 == 0xffff_ffff_ffff_ffe8u64) by (bit_vector);
    assert(code_base.wrapping_add(0xc78u64).wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffe8u64) == code_base.wrapping_add(0xc62u64)) by (bit_vector);
    assert((0x70u8 | 2u8) == 0x72u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(uws_x86_ct::isa::model::spec_eval_cond(s5.flags, 2u8) == cont);
    let s6 = lemma_decode_step_jcc(code, code_base, 0xc78int, exts[(idx + 5) as int], s5, 2u8, false, 0xe8u32, 0xc62int, cont);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(s6.mem[out_ea] == (s0.mem[in_ea] ^ ks[i as int])) by {
        let ib = s0.mem[in_ea] as u64;
        let kb = ks[i as int] as u64;
        let m_in = s0.mem[in_ea];
        let k_s = ks[i as int];
        assert(((ib & 0xffu64) ^ kb) as u8 == (m_in ^ k_s)) by (bit_vector)
            requires ib == m_in as u64, kb == k_s as u64;
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX implies spec_reg64(s6, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s2, r) == spec_reg64(s1, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
        assert(spec_reg64(s4, r) == spec_reg64(s3, r));
        assert(spec_reg64(s5, r) == spec_reg64(s4, r));
        assert(spec_reg64(s6, r) == spec_reg64(s5, r));
    };
    assert(spec_reg64(s6, REG_RSP) == spec_reg64(s0, REG_RSP));
    if cont {
        lemma_mem_bytes_eq_of_outside(s0.mem, s6.mem, out_ea, 1, scratch, 64);
        let s_end = lemma_cc_tail_byte_loop(code, code_base, exts, idx + 6, s6, in_p, out_p, scratch, rem, i + 1, ks);
        lemma_exec_seq(code, code_base, exts, idx, s0, s6, s_end, 6, (6 * (rem - i - 1)) as nat);
        lemma_mem_eq_outside_mono(s0.mem, s6.mem, out_ea, 1, out_ea, (rem - i) as nat);
        lemma_mem_eq_outside_mono(s6.mem, s_end.mem, (out_p as int + (i + 1) as int) as u64, (rem - i - 1) as nat, out_ea, (rem - i) as nat);
        lemma_mem_eq_outside_trans(s0.mem, s6.mem, s_end.mem, out_ea, (rem - i) as nat);
        assert forall|k: int| 0 <= k < (rem - i) as int implies
            #[trigger] s_end.mem[(out_p as int + i as int + k) as u64]
                == (s0.mem[(in_p as int + i as int + k) as u64] ^ ks[i as int + k]) by {
            if k == 0 {
                lemma_mem_bytes_eq_of_outside(s6.mem, s_end.mem, (out_p as int + i as int + 1) as u64, (rem - i - 1) as nat, out_ea, 1);
            } else {
                let k1 = k - 1;
                lemma_mem_bytes_eq_of_outside(s0.mem, s6.mem, out_ea, 1, (in_p as int + i as int + k) as u64, 1);
                assert(s_end.mem[(out_p as int + (i + 1) as int + k1) as u64]
                    == (s6.mem[(in_p as int + (i + 1) as int + k1) as u64] ^ ks[(i + 1) as int + k1]));
            }
        };
        s_end
    } else {
        s6
    }
}

/// Complete Verus machine-code functional-equivalence theorem for `uws_chacha20_xor_avx2`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn theorem_uws_chacha20_xor_avx2_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    key_ptr: u64,
    start_ctr: u32,
    nonce_ptr: u64,
    in_ptr: u64,
    len: usize,
    out_ptr: u64,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        (len as nat) <= 0x1000_0000,
        exts.len() >= spec_chacha20_steps(len as nat),
        spec_win64_entry(s0, code_base, ret_addr, 1384nat),
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == key_ptr,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R8) == nonce_ptr,
        spec_reg64(s0, REG_R9) == in_ptr,
        entry_rsp as nat >= 1384nat,
        entry_rsp as nat + 56 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, entry_rsp, 56),
        spec_read_u64_mem(s0.mem, (entry_rsp + 40) as u64) == len as u64,
        spec_read_u64_mem(s0.mem, (entry_rsp + 48) as u64) == out_ptr,
        spec_mem_range_writable_ns(s0, (entry_rsp - 1384u64) as u64, 1384nat),
        spec_mem_range_readable(s0, (entry_rsp - 1384u64) as u64, 1384nat),
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        in_ptr as nat + (len as nat) <= u64::MAX as nat + 1,
        out_ptr as nat + (len as nat) <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, in_ptr, len as nat),
        spec_mem_range_writable_ns(s0, out_ptr, len as nat),
        spec_ranges_disjoint(out_ptr, len as nat, key_ptr, 32),
        spec_ranges_disjoint(out_ptr, len as nat, nonce_ptr, 12),
        spec_ranges_disjoint(out_ptr, len as nat, in_ptr, len as nat),
        spec_ranges_disjoint(out_ptr, len as nat, (entry_rsp - 1384u64) as u64, 1440nat),
        spec_ranges_disjoint((entry_rsp - 1384u64) as u64, 1384nat, key_ptr, 32),
        spec_ranges_disjoint((entry_rsp - 1384u64) as u64, 1384nat, nonce_ptr, 12),
        spec_ranges_disjoint((entry_rsp - 1384u64) as u64, 1384nat, in_ptr, len as nat),
        spec_ranges_disjoint((entry_rsp - 1384u64) as u64, 1384nat, entry_rsp, 56),
    ensures
        spec_exec_n(code, code_base, exts, s0, spec_chacha20_steps(len as nat)) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.rip == ret_addr,
        spec_perms_eq(s0, sf),
        win64_callee_saved_gprs_eq(s0, sf),
        win64_callee_saved_xmm_eq(s0, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, out_ptr, len as nat, (entry_rsp - 1384u64) as u64, 1384nat),
        forall|k: int| 0 <= k < (len as int) ==>
            #[trigger] sf.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64]
                    ^ spec_chacha20_stream_byte(
                        spec_mem_bytes(s0.mem, key_ptr, 32),
                        start_ctr,
                        spec_mem_bytes(s0.mem, nonce_ptr, 12),
                        k,
                    )),
{
    let frame = (entry_rsp - 1384u64) as u64;
    // [0..2] mov r10, [rsp+0x28]; mov r11, [rsp+0x30]
    lemma_decode_mov_rm64_rsp_disp(code, 0x00int, s0.rip, REG_R10, 0x28i8, true);
    lemma_mem_range_readable_subrange(s0, entry_rsp, 56, (entry_rsp + 40) as u64, 8);
    let s1 = lemma_step_mov_rm64(code, code_base, exts[0], s0, 5usize, REG_R10, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, (entry_rsp + 40) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s0, s1, 0);
    lemma_decode_mov_rm64_rsp_disp(code, 0x05int, s1.rip, REG_R11, 0x30i8, true);
    lemma_mem_range_readable_subrange(s1, entry_rsp, 56, (entry_rsp + 48) as u64, 8);
    let s2 = lemma_step_mov_rm64(code, code_base, exts[1], s1, 5usize, REG_R11, MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }, (entry_rsp + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);
    // [2] sub rsp, 0x568
    assert(code[0x0a] == 0x48u8 && code[0x0b] == 0x81u8 && code[0x0c] == 0xecu8
        && code[0x0d] == 0x68u8 && code[0x0e] == 0x05u8 && code[0x0f] == 0u8 && code[0x10] == 0u8);
    assert((0x568u32 & 0xffu32) as u8 == 0x68u8 && ((0x568u32 >> 8u32) & 0xffu32) as u8 == 0x05u8
        && ((0x568u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x568u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let s3 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x0aint, exts[2], s2, true, 0x568u32);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s2, s3, 2);
    // [3..13] save xmm6..xmm15
    let cur = lemma_cc_save_xmm(code, code_base, exts, s0, s3, frame, 0);
    // [13..15] test r10, r10; jz 0xdbb
    assert(code[0x52] == 0x4du8 && code[0x53] == 0x85u8 && code[0x54] == 0xd2u8);
    let s14 = lemma_decode_step_test_r64_self(code, code_base, 0x52int, exts[13], cur, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 0, s0, cur, s14, 13);
    assert(code[0x55] == 0x0fu8 && code[0x56] == 0x84u8 && code[0x57] == 0x60u8 && code[0x58] == 0x0du8 && code[0x59] == 0u8 && code[0x5a] == 0u8);
    assert((0xd60u32 & 0xffu32) as u8 == 0x60u8 && ((0xd60u32 >> 8u32) & 0xffu32) as u8 == 0x0du8
        && ((0xd60u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xd60u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0xd60u32);
    assert(code_base.wrapping_add(0x55u64).wrapping_add(6u64).wrapping_add(0xd60u64) == code_base.wrapping_add(0xdbbu64)) by (bit_vector);
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(uws_x86_ct::isa::model::spec_eval_cond(s14.flags, 4u8) == (len == 0)) by {
        let lu = len as u64;
        assert((lu & lu) == lu) by (bit_vector);
    };
    let s15 = lemma_decode_step_jcc(code, code_base, 0x55int, exts[14], s14, 4u8, true, 0xd60u32, 0xdbbint, len == 0);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s14, s15, 14);
    lemma_mem_eq_outside_mono(s0.mem, s15.mem, frame, 160, frame, 1384nat);
    if len == 0 {
        let sf = lemma_cc_epilogue(code, code_base, exts, 15, s15, s0, entry_rsp, ret_addr);
        lemma_exec_seq(code, code_base, exts, 0, s0, s15, sf, 15, 19);
        return sf;
    }
    // Delegate body (rot masks + optional loop8 + loop1/tail + scrub35) and epilogue.
    let s_body = lemma_cc_body(code, code_base, exts, 15, s15, s0, key_ptr, start_ctr, nonce_ptr, in_ptr, len as nat, out_ptr, frame);
    let body_steps = (spec_chacha20_steps(len as nat) - 34) as nat;
    lemma_exec_seq(code, code_base, exts, 0, s0, s15, s_body, 15, body_steps);
    assert forall|r: u8| 6 <= r < 16u8 implies
        spec_mem_bytes(s_body.mem, ((entry_rsp - 1384u64) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
        assert forall|bi: int| 0 <= bi < 16 implies
            #[trigger] s_body.mem[((entry_rsp - 1384u64) + ((r - 6) as int) * 16 + bi) as u64]
                == s15.mem[((entry_rsp - 1384u64) + ((r - 6) as int) * 16 + bi) as u64] by {
            let k = ((r - 6) as int) * 16 + bi;
            assert(0 <= k < 160);
            assert(s_body.mem[(frame + k) as u64] == s15.mem[(frame + k) as u64]);
        };
        assert(spec_mem_bytes(s_body.mem, ((entry_rsp - 1384u64) + ((r - 6) as int) * 16) as u64, 16)
            =~= spec_mem_bytes(s15.mem, ((entry_rsp - 1384u64) + ((r - 6) as int) * 16) as u64, 16));
    };
    let sf = lemma_cc_epilogue(code, code_base, exts, 15 + body_steps, s_body, s0, entry_rsp, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_body, sf, 15 + body_steps, 19);
    assert(sf.mem == s_body.mem);
    lemma_mem_bytes_eq_of_outside(s0.mem, s15.mem, frame, 160, key_ptr, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, s15.mem, frame, 160, nonce_ptr, 12);
    lemma_mem_bytes_eq_of_outside(s0.mem, s15.mem, frame, 160, in_ptr, len as nat);
    assert forall|k: int| 0 <= k < len as int implies
        #[trigger] sf.mem[(out_ptr as int + k) as u64]
            == (s0.mem[(in_ptr as int + k) as u64]
                ^ spec_chacha20_stream_byte(
                    spec_mem_bytes(s0.mem, key_ptr, 32),
                    start_ctr,
                    spec_mem_bytes(s0.mem, nonce_ptr, 12),
                    k,
                )) by {
        assert(s15.mem[(in_ptr as int + k) as u64] == s0.mem[(in_ptr as int + k) as u64]);
        assert(s_body.mem[(out_ptr as int + k) as u64]
            == (s15.mem[(in_ptr as int + k) as u64]
                ^ spec_chacha20_stream_byte(
                    spec_mem_bytes(s15.mem, key_ptr, 32),
                    start_ctr,
                    spec_mem_bytes(s15.mem, nonce_ptr, 12),
                    k,
                )));
    };
    sf
}

// ============================================================================
// Lane-wise YMM/XMM Vector Arithmetic Helpers for ChaCha20
// ============================================================================

proof fn lemma_vpaddd_4(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32)
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpaddd,
                spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)),
                spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)),
            )[i],
        ) == spec_words4_to_xmm(a0.wrapping_add(b0), a1.wrapping_add(b1), a2.wrapping_add(b2), a3.wrapping_add(b3)),
{
    lemma_get_u32_le_bytes4(a0, a1, a2, a3);
    lemma_get_u32_le_bytes4(b0, b1, b2, b3);
    assert(Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpaddd,
            spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)),
            spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)),
        )[i],
    ) =~= spec_words4_to_xmm(a0.wrapping_add(b0), a1.wrapping_add(b1), a2.wrapping_add(b2), a3.wrapping_add(b3)));
}

proof fn lemma_vpxor_4(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32)
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpxor,
                spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)),
                spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)),
            )[i],
        ) == spec_words4_to_xmm(a0 ^ b0, a1 ^ b1, a2 ^ b2, a3 ^ b3),
{
    assert forall|a: u32, b: u32, k: int| 0 <= k < 4 implies
        (spec_u32_byte(a, k) ^ spec_u32_byte(b, k)) == spec_u32_byte(a ^ b, k) by {
        lemma_u32_byte_eq_shift(a, k);
        lemma_u32_byte_eq_shift(b, k);
        lemma_u32_byte_eq_shift(a ^ b, k);
        assert(
            ((a >> 0u32) & 0xffu32) as u8 ^ ((b >> 0u32) & 0xffu32) as u8 == (((a ^ b) >> 0u32) & 0xffu32) as u8
            && (((a >> 8u32) & 0xffu32) as u8 ^ ((b >> 8u32) & 0xffu32) as u8) == (((a ^ b) >> 8u32) & 0xffu32) as u8
            && (((a >> 16u32) & 0xffu32) as u8 ^ ((b >> 16u32) & 0xffu32) as u8) == (((a ^ b) >> 16u32) & 0xffu32) as u8
            && (((a >> 24u32) & 0xffu32) as u8 ^ ((b >> 24u32) & 0xffu32) as u8) == (((a ^ b) >> 24u32) & 0xffu32) as u8
        ) by (bit_vector);
    };
    assert(Seq::new(
        16,
        |i: int| spec_eval_simd_bin(
            SimdAluOp::Vpxor,
            spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)),
            spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)),
        )[i],
    ) =~= spec_words4_to_xmm(a0 ^ b0, a1 ^ b1, a2 ^ b2, a3 ^ b3));
}

proof fn lemma_vpshufd_4(v: Seq<u8>, w0: u32, w1: u32, w2: u32, w3: u32, imm: u8)
    requires
        v.len() == 32,
        v.subrange(0, 16) == spec_words4_to_xmm(w0, w1, w2, w3),
        imm == 0x39u8 || imm == 0x4eu8 || imm == 0x93u8,
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_shuffle_imm(
                SimdShuffleImmOp::Vpshufd,
                v,
                imm,
            )[i],
        ) == (if imm == 0x39u8 {
            spec_words4_to_xmm(w1, w2, w3, w0)
        } else if imm == 0x4eu8 {
            spec_words4_to_xmm(w2, w3, w0, w1)
        } else {
            spec_words4_to_xmm(w3, w0, w1, w2)
        }),
{
    assert(((0x39u8 >> 0u8) & 3u8) == 1u8 && ((0x39u8 >> 2u8) & 3u8) == 2u8 && ((0x39u8 >> 4u8) & 3u8) == 3u8 && ((0x39u8 >> 6u8) & 3u8) == 0u8
        && ((0x4eu8 >> 0u8) & 3u8) == 2u8 && ((0x4eu8 >> 2u8) & 3u8) == 3u8 && ((0x4eu8 >> 4u8) & 3u8) == 0u8 && ((0x4eu8 >> 6u8) & 3u8) == 1u8
        && ((0x93u8 >> 0u8) & 3u8) == 3u8 && ((0x93u8 >> 2u8) & 3u8) == 0u8 && ((0x93u8 >> 4u8) & 3u8) == 1u8 && ((0x93u8 >> 6u8) & 3u8) == 2u8)
        by (bit_vector);
    assert forall|i: int| 0 <= i < 16 implies v[i] == spec_words4_to_xmm(w0, w1, w2, w3)[i] by {
        assert(v.subrange(0, 16)[i] == v[i]);
    };
    assert(Seq::new(
        16,
        |i: int| spec_eval_simd_shuffle_imm(
            SimdShuffleImmOp::Vpshufd,
            v,
            imm,
        )[i],
    ) =~= (if imm == 0x39u8 {
        spec_words4_to_xmm(w1, w2, w3, w0)
    } else if imm == 0x4eu8 {
        spec_words4_to_xmm(w2, w3, w0, w1)
    } else {
        spec_words4_to_xmm(w3, w0, w1, w2)
    }));
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_vpaddd_8(a: Seq<u32>, b: Seq<u32>)
    requires
        a.len() == 8 && b.len() == 8,
    ensures
        spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_words8_to_ymm(a), spec_words8_to_ymm(b))
            == spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(a[l], b[l]))),
{
    let lhs = spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_words8_to_ymm(a), spec_words8_to_ymm(b));
    let rhs = spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(a[l], b[l])));
    assert forall|i: int| 0 <= i < 32 implies lhs[i] == rhs[i] by {
        let l = i / 4;
        let off = l * 4;
        lemma_get_u32_le_bytes8(a, l);
        lemma_get_u32_le_bytes8(b, l);
        assert((i / 4) * 4 == off);
    };
    assert(lhs =~= rhs);
}

proof fn lemma_vpxor_8(a: Seq<u32>, b: Seq<u32>)
    requires
        a.len() == 8 && b.len() == 8,
    ensures
        spec_eval_simd_bin(SimdAluOp::Vpxor, spec_words8_to_ymm(a), spec_words8_to_ymm(b))
            == spec_words8_to_ymm(Seq::new(8, |l: int| a[l] ^ b[l])),
{
    assert forall|x: u32, y: u32, k: int| 0 <= k < 4 implies
        (spec_u32_byte(x, k) ^ spec_u32_byte(y, k)) == spec_u32_byte(x ^ y, k) by {
        lemma_u32_byte_eq_shift(x, k);
        lemma_u32_byte_eq_shift(y, k);
        lemma_u32_byte_eq_shift(x ^ y, k);
        assert(
            ((x >> 0u32) & 0xffu32) as u8 ^ ((y >> 0u32) & 0xffu32) as u8 == (((x ^ y) >> 0u32) & 0xffu32) as u8
            && (((x >> 8u32) & 0xffu32) as u8 ^ ((y >> 8u32) & 0xffu32) as u8) == (((x ^ y) >> 8u32) & 0xffu32) as u8
            && (((x >> 16u32) & 0xffu32) as u8 ^ ((y >> 16u32) & 0xffu32) as u8) == (((x ^ y) >> 16u32) & 0xffu32) as u8
            && (((x >> 24u32) & 0xffu32) as u8 ^ ((y >> 24u32) & 0xffu32) as u8) == (((x ^ y) >> 24u32) & 0xffu32) as u8
        ) by (bit_vector);
    };
    assert(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_words8_to_ymm(a), spec_words8_to_ymm(b))
        =~= spec_words8_to_ymm(Seq::new(8, |l: int| a[l] ^ b[l])));
}

proof fn lemma_vpshufb_rot_8(w: Seq<u32>, is_16: bool)
    requires
        w.len() == 8,
    ensures
        spec_eval_simd_bin(
            SimdAluOp::Vpshufb,
            spec_words8_to_ymm(w),
            if is_16 { spec_rot16_mask32() } else { spec_rot8_mask32() },
        ) == spec_words8_to_ymm(Seq::new(8, |l: int| spec_rotl32(w[l], if is_16 { 16 } else { 8 }))),
{
    assert forall|x: u32|
        spec_u32_byte(spec_rotl32(x, 16), 0) == spec_u32_byte(x, 2)
        && spec_u32_byte(spec_rotl32(x, 16), 1) == spec_u32_byte(x, 3)
        && spec_u32_byte(spec_rotl32(x, 16), 2) == spec_u32_byte(x, 0)
        && spec_u32_byte(spec_rotl32(x, 16), 3) == spec_u32_byte(x, 1)
        && spec_u32_byte(spec_rotl32(x, 8), 0) == spec_u32_byte(x, 3)
        && spec_u32_byte(spec_rotl32(x, 8), 1) == spec_u32_byte(x, 0)
        && spec_u32_byte(spec_rotl32(x, 8), 2) == spec_u32_byte(x, 1)
        && spec_u32_byte(spec_rotl32(x, 8), 3) == spec_u32_byte(x, 2) by {
        let r16 = spec_rotl32(x, 16); let r8 = spec_rotl32(x, 8);
        assert(r16 == ((x << 16u32) | (x >> 16u32)));
        assert(r8 == ((x << 8u32) | (x >> 24u32)));
        lemma_u32_byte_eq_shift(r16, 0); lemma_u32_byte_eq_shift(r16, 1);
        lemma_u32_byte_eq_shift(r16, 2); lemma_u32_byte_eq_shift(r16, 3);
        lemma_u32_byte_eq_shift(r8, 0); lemma_u32_byte_eq_shift(r8, 1);
        lemma_u32_byte_eq_shift(r8, 2); lemma_u32_byte_eq_shift(r8, 3);
        lemma_u32_byte_eq_shift(x, 0); lemma_u32_byte_eq_shift(x, 1);
        lemma_u32_byte_eq_shift(x, 2); lemma_u32_byte_eq_shift(x, 3);
        assert(
            (((x << 16u32) | (x >> 16u32)) >> 0u32) & 0xffu32 == (x >> 16u32) & 0xffu32
            && (((x << 16u32) | (x >> 16u32)) >> 8u32) & 0xffu32 == (x >> 24u32) & 0xffu32
            && (((x << 16u32) | (x >> 16u32)) >> 16u32) & 0xffu32 == (x >> 0u32) & 0xffu32
            && (((x << 16u32) | (x >> 16u32)) >> 24u32) & 0xffu32 == (x >> 8u32) & 0xffu32
            && (((x << 8u32) | (x >> 24u32)) >> 0u32) & 0xffu32 == (x >> 24u32) & 0xffu32
            && (((x << 8u32) | (x >> 24u32)) >> 8u32) & 0xffu32 == (x >> 0u32) & 0xffu32
            && (((x << 8u32) | (x >> 24u32)) >> 16u32) & 0xffu32 == (x >> 8u32) & 0xffu32
            && (((x << 8u32) | (x >> 24u32)) >> 24u32) & 0xffu32 == (x >> 16u32) & 0xffu32
        ) by (bit_vector);
    };
    let mask = if is_16 { spec_rot16_mask32() } else { spec_rot8_mask32() };
    assert(spec_eval_simd_bin(
        SimdAluOp::Vpshufb,
        spec_words8_to_ymm(w),
        mask,
    ) =~= spec_words8_to_ymm(Seq::new(8, |l: int| spec_rotl32(w[l], if is_16 { 16 } else { 8 })))) by {
        assert forall|i: int| 0 <= i < 32 implies
            spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_words8_to_ymm(w), mask)[i]
                == spec_words8_to_ymm(Seq::new(8, |l: int| spec_rotl32(w[l], if is_16 { 16 } else { 8 })))[i] by {
            let m = mask[i];
            assert((m & 0x80u8) == 0u8 && (m & 0x0fu8) == m) by (bit_vector) requires m < 16u8;
        };
    };
}

proof fn lemma_u32_byte_or_rotl_helper(x: u32, lu: u32, ru: u32, bi: int)
    requires
        lu < 32u32,
        ru < 32u32,
        0 <= bi < 4,
    ensures
        (spec_u32_byte(x << lu, bi) | spec_u32_byte(x >> ru, bi)) == spec_u32_byte((x << lu) | (x >> ru), bi),
        (spec_u32_byte(x >> ru, bi) | spec_u32_byte(x << lu, bi)) == spec_u32_byte((x << lu) | (x >> ru), bi),
{
    let a = x << lu;
    let b = x >> ru;
    let c = a | b;
    lemma_u32_byte_eq_shift(a, bi);
    lemma_u32_byte_eq_shift(b, bi);
    lemma_u32_byte_eq_shift(c, bi);
    let sh = (bi * 8) as u32;
    assert((((a >> sh) & 0xffu32) as u8 | ((b >> sh) & 0xffu32) as u8) == ((c >> sh) & 0xffu32) as u8
        && (((b >> sh) & 0xffu32) as u8 | ((a >> sh) & 0xffu32) as u8) == ((c >> sh) & 0xffu32) as u8) by (bit_vector)
        requires c == a | b, sh == 0u32 || sh == 8u32 || sh == 16u32 || sh == 24u32;
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_rotl_seq_8(w: Seq<u32>, l: u8, r: u8)
    requires
        w.len() == 8,
        (l == 12u8 && r == 20u8) || (l == 7u8 && r == 25u8),
    ensures
        ({
            let sl = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(w), l);
            let sr = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, spec_words8_to_ymm(w), r);
            spec_eval_simd_bin(SimdAluOp::Vpor, sl, sr) == spec_words8_to_ymm(Seq::new(8, |k: int| spec_rotl32(w[k], l as u32)))
                && spec_eval_simd_bin(SimdAluOp::Vpor, sr, sl) == spec_words8_to_ymm(Seq::new(8, |k: int| spec_rotl32(w[k], l as u32)))
        }),
{
    let sl = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(w), l);
    let sr = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, spec_words8_to_ymm(w), r);
    let rhs = spec_words8_to_ymm(Seq::new(8, |k: int| spec_rotl32(w[k], l as u32)));
    assert forall|i: int| 0 <= i < 32 implies
        spec_eval_simd_bin(SimdAluOp::Vpor, sl, sr)[i] == rhs[i]
        && spec_eval_simd_bin(SimdAluOp::Vpor, sr, sl)[i] == rhs[i] by {
        let k = i / 4;
        let bi = i % 4;
        lemma_get_u32_le_bytes8(w, k);
        lemma_rotl32_shift_or(w[k], l, r);
        lemma_u32_byte_or_rotl_helper(w[k], l as u32, r as u32, bi);
    };
    assert(spec_eval_simd_bin(SimdAluOp::Vpor, sl, sr) =~= rhs);
    assert(spec_eval_simd_bin(SimdAluOp::Vpor, sr, sl) =~= rhs);
}

proof fn lemma_rotl_seq_4(w0: u32, w1: u32, w2: u32, w3: u32, l: u8, r: u8)
    requires
        (l == 12u8 && r == 20u8) || (l == 7u8 && r == 25u8),
    ensures
        ({
            let v = spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3));
            let sl = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, v, l);
            let sr = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, v, r);
            Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpor, sl, sr)[i])
                == spec_words4_to_xmm(
                    spec_rotl32(w0, l as u32),
                    spec_rotl32(w1, l as u32),
                    spec_rotl32(w2, l as u32),
                    spec_rotl32(w3, l as u32),
                )
        }),
{
    let v = spec_pad_zero_32(spec_words4_to_xmm(w0, w1, w2, w3));
    let sl = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, v, l);
    let sr = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, v, r);
    lemma_get_u32_le_bytes4(w0, w1, w2, w3);
    assert forall|x: u32, bi: int| 0 <= bi < 4 implies
        (spec_u32_byte(x << (l as u32), bi) | spec_u32_byte(x >> (r as u32), bi))
            == #[trigger] spec_u32_byte(spec_rotl32(x, l as u32), bi) by {
        lemma_rotl32_shift_or(x, l, r);
        let lu = l as u32; let ru = r as u32;
        let rx = spec_rotl32(x, lu);
        assert(rx == ((x << lu) | (x >> ru)));
        lemma_u32_byte_eq_shift(x << lu, bi);
        lemma_u32_byte_eq_shift(x >> ru, bi);
        lemma_u32_byte_eq_shift(rx, bi);
        assert(
            (((((x << lu) >> 0u32) & 0xffu32) as u8) | ((((x >> ru) >> 0u32) & 0xffu32) as u8)) == ((((x << lu) | (x >> ru)) >> 0u32) & 0xffu32) as u8
            && (((((x << lu) >> 8u32) & 0xffu32) as u8) | ((((x >> ru) >> 8u32) & 0xffu32) as u8)) == ((((x << lu) | (x >> ru)) >> 8u32) & 0xffu32) as u8
            && (((((x << lu) >> 16u32) & 0xffu32) as u8) | ((((x >> ru) >> 16u32) & 0xffu32) as u8)) == ((((x << lu) | (x >> ru)) >> 16u32) & 0xffu32) as u8
            && (((((x << lu) >> 24u32) & 0xffu32) as u8) | ((((x >> ru) >> 24u32) & 0xffu32) as u8)) == ((((x << lu) | (x >> ru)) >> 24u32) & 0xffu32) as u8
        ) by (bit_vector)
            requires lu < 32u32, ru < 32u32;
    };
    assert(Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpor, sl, sr)[i])
        =~= spec_words4_to_xmm(
            spec_rotl32(w0, l as u32),
            spec_rotl32(w1, l as u32),
            spec_rotl32(w2, l as u32),
            spec_rotl32(w3, l as u32),
        ));
}

/// Apply one ChaCha20 quarter-round across all 8 vertical lanes (indices `a, b, c, d`).
pub open spec fn spec_qr8_step(st: Seq<Seq<u32>>, a: int, b: int, c: int, d: int) -> Seq<Seq<u32>> {
    let sa = st[a];
    let sb = st[b];
    let sc = st[c];
    let sd = st[d];
    let a1 = Seq::new(8, |l: int| spec_u32_add(sa[l], sb[l]));
    let d1 = Seq::new(8, |l: int| spec_rotl32(sd[l] ^ a1[l], 16));
    let c1 = Seq::new(8, |l: int| spec_u32_add(sc[l], d1[l]));
    let b1 = Seq::new(8, |l: int| spec_rotl32(sb[l] ^ c1[l], 12));
    let a2 = Seq::new(8, |l: int| spec_u32_add(a1[l], b1[l]));
    let d2 = Seq::new(8, |l: int| spec_rotl32(d1[l] ^ a2[l], 8));
    let c2 = Seq::new(8, |l: int| spec_u32_add(c1[l], d2[l]));
    let b2 = Seq::new(8, |l: int| spec_rotl32(b1[l] ^ c2[l], 7));
    st.update(a, a2).update(b, b2).update(c, c2).update(d, d2)
}

/// One double round across 8 vertical lanes (4 column QRs + 4 diagonal QRs).
pub open spec fn spec_dr8_step(st: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    let s1 = spec_qr8_step(st, 0, 4, 8, 12);
    let s2 = spec_qr8_step(s1, 1, 5, 9, 13);
    let s3 = spec_qr8_step(s2, 2, 6, 10, 14);
    let s4 = spec_qr8_step(s3, 3, 7, 11, 15);
    let s5 = spec_qr8_step(s4, 0, 5, 10, 15);
    let s6 = spec_qr8_step(s5, 1, 6, 11, 12);
    let s7 = spec_qr8_step(s6, 2, 7, 8, 13);
    spec_qr8_step(s7, 3, 4, 9, 14)
}

proof fn lemma_qr8_matches_spec_lane(st: Seq<Seq<u32>>, a: int, b: int, c: int, d: int, l: int)
    requires
        st.len() == 16,
        forall|i: int| 0 <= i < 16 ==> (#[trigger] st[i]).len() == 8,
        0 <= a < 16 && 0 <= b < 16 && 0 <= c < 16 && 0 <= d < 16,
        a != b && a != c && a != d && b != c && b != d && c != d,
        0 <= l < 8,
    ensures
        ({
            let nxt = spec_qr8_step(st, a, b, c, d);
            let lane_in = Seq::new(16, |i: int| st[i][l]);
            let lane_out = Seq::new(16, |i: int| nxt[i][l]);
            lane_out == spec_quarter_round(lane_in, a, b, c, d)
        }),
{
    let nxt = spec_qr8_step(st, a, b, c, d);
    let lane_in = Seq::new(16, |i: int| st[i][l]);
    let lane_out = Seq::new(16, |i: int| nxt[i][l]);
    assert(lane_out =~= spec_quarter_round(lane_in, a, b, c, d)) by {
        reveal(spec_quarter_round);
    };
}

proof fn lemma_dr8_matches_spec_lane(st: Seq<Seq<u32>>, l: int)
    requires
        st.len() == 16,
        forall|i: int| 0 <= i < 16 ==> (#[trigger] st[i]).len() == 8,
        0 <= l < 8,
    ensures
        Seq::new(16, |i: int| spec_dr8_step(st)[i][l])
            == spec_chacha20_double_round(Seq::new(16, |i: int| st[i][l])),
{
    let s1 = spec_qr8_step(st, 0, 4, 8, 12);
    let s2 = spec_qr8_step(s1, 1, 5, 9, 13);
    let s3 = spec_qr8_step(s2, 2, 6, 10, 14);
    let s4 = spec_qr8_step(s3, 3, 7, 11, 15);
    let s5 = spec_qr8_step(s4, 0, 5, 10, 15);
    let s6 = spec_qr8_step(s5, 1, 6, 11, 12);
    let s7 = spec_qr8_step(s6, 2, 7, 8, 13);
    lemma_qr8_matches_spec_lane(st, 0, 4, 8, 12, l);
    lemma_qr8_matches_spec_lane(s1, 1, 5, 9, 13, l);
    lemma_qr8_matches_spec_lane(s2, 2, 6, 10, 14, l);
    lemma_qr8_matches_spec_lane(s3, 3, 7, 11, 15, l);
    lemma_qr8_matches_spec_lane(s4, 0, 5, 10, 15, l);
    lemma_qr8_matches_spec_lane(s5, 1, 6, 11, 12, l);
    lemma_qr8_matches_spec_lane(s6, 2, 7, 8, 13, l);
    lemma_qr8_matches_spec_lane(s7, 3, 4, 9, 14, l);
    assert(Seq::new(16, |i: int| spec_dr8_step(st)[i][l])
        =~= spec_chacha20_double_round(Seq::new(16, |i: int| st[i][l]))) by {
        reveal(spec_chacha20_double_round);
    };
}

// ============================================================================
// Single-Block XMM Double Round (0xb1b..0xbcd, 40 insts) & Loop1 (0xa95..0xc7a)
// ============================================================================

/// Execute one 40-instruction XMM double round at `0xb1b..0xbcd`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr1_col_half(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    w: Seq<u32>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        w.len() == 16,
        exts.len() >= idx + 19,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xb1bu64),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(w[0], w[1], w[2], w[3]),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(w[4], w[5], w[6], w[7]),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(w[8], w[9], w[10], w[11]),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(w[12], w[13], w[14], w[15]),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        ({
            let w1 = spec_quarter_round(w, 0, 4, 8, 12);
            let w2 = spec_quarter_round(w1, 1, 5, 9, 13);
            let w3 = spec_quarter_round(w2, 2, 6, 10, 14);
            let w4 = spec_quarter_round(w3, 3, 7, 11, 15);
            spec_exec_n_from(code, code_base, exts, idx, s0, 19) == Some(s)
                && s.regs == s0.regs && s.ymm.len() == 512 && s.mem == s0.mem
                && spec_perms_eq(s0, s)
                && s.rip == code_base.wrapping_add(0xb70u64)
                && spec_xmm(s, 0u8) == spec_words4_to_xmm(w4[0], w4[1], w4[2], w4[3])
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(w4[5], w4[6], w4[7], w4[4])
                && spec_xmm(s, 2u8) == spec_words4_to_xmm(w4[10], w4[11], w4[8], w4[9])
                && spec_xmm(s, 3u8) == spec_words4_to_xmm(w4[15], w4[12], w4[13], w4[14])
                && (forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    let w1 = spec_quarter_round(w, 0, 4, 8, 12);
    let w2 = spec_quarter_round(w1, 1, 5, 9, 13);
    let w3 = spec_quarter_round(w2, 2, 6, 10, 14);
    let w4 = spec_quarter_round(w3, 3, 7, 11, 15);
    assert(w4.len() == 16) by { reveal(spec_quarter_round); };
    let s1 = lemma_cc_qr1_seq(code, code_base, exts, idx, s0, 0xb1bint,
        w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7],
        w[8], w[9], w[10], w[11], w[12], w[13], w[14], w[15],
    );
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s1, 0, 16);
    assert(spec_xmm(s1, 0u8) == spec_words4_to_xmm(w4[0], w4[1], w4[2], w4[3])
        && spec_xmm(s1, 1u8) == spec_words4_to_xmm(w4[4], w4[5], w4[6], w4[7])
        && spec_xmm(s1, 2u8) == spec_words4_to_xmm(w4[8], w4[9], w4[10], w4[11])
        && spec_xmm(s1, 3u8) == spec_words4_to_xmm(w4[12], w4[13], w4[14], w4[15])) by {
        reveal(spec_quarter_round);
    };
    lemma_cc_vex_bits();
    assert(code[0xb61] == 0xc5u8 && code[0xb62] == 0xf9u8 && code[0xb63] == 0x70u8 && code[0xb64] == 0xc9u8 && code[0xb65] == 0x39u8);
    lemma_decode_vex2_vpshufd_rr(code, 0xb61int, s1.rip, false, 1u8, 1u8, 0x39u8);
    let d1 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 16) as int], s1, 5usize, SimdShuffleImmOp::Vpshufd, false, 1u8, 1u8, 0x39u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, d1, 16);
    assert(spec_ymm(s1, 1u8).subrange(0, 16) =~= spec_xmm(s1, 1u8));
    lemma_vpshufd_4(spec_ymm(s1, 1u8), w4[4], w4[5], w4[6], w4[7], 0x39u8);
    let d1_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s1, 1u8), 0x39u8), false);
    lemma_read_write_ymm_same(s1.ymm, 1u8, d1_v);
    lemma_xmm_eq_ymm_lo(d1, 1u8, d1_v);
    assert(spec_xmm(d1, 1u8) =~= spec_words4_to_xmm(w4[5], w4[6], w4[7], w4[4]));
    assert(code[0xb66] == 0xc5u8 && code[0xb67] == 0xf9u8 && code[0xb68] == 0x70u8 && code[0xb69] == 0xd2u8 && code[0xb6a] == 0x4eu8);
    lemma_decode_vex2_vpshufd_rr(code, 0xb66int, d1.rip, false, 2u8, 2u8, 0x4eu8);
    let d2 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 17) as int], d1, 5usize, SimdShuffleImmOp::Vpshufd, false, 2u8, 2u8, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, d1, d2, 17);
    let d2_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(d1, 2u8), 0x4eu8), false);
    lemma_read_write_ymm_diff(s1.ymm, 1u8, 2u8, d1_v);
    assert(spec_xmm(d1, 2u8) == spec_xmm(s1, 2u8));
    assert(spec_ymm(d1, 2u8).subrange(0, 16) =~= spec_xmm(d1, 2u8));
    lemma_vpshufd_4(spec_ymm(d1, 2u8), w4[8], w4[9], w4[10], w4[11], 0x4eu8);
    lemma_read_write_ymm_same(d1.ymm, 2u8, d2_v);
    lemma_xmm_eq_ymm_lo(d2, 2u8, d2_v);
    assert(spec_xmm(d2, 2u8) =~= spec_words4_to_xmm(w4[10], w4[11], w4[8], w4[9]));
    assert(code[0xb6b] == 0xc5u8 && code[0xb6c] == 0xf9u8 && code[0xb6d] == 0x70u8 && code[0xb6e] == 0xdbu8 && code[0xb6f] == 0x93u8);
    lemma_decode_vex2_vpshufd_rr(code, 0xb6bint, d2.rip, false, 3u8, 3u8, 0x93u8);
    let d3 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 18) as int], d2, 5usize, SimdShuffleImmOp::Vpshufd, false, 3u8, 3u8, 0x93u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, d2, d3, 18);
    let d3_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(d2, 3u8), 0x93u8), false);
    lemma_read_write_ymm_diff(s1.ymm, 1u8, 3u8, d1_v);
    lemma_read_write_ymm_diff(d1.ymm, 2u8, 3u8, d2_v);
    assert(spec_xmm(d2, 3u8) == spec_xmm(s1, 3u8));
    assert(spec_ymm(d2, 3u8).subrange(0, 16) =~= spec_xmm(d2, 3u8));
    lemma_vpshufd_4(spec_ymm(d2, 3u8), w4[12], w4[13], w4[14], w4[15], 0x93u8);
    lemma_read_write_ymm_same(d2.ymm, 3u8, d3_v);
    lemma_xmm_eq_ymm_lo(d3, 3u8, d3_v);
    assert(spec_xmm(d3, 3u8) =~= spec_words4_to_xmm(w4[15], w4[12], w4[13], w4[14]));
    assert(spec_xmm(d3, 0u8) == spec_xmm(s1, 0u8)) by {
        lemma_read_write_ymm_diff(s1.ymm, 1u8, 0u8, d1_v);
        lemma_read_write_ymm_diff(d1.ymm, 2u8, 0u8, d2_v);
        lemma_read_write_ymm_diff(d2.ymm, 3u8, 0u8, d3_v);
    };
    assert(spec_xmm(d3, 1u8) == spec_xmm(d1, 1u8)) by {
        lemma_read_write_ymm_diff(d1.ymm, 2u8, 1u8, d2_v);
        lemma_read_write_ymm_diff(d2.ymm, 3u8, 1u8, d3_v);
    };
    assert(spec_xmm(d3, 2u8) == spec_xmm(d2, 2u8)) by {
        lemma_read_write_ymm_diff(d2.ymm, 3u8, 2u8, d3_v);
    };
    assert forall|r: u8| 4 <= r < 16u8 && r != 10u8 implies spec_xmm(d3, r) == spec_xmm(s1, r) by {
        lemma_read_write_ymm_diff(s1.ymm, 1u8, r, d1_v);
        lemma_read_write_ymm_diff(d1.ymm, 2u8, r, d2_v);
        lemma_read_write_ymm_diff(d2.ymm, 3u8, r, d3_v);
    };
    d3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr1_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    w: Seq<u32>,
    eax_in: u32,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        1 <= eax_in <= 10,
        w.len() == 16,
        exts.len() >= idx + 40,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xb1bu64),
        (spec_reg64(s0, REG_RAX) & 0xffff_ffffu64) == eax_in as u64,
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(w[0], w[1], w[2], w[3]),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(w[4], w[5], w[6], w[7]),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(w[8], w[9], w[10], w[11]),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(w[12], w[13], w[14], w[15]),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(if eax_in > 1 { 0xb1bu64 } else { 0xbcdu64 }),
        spec_reg64(s, REG_RAX) == (eax_in - 1) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, 0u8) == spec_words4_to_xmm(spec_chacha20_double_round(w)[0], spec_chacha20_double_round(w)[1], spec_chacha20_double_round(w)[2], spec_chacha20_double_round(w)[3]),
        spec_xmm(s, 1u8) == spec_words4_to_xmm(spec_chacha20_double_round(w)[4], spec_chacha20_double_round(w)[5], spec_chacha20_double_round(w)[6], spec_chacha20_double_round(w)[7]),
        spec_xmm(s, 2u8) == spec_words4_to_xmm(spec_chacha20_double_round(w)[8], spec_chacha20_double_round(w)[9], spec_chacha20_double_round(w)[10], spec_chacha20_double_round(w)[11]),
        spec_xmm(s, 3u8) == spec_words4_to_xmm(spec_chacha20_double_round(w)[12], spec_chacha20_double_round(w)[13], spec_chacha20_double_round(w)[14], spec_chacha20_double_round(w)[15]),
        forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    let w1 = spec_quarter_round(w, 0, 4, 8, 12);
    let w2 = spec_quarter_round(w1, 1, 5, 9, 13);
    let w3 = spec_quarter_round(w2, 2, 6, 10, 14);
    let w4 = spec_quarter_round(w3, 3, 7, 11, 15);
    assert(w4.len() == 16) by { reveal(spec_quarter_round); };
    let w5 = spec_quarter_round(w4, 0, 5, 10, 15);
    let w6 = spec_quarter_round(w5, 1, 6, 11, 12);
    let w7 = spec_quarter_round(w6, 2, 7, 8, 13);
    let w8 = spec_quarter_round(w7, 3, 4, 9, 14);
    assert(w8.len() == 16) by { reveal(spec_quarter_round); };
    let d3 = lemma_cc_dr1_col_half(code, code_base, exts, idx, s0, w);
    lemma_cc_vex_bits();
    // Diagonal round (same 16 insts at 0xb70)
    let s2 = lemma_cc_qr1_seq(code, code_base, exts, idx + 19, d3, 0xb70int,
        w4[0], w4[1], w4[2], w4[3], w4[5], w4[6], w4[7], w4[4],
        w4[10], w4[11], w4[8], w4[9], w4[15], w4[12], w4[13], w4[14],
    );
    lemma_exec_seq(code, code_base, exts, idx, s0, d3, s2, 19, 16);
    assert(spec_xmm(s2, 0u8) == spec_words4_to_xmm(w8[0], w8[1], w8[2], w8[3])
        && spec_xmm(s2, 1u8) == spec_words4_to_xmm(w8[5], w8[6], w8[7], w8[4])
        && spec_xmm(s2, 2u8) == spec_words4_to_xmm(w8[10], w8[11], w8[8], w8[9])
        && spec_xmm(s2, 3u8) == spec_words4_to_xmm(w8[15], w8[12], w8[13], w8[14])) by {
        reveal(spec_quarter_round);
    };
    // Un-diagonalize rows: 0x93, 0x4e, 0x39
    assert(code[0xbb6] == 0xc5u8 && code[0xbb7] == 0xf9u8 && code[0xbb8] == 0x70u8 && code[0xbb9] == 0xc9u8 && code[0xbba] == 0x93u8);
    lemma_decode_vex2_vpshufd_rr(code, 0xbb6int, s2.rip, false, 1u8, 1u8, 0x93u8);
    let u1 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 35) as int], s2, 5usize, SimdShuffleImmOp::Vpshufd, false, 1u8, 1u8, 0x93u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, u1, 35);
    assert(spec_ymm(s2, 1u8).subrange(0, 16) =~= spec_xmm(s2, 1u8));
    lemma_vpshufd_4(spec_ymm(s2, 1u8), w8[5], w8[6], w8[7], w8[4], 0x93u8);
    let u1_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(s2, 1u8), 0x93u8), false);
    lemma_read_write_ymm_same(s2.ymm, 1u8, u1_v);
    lemma_xmm_eq_ymm_lo(u1, 1u8, u1_v);
    assert(spec_xmm(u1, 1u8) =~= spec_words4_to_xmm(w8[4], w8[5], w8[6], w8[7]));
    assert(code[0xbbb] == 0xc5u8 && code[0xbbc] == 0xf9u8 && code[0xbbd] == 0x70u8 && code[0xbbe] == 0xd2u8 && code[0xbbf] == 0x4eu8);
    lemma_decode_vex2_vpshufd_rr(code, 0xbbbint, u1.rip, false, 2u8, 2u8, 0x4eu8);
    let u2 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 36) as int], u1, 5usize, SimdShuffleImmOp::Vpshufd, false, 2u8, 2u8, 0x4eu8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u1, u2, 36);
    let u2_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(u1, 2u8), 0x4eu8), false);
    lemma_read_write_ymm_diff(s2.ymm, 1u8, 2u8, u1_v);
    assert(spec_xmm(u1, 2u8) == spec_xmm(s2, 2u8));
    assert(spec_ymm(u1, 2u8).subrange(0, 16) =~= spec_xmm(u1, 2u8));
    lemma_vpshufd_4(spec_ymm(u1, 2u8), w8[10], w8[11], w8[8], w8[9], 0x4eu8);
    lemma_read_write_ymm_same(u1.ymm, 2u8, u2_v);
    lemma_xmm_eq_ymm_lo(u2, 2u8, u2_v);
    assert(spec_xmm(u2, 2u8) =~= spec_words4_to_xmm(w8[8], w8[9], w8[10], w8[11]));
    assert(code[0xbc0] == 0xc5u8 && code[0xbc1] == 0xf9u8 && code[0xbc2] == 0x70u8 && code[0xbc3] == 0xdbu8 && code[0xbc4] == 0x39u8);
    lemma_decode_vex2_vpshufd_rr(code, 0xbc0int, u2.rip, false, 3u8, 3u8, 0x39u8);
    let u3 = lemma_step_simd_shuffle_imm_rr(code, code_base, exts[(idx + 37) as int], u2, 5usize, SimdShuffleImmOp::Vpshufd, false, 3u8, 3u8, 0x39u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u2, u3, 37);
    let u3_v = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(u2, 3u8), 0x39u8), false);
    lemma_read_write_ymm_diff(s2.ymm, 1u8, 3u8, u1_v);
    lemma_read_write_ymm_diff(u1.ymm, 2u8, 3u8, u2_v);
    assert(spec_xmm(u2, 3u8) == spec_xmm(s2, 3u8));
    assert(spec_ymm(u2, 3u8).subrange(0, 16) =~= spec_xmm(u2, 3u8));
    lemma_vpshufd_4(spec_ymm(u2, 3u8), w8[15], w8[12], w8[13], w8[14], 0x39u8);
    lemma_read_write_ymm_same(u2.ymm, 3u8, u3_v);
    lemma_xmm_eq_ymm_lo(u3, 3u8, u3_v);
    assert(spec_xmm(u3, 3u8) =~= spec_words4_to_xmm(w8[12], w8[13], w8[14], w8[15]));
    assert(spec_xmm(u3, 0u8) == spec_xmm(s2, 0u8)) by {
        lemma_read_write_ymm_diff(s2.ymm, 1u8, 0u8, u1_v);
        lemma_read_write_ymm_diff(u1.ymm, 2u8, 0u8, u2_v);
        lemma_read_write_ymm_diff(u2.ymm, 3u8, 0u8, u3_v);
    };
    assert(spec_xmm(u3, 1u8) == spec_xmm(u1, 1u8)) by {
        lemma_read_write_ymm_diff(u1.ymm, 2u8, 1u8, u2_v);
        lemma_read_write_ymm_diff(u2.ymm, 3u8, 1u8, u3_v);
    };
    assert(spec_xmm(u3, 2u8) == spec_xmm(u2, 2u8)) by {
        lemma_read_write_ymm_diff(u2.ymm, 3u8, 2u8, u3_v);
    };
    assert forall|r: u8| 4 <= r < 16u8 && r != 10u8 implies spec_xmm(u3, r) == spec_xmm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, 1u8, r, u1_v);
        lemma_read_write_ymm_diff(u1.ymm, 2u8, r, u2_v);
        lemma_read_write_ymm_diff(u2.ymm, 3u8, r, u3_v);
    };
    // dec eax; jne 0xb1b
    assert(code[0xbc5] == 0xffu8 && code[0xbc6] == 0xc8u8);
    let u4 = lemma_decode_step_incdec_r32(code, code_base, 0xbc5int, exts[(idx + 38) as int], u3, REG_RAX, true);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u3, u4, 38);
    assert(code[0xbc7] == 0x0fu8 && code[0xbc8] == 0x85u8 && code[0xbc9] == 0x4eu8 && code[0xbca] == 0xffu8 && code[0xbcb] == 0xffu8 && code[0xbcc] == 0xffu8);
    assert((0xffff_ff4eu32 & 0xffu32) as u8 == 0x4eu8 && ((0xffff_ff4eu32 >> 8u32) & 0xffu32) as u8 == 0xffu8
        && ((0xffff_ff4eu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_ff4eu32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_cc_sext_u32_neg_eq(0xffff_ff4eu32, -0xb2i64);
    assert((-0xb2i64) as u64 == 0xffff_ffff_ffff_ff4eu64) by (bit_vector);
    assert(code_base.wrapping_add(0xbc7u64).wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff4eu64) == code_base.wrapping_add(0xb1bu64)) by (bit_vector);
    assert((0x80u8 | 5u8) == 0x85u8 && (5u8 & 0xfu8) == 5u8) by (bit_vector);
    let u3_rax = spec_reg64(u3, REG_RAX);
    assert((u3_rax as u32) == eax_in) by (bit_vector)
        requires (u3_rax & 0xffff_ffffu64) == eax_in as u64;
    assert(u4.flags.zf == (eax_in == 1));
    assert(uws_x86_ct::isa::model::spec_eval_cond(u4.flags, 5u8) == (eax_in > 1));
    let u5 = lemma_decode_step_jcc(code, code_base, 0xbc7int, exts[(idx + 39) as int], u4, 5u8, true, 0xffff_ff4eu32, 0xb1bint, eax_in > 1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u4, u5, 39);
    assert(u3.regs == s0.regs && u5.regs == u4.regs);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(u5, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(u5, r) == spec_reg64(u4, r));
        assert(spec_reg64(u4, r) == spec_reg64(u3, r));
        assert(spec_reg64(u3, r) == spec_reg64(s0, r));
    };
    assert(w8 == spec_chacha20_double_round(w)) by { reveal(spec_chacha20_double_round); };
    u5
}

/// Execute the 16-instruction parallel XMM column/diagonal round (`0xb1b` or `0xb70`).
#[verifier::rlimit(40)]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_d1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    a0: u32, a1: u32, a2: u32, a3: u32,
    b0: u32, b1: u32, b2: u32, b3: u32,
    d0: u32, d1: u32, d2: u32, d3: u32,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == 0xb1bint || off == 0xb70int || off == (0xb1bint + 35) || off == (0xb70int + 35),
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(a0, a1, a2, a3),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(d0, d1, d2, d3),
        code[off] == 0xc5u8 && code[off + 1] == 0xf9u8 && code[off + 2] == 0xfeu8 && code[off + 3] == 0xc1u8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xe1u8 && code[off + 6] == 0xefu8 && code[off + 7] == 0xd8u8,
    ensures
        ({
            let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
            let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
            spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2)
                && s2.regs == s0.regs && s2.flags == s0.flags && s2.mem == s0.mem
                && s2.ymm.len() == 512 && s2.rip == code_base.wrapping_add((off + 8) as u64)
                && spec_perms_eq(s0, s2)
                && spec_xmm(s2, 0u8) == spec_words4_to_xmm(aa0, aa1, aa2, aa3)
                && spec_ymm(s2, 3u8) == spec_pad_zero_32(spec_words4_to_xmm(d0 ^ aa0, d1 ^ aa1, d2 ^ aa2, d3 ^ aa3))
                && (forall|r: u8| 0 <= r < 16u8 && r != 0u8 && r != 3u8 ==> spec_xmm(s2, r) == spec_xmm(s0, r))
        }),
{
    let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
    let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
    lemma_cc_vex_bits();
    lemma_decode_vex2_bin_rr(code, off, s0.rip, 0xfeu8, SimdAluOp::Vpaddd, false, 0u8, 0u8, 1u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpaddd, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let s1_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s0, 0u8), spec_ymm(s0, 1u8)), false);
    lemma_read_write_ymm_same(s0.ymm, 0u8, s1_v);
    lemma_xmm_eq_ymm_lo(s1, 0u8, s1_v);
    assert(spec_xmm(s1, 0u8) == spec_words4_to_xmm(aa0, aa1, aa2, aa3)) by {
        lemma_vpaddd_4(a0, a1, a2, a3, b0, b1, b2, b3);
        assert forall|i: int| 0 <= i < 16 implies s1_v[i] == spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)), spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)))[i] by {
            assert(spec_ymm(s0, 0u8)[i] == spec_xmm(s0, 0u8)[i]);
            assert(spec_ymm(s0, 1u8)[i] == spec_xmm(s0, 1u8)[i]);
        };
        assert(spec_xmm(s1, 0u8) =~= spec_words4_to_xmm(aa0, aa1, aa2, aa3));
    };
    lemma_read_write_ymm_diff(s0.ymm, 0u8, 3u8, s1_v);
    lemma_decode_vex2_bin_rr(code, off + 4, s1.rip, 0xefu8, SimdAluOp::Vpxor, false, 3u8, 3u8, 0u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, false, 3u8, 3u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let s2_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, 3u8), spec_ymm(s1, 0u8)), false);
    lemma_read_write_ymm_same(s1.ymm, 3u8, s2_v);
    assert(spec_ymm(s2, 3u8) == spec_pad_zero_32(spec_words4_to_xmm(d0 ^ aa0, d1 ^ aa1, d2 ^ aa2, d3 ^ aa3))) by {
        lemma_vpxor_4(d0, d1, d2, d3, aa0, aa1, aa2, aa3);
        assert forall|i: int| 0 <= i < 16 implies s2_v[i] == spec_eval_simd_bin(SimdAluOp::Vpxor, spec_pad_zero_32(spec_words4_to_xmm(d0, d1, d2, d3)), spec_pad_zero_32(spec_words4_to_xmm(aa0, aa1, aa2, aa3)))[i] by {
            assert(spec_ymm(s1, 3u8)[i] == spec_xmm(s0, 3u8)[i]);
            assert(spec_ymm(s1, 0u8)[i] == spec_xmm(s1, 0u8)[i]);
        };
        assert(spec_ymm(s2, 3u8) =~= spec_pad_zero_32(spec_words4_to_xmm(d0 ^ aa0, d1 ^ aa1, d2 ^ aa2, d3 ^ aa3)));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 && r != 3u8 implies spec_xmm(s2, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 0u8, r, s1_v);
        lemma_read_write_ymm_diff(s1.ymm, 3u8, r, s2_v);
    };
    lemma_read_write_ymm_diff(s1.ymm, 3u8, 0u8, s2_v);
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_d2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s2: SpecConcreteState,
    off: int,
    c0: u32, c1: u32, c2: u32, c3: u32,
    dx0: u32, dx1: u32, dx2: u32, dx3: u32,
    is_second: bool,
) -> (s4: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == (0xb1bint + 8) || off == (0xb70int + 8) || off == (0xb1bint + 43) || off == (0xb70int + 43),
        exts.len() >= idx + 2,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s2, 2u8) == spec_words4_to_xmm(c0, c1, c2, c3),
        spec_ymm(s2, 3u8) == spec_pad_zero_32(spec_words4_to_xmm(dx0, dx1, dx2, dx3)),
        spec_xmm(s2, 8u8) == spec_rot16_mask16(),
        spec_xmm(s2, 9u8) == spec_rot8_mask16(),
        code[off] == 0xc4u8 && code[off + 1] == 0xc2u8 && code[off + 2] == 0x61u8 && code[off + 3] == 0x00u8
            && code[off + 4] == (if is_second { 0xd9u8 } else { 0xd8u8 }),
        code[off + 5] == 0xc5u8 && code[off + 6] == 0xe9u8 && code[off + 7] == 0xfeu8 && code[off + 8] == 0xd3u8,
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let dd0 = spec_rotl32(dx0, r_d); let dd1 = spec_rotl32(dx1, r_d);
            let dd2 = spec_rotl32(dx2, r_d); let dd3 = spec_rotl32(dx3, r_d);
            let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1);
            let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
            spec_exec_n_from(code, code_base, exts, idx, s2, 2) == Some(s4)
                && s4.regs == s2.regs && s4.flags == s2.flags && s4.mem == s2.mem
                && s4.ymm.len() == 512 && s4.rip == code_base.wrapping_add((off + 9) as u64)
                && spec_perms_eq(s2, s4)
                && spec_xmm(s4, 2u8) == spec_words4_to_xmm(cc0, cc1, cc2, cc3)
                && spec_xmm(s4, 3u8) == spec_words4_to_xmm(dd0, dd1, dd2, dd3)
                && (forall|r: u8| 0 <= r < 16u8 && r != 2u8 && r != 3u8 ==> spec_xmm(s4, r) == spec_xmm(s2, r))
        }),
{
    let mask_reg: u8 = if is_second { 9u8 } else { 8u8 };
    let r_d: u32 = if is_second { 8u32 } else { 16u32 };
    let dd0 = spec_rotl32(dx0, r_d); let dd1 = spec_rotl32(dx1, r_d);
    let dd2 = spec_rotl32(dx2, r_d); let dd3 = spec_rotl32(dx3, r_d);
    let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1);
    let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
    lemma_cc_vex_bits();
    assert((0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x20u8) == 0u8 && (0xc2u8 & 0x80u8) != 0u8
        && (0x61u8 & 0x03u8) == 1u8 && (0x61u8 & 0x04u8) == 0u8
        && (((0x61u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 3u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, off, s2.rip, 0xc2u8, 0x61u8, 0x00u8, SimdAluOp::Vpshufb, false, 3u8, 3u8, mask_reg);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s2, 5usize, SimdAluOp::Vpshufb, false, 3u8, 3u8, mask_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s2, s3, 0);
    let s3_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s2, 3u8), spec_ymm(s2, mask_reg)), false);
    lemma_read_write_ymm_same(s2.ymm, 3u8, s3_v);
    lemma_xmm_eq_ymm_lo(s3, 3u8, s3_v);
    assert(spec_ymm(s3, 3u8) == spec_pad_zero_32(spec_words4_to_xmm(dd0, dd1, dd2, dd3))) by {
        if is_second { lemma_vpshufb_rot8_xmm(dx0, dx1, dx2, dx3); }
        else { lemma_vpshufb_rot16_xmm(dx0, dx1, dx2, dx3); }
        let mask_v = if is_second { spec_rot8_mask16() } else { spec_rot16_mask16() };
        let dx_v = spec_words4_to_xmm(dx0, dx1, dx2, dx3);
        assert forall|i: int| 0 <= i < 16 implies
            s3_v[i] == spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_pad_zero_32(dx_v), spec_pad_zero_32(mask_v))[i] by {
            assert(spec_ymm(s2, mask_reg)[i] == mask_v[i]);
        };
        assert(spec_ymm(s3, 3u8) =~= spec_pad_zero_32(spec_words4_to_xmm(dd0, dd1, dd2, dd3)));
    };
    lemma_read_write_ymm_diff(s2.ymm, 3u8, 2u8, s3_v);
    lemma_decode_vex2_bin_rr(code, off + 5, s3.rip, 0xfeu8, SimdAluOp::Vpaddd, false, 2u8, 2u8, 3u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s3, 4usize, SimdAluOp::Vpaddd, false, 2u8, 2u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s3, s4, 1);
    let s4_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s3, 2u8), spec_ymm(s3, 3u8)), false);
    lemma_read_write_ymm_same(s3.ymm, 2u8, s4_v);
    lemma_xmm_eq_ymm_lo(s4, 2u8, s4_v);
    assert(spec_xmm(s4, 2u8) == spec_words4_to_xmm(cc0, cc1, cc2, cc3)) by {
        lemma_vpaddd_4(c0, c1, c2, c3, dd0, dd1, dd2, dd3);
        assert forall|i: int| 0 <= i < 16 implies s4_v[i] == spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_pad_zero_32(spec_words4_to_xmm(c0, c1, c2, c3)), spec_pad_zero_32(spec_words4_to_xmm(dd0, dd1, dd2, dd3)))[i] by {
            assert(spec_ymm(s3, 2u8)[i] == spec_xmm(s2, 2u8)[i]);
            assert(spec_ymm(s3, 3u8)[i] == spec_ymm(s3, 3u8)[i]);
        };
        assert(spec_xmm(s4, 2u8) =~= spec_words4_to_xmm(cc0, cc1, cc2, cc3));
    };
    lemma_read_write_ymm_diff(s3.ymm, 2u8, 3u8, s4_v);
    lemma_xmm_eq_ymm_lo(s4, 3u8, spec_ymm(s3, 3u8));
    assert forall|r: u8| 0 <= r < 16u8 && r != 2u8 && r != 3u8 implies spec_xmm(s4, r) == spec_xmm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, 3u8, r, s3_v);
        lemma_read_write_ymm_diff(s3.ymm, 2u8, r, s4_v);
    };
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_d_step(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    a0: u32, a1: u32, a2: u32, a3: u32,
    b0: u32, b1: u32, b2: u32, b3: u32,
    c0: u32, c1: u32, c2: u32, c3: u32,
    d0: u32, d1: u32, d2: u32, d3: u32,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == 0xb1bint || off == 0xb70int || off == (0xb1bint + 35) || off == (0xb70int + 35),
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(a0, a1, a2, a3),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(c0, c1, c2, c3),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(d0, d1, d2, d3),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
        code[off] == 0xc5u8 && code[off + 1] == 0xf9u8 && code[off + 2] == 0xfeu8 && code[off + 3] == 0xc1u8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xe1u8 && code[off + 6] == 0xefu8 && code[off + 7] == 0xd8u8,
        code[off + 8] == 0xc4u8 && code[off + 9] == 0xc2u8 && code[off + 10] == 0x61u8 && code[off + 11] == 0x00u8
            && code[off + 12] == (if is_second { 0xd9u8 } else { 0xd8u8 }),
        code[off + 13] == 0xc5u8 && code[off + 14] == 0xe9u8 && code[off + 15] == 0xfeu8 && code[off + 16] == 0xd3u8,
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
            let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
            let dd0 = spec_rotl32(d0 ^ aa0, r_d); let dd1 = spec_rotl32(d1 ^ aa1, r_d);
            let dd2 = spec_rotl32(d2 ^ aa2, r_d); let dd3 = spec_rotl32(d3 ^ aa3, r_d);
            let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1);
            let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
            spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 17) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 0u8) == spec_words4_to_xmm(aa0, aa1, aa2, aa3)
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3)
                && spec_xmm(s, 2u8) == spec_words4_to_xmm(cc0, cc1, cc2, cc3)
                && spec_xmm(s, 3u8) == spec_words4_to_xmm(dd0, dd1, dd2, dd3)
                && (forall|r: u8| 4 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
    let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
    let s2 = lemma_cc_qr1_d1(code, code_base, exts, idx, s0, off, a0, a1, a2, a3, b0, b1, b2, b3, d0, d1, d2, d3);
    let s4 = lemma_cc_qr1_d2(code, code_base, exts, idx + 2, s2, off + 8, c0, c1, c2, c3, d0 ^ aa0, d1 ^ aa1, d2 ^ aa2, d3 ^ aa3, is_second);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_b_step(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    b0: u32, b1: u32, b2: u32, b3: u32,
    cc0: u32, cc1: u32, cc2: u32, cc3: u32,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == (0xb1bint + 17) || off == (0xb70int + 17) || off == (0xb1bint + 52) || off == (0xb70int + 52),
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(cc0, cc1, cc2, cc3),
        code[off] == 0xc5u8 && code[off + 1] == 0xf1u8 && code[off + 2] == 0xefu8 && code[off + 3] == 0xcau8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xa9u8 && code[off + 6] == 0x72u8 && code[off + 7] == 0xf1u8
            && code[off + 8] == (if is_second { 7u8 } else { 12u8 }),
        code[off + 9] == 0xc5u8 && code[off + 10] == 0xf1u8 && code[off + 11] == 0x72u8 && code[off + 12] == 0xd1u8
            && code[off + 13] == (if is_second { 25u8 } else { 20u8 }),
        code[off + 14] == 0xc5u8 && code[off + 15] == 0xa9u8 && code[off + 16] == 0xebu8 && code[off + 17] == 0xc9u8,
    ensures
        ({
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let bb0 = spec_rotl32(b0 ^ cc0, r_b); let bb1 = spec_rotl32(b1 ^ cc1, r_b);
            let bb2 = spec_rotl32(b2 ^ cc2, r_b); let bb3 = spec_rotl32(b3 ^ cc3, r_b);
            spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 18) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(bb0, bb1, bb2, bb3)
                && (forall|r: u8| 0 <= r < 16u8 && r != 1u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    let sh_l: u8 = if is_second { 7u8 } else { 12u8 };
    let sh_r: u8 = if is_second { 25u8 } else { 20u8 };
    lemma_cc_vex_bits();
    lemma_decode_vex2_bin_rr(code, off, s0.rip, 0xefu8, SimdAluOp::Vpxor, false, 1u8, 1u8, 2u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpxor, false, 1u8, 1u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpxor_4(b0, b1, b2, b3, cc0, cc1, cc2, cc3);
    lemma_decode_vex2_shift_imm(code, off + 4, s1.rip, 0x72u8, 6u8, SimdShiftImmOp::Vpslld, false, 10u8, 1u8, sh_l);
    let s2 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShiftImmOp::Vpslld, false, 10u8, 1u8, sh_l);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vex2_shift_imm(code, off + 9, s2.rip, 0x72u8, 2u8, SimdShiftImmOp::Vpsrld, false, 1u8, 1u8, sh_r);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdShiftImmOp::Vpsrld, false, 1u8, 1u8, sh_r);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, off + 14, s3.rip, 0xebu8, SimdAluOp::Vpor, false, 1u8, 10u8, 1u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpor, false, 1u8, 10u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_rotl_seq_4(b0 ^ cc0, b1 ^ cc1, b2 ^ cc2, b3 ^ cc3, sh_l, sh_r);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_half(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    a0: u32, a1: u32, a2: u32, a3: u32,
    b0: u32, b1: u32, b2: u32, b3: u32,
    c0: u32, c1: u32, c2: u32, c3: u32,
    d0: u32, d1: u32, d2: u32, d3: u32,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == 0xb1bint || off == 0xb70int || off == (0xb1bint + 35) || off == (0xb70int + 35),
        exts.len() >= idx + 8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(a0, a1, a2, a3),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(c0, c1, c2, c3),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(d0, d1, d2, d3),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
        code[off] == 0xc5u8 && code[off + 1] == 0xf9u8 && code[off + 2] == 0xfeu8 && code[off + 3] == 0xc1u8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xe1u8 && code[off + 6] == 0xefu8 && code[off + 7] == 0xd8u8,
        code[off + 8] == 0xc4u8 && code[off + 9] == 0xc2u8 && code[off + 10] == 0x61u8 && code[off + 11] == 0x00u8
            && code[off + 12] == (if is_second { 0xd9u8 } else { 0xd8u8 }),
        code[off + 13] == 0xc5u8 && code[off + 14] == 0xe9u8 && code[off + 15] == 0xfeu8 && code[off + 16] == 0xd3u8,
        code[off + 17] == 0xc5u8 && code[off + 18] == 0xf1u8 && code[off + 19] == 0xefu8 && code[off + 20] == 0xcau8,
        code[off + 21] == 0xc5u8 && code[off + 22] == 0xa9u8 && code[off + 23] == 0x72u8 && code[off + 24] == 0xf1u8
            && code[off + 25] == (if is_second { 7u8 } else { 12u8 }),
        code[off + 26] == 0xc5u8 && code[off + 27] == 0xf1u8 && code[off + 28] == 0x72u8 && code[off + 29] == 0xd1u8
            && code[off + 30] == (if is_second { 25u8 } else { 20u8 }),
        code[off + 31] == 0xc5u8 && code[off + 32] == 0xa9u8 && code[off + 33] == 0xebu8 && code[off + 34] == 0xc9u8,
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
            let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
            let dd0 = spec_rotl32(d0 ^ aa0, r_d); let dd1 = spec_rotl32(d1 ^ aa1, r_d);
            let dd2 = spec_rotl32(d2 ^ aa2, r_d); let dd3 = spec_rotl32(d3 ^ aa3, r_d);
            let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1);
            let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
            let bb0 = spec_rotl32(b0 ^ cc0, r_b); let bb1 = spec_rotl32(b1 ^ cc1, r_b);
            let bb2 = spec_rotl32(b2 ^ cc2, r_b); let bb3 = spec_rotl32(b3 ^ cc3, r_b);
            spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 35) as u64)
                && spec_perms_eq(s0, s)
                && spec_xmm(s, 0u8) == spec_words4_to_xmm(aa0, aa1, aa2, aa3)
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(bb0, bb1, bb2, bb3)
                && spec_xmm(s, 2u8) == spec_words4_to_xmm(cc0, cc1, cc2, cc3)
                && spec_xmm(s, 3u8) == spec_words4_to_xmm(dd0, dd1, dd2, dd3)
                && (forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
{
    let r_d: u32 = if is_second { 8u32 } else { 16u32 };
    let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1);
    let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
    let dd0 = spec_rotl32(d0 ^ aa0, r_d); let dd1 = spec_rotl32(d1 ^ aa1, r_d);
    let dd2 = spec_rotl32(d2 ^ aa2, r_d); let dd3 = spec_rotl32(d3 ^ aa3, r_d);
    let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1);
    let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
    let s4 = lemma_cc_qr1_d_step(code, code_base, exts, idx, s0, off, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, is_second);
    let s8 = lemma_cc_qr1_b_step(code, code_base, exts, idx + 4, s4, off + 17, b0, b1, b2, b3, cc0, cc1, cc2, cc3, is_second);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s8, 4, 4);
    s8
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr1_seq(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    a0: u32, a1: u32, a2: u32, a3: u32,
    b0: u32, b1: u32, b2: u32, b3: u32,
    c0: u32, c1: u32, c2: u32, c3: u32,
    d0: u32, d1: u32, d2: u32, d3: u32,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        off == 0xb1bint || off == 0xb70int,
        exts.len() >= idx + 16,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(a0, a1, a2, a3),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(b0, b1, b2, b3),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(c0, c1, c2, c3),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(d0, d1, d2, d3),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 70) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, 0u8) == spec_words4_to_xmm(
            spec_u32_add(spec_u32_add(a0, b0), spec_rotl32(b0 ^ spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), 12)),
            spec_u32_add(spec_u32_add(a1, b1), spec_rotl32(b1 ^ spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), 12)),
            spec_u32_add(spec_u32_add(a2, b2), spec_rotl32(b2 ^ spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), 12)),
            spec_u32_add(spec_u32_add(a3, b3), spec_rotl32(b3 ^ spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), 12)),
        ),
        spec_xmm(s, 1u8) == spec_words4_to_xmm(
            spec_rotl32(spec_rotl32(b0 ^ spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), 12) ^ spec_u32_add(spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), spec_rotl32(spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16) ^ spec_u32_add(spec_u32_add(a0, b0), spec_rotl32(b0 ^ spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), 12)), 8)), 7),
            spec_rotl32(spec_rotl32(b1 ^ spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), 12) ^ spec_u32_add(spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), spec_rotl32(spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16) ^ spec_u32_add(spec_u32_add(a1, b1), spec_rotl32(b1 ^ spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), 12)), 8)), 7),
            spec_rotl32(spec_rotl32(b2 ^ spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), 12) ^ spec_u32_add(spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), spec_rotl32(spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16) ^ spec_u32_add(spec_u32_add(a2, b2), spec_rotl32(b2 ^ spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), 12)), 8)), 7),
            spec_rotl32(spec_rotl32(b3 ^ spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), 12) ^ spec_u32_add(spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), spec_rotl32(spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16) ^ spec_u32_add(spec_u32_add(a3, b3), spec_rotl32(b3 ^ spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), 12)), 8)), 7),
        ),
        spec_xmm(s, 2u8) == spec_words4_to_xmm(
            spec_u32_add(spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), spec_rotl32(spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16) ^ spec_u32_add(spec_u32_add(a0, b0), spec_rotl32(b0 ^ spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), 12)), 8)),
            spec_u32_add(spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), spec_rotl32(spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16) ^ spec_u32_add(spec_u32_add(a1, b1), spec_rotl32(b1 ^ spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), 12)), 8)),
            spec_u32_add(spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), spec_rotl32(spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16) ^ spec_u32_add(spec_u32_add(a2, b2), spec_rotl32(b2 ^ spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), 12)), 8)),
            spec_u32_add(spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), spec_rotl32(spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16) ^ spec_u32_add(spec_u32_add(a3, b3), spec_rotl32(b3 ^ spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), 12)), 8)),
        ),
        spec_xmm(s, 3u8) == spec_words4_to_xmm(
            spec_rotl32(spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16) ^ spec_u32_add(spec_u32_add(a0, b0), spec_rotl32(b0 ^ spec_u32_add(c0, spec_rotl32(d0 ^ spec_u32_add(a0, b0), 16)), 12)), 8),
            spec_rotl32(spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16) ^ spec_u32_add(spec_u32_add(a1, b1), spec_rotl32(b1 ^ spec_u32_add(c1, spec_rotl32(d1 ^ spec_u32_add(a1, b1), 16)), 12)), 8),
            spec_rotl32(spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16) ^ spec_u32_add(spec_u32_add(a2, b2), spec_rotl32(b2 ^ spec_u32_add(c2, spec_rotl32(d2 ^ spec_u32_add(a2, b2), 16)), 12)), 8),
            spec_rotl32(spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16) ^ spec_u32_add(spec_u32_add(a3, b3), spec_rotl32(b3 ^ spec_u32_add(c3, spec_rotl32(d3 ^ spec_u32_add(a3, b3), 16)), 12)), 8),
        ),
        forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    let aa0 = spec_u32_add(a0, b0); let aa1 = spec_u32_add(a1, b1); let aa2 = spec_u32_add(a2, b2); let aa3 = spec_u32_add(a3, b3);
    let dd0 = spec_rotl32(d0 ^ aa0, 16); let dd1 = spec_rotl32(d1 ^ aa1, 16); let dd2 = spec_rotl32(d2 ^ aa2, 16); let dd3 = spec_rotl32(d3 ^ aa3, 16);
    let cc0 = spec_u32_add(c0, dd0); let cc1 = spec_u32_add(c1, dd1); let cc2 = spec_u32_add(c2, dd2); let cc3 = spec_u32_add(c3, dd3);
    let bb0 = spec_rotl32(b0 ^ cc0, 12); let bb1 = spec_rotl32(b1 ^ cc1, 12); let bb2 = spec_rotl32(b2 ^ cc2, 12); let bb3 = spec_rotl32(b3 ^ cc3, 12);
    let fa0 = spec_u32_add(aa0, bb0); let fa1 = spec_u32_add(aa1, bb1); let fa2 = spec_u32_add(aa2, bb2); let fa3 = spec_u32_add(aa3, bb3);
    let fd0 = spec_rotl32(dd0 ^ fa0, 8); let fd1 = spec_rotl32(dd1 ^ fa1, 8); let fd2 = spec_rotl32(dd2 ^ fa2, 8); let fd3 = spec_rotl32(dd3 ^ fa3, 8);
    let fc0 = spec_u32_add(cc0, fd0); let fc1 = spec_u32_add(cc1, fd1); let fc2 = spec_u32_add(cc2, fd2); let fc3 = spec_u32_add(cc3, fd3);
    // [0..3] vpaddd, vpxor, vpshufb(rot16)
    lemma_cc_vex_bits();
    if off == 0xb1bint {
        assert(code[0xb1b] == 0xc5u8 && code[0xb1c] == 0xf9u8 && code[0xb1d] == 0xfeu8 && code[0xb1e] == 0xc1u8
            && code[0xb1f] == 0xc5u8 && code[0xb20] == 0xe1u8 && code[0xb21] == 0xefu8 && code[0xb22] == 0xd8u8
            && code[0xb23] == 0xc4u8 && code[0xb24] == 0xc2u8 && code[0xb25] == 0x61u8 && code[0xb26] == 0x00u8 && code[0xb27] == 0xd8u8
            && code[0xb28] == 0xc5u8 && code[0xb29] == 0xe9u8 && code[0xb2a] == 0xfeu8 && code[0xb2b] == 0xd3u8
            && code[0xb2c] == 0xc5u8 && code[0xb2d] == 0xf1u8 && code[0xb2e] == 0xefu8 && code[0xb2f] == 0xcau8
            && code[0xb30] == 0xc5u8 && code[0xb31] == 0xa9u8 && code[0xb32] == 0x72u8 && code[0xb33] == 0xf1u8 && code[0xb34] == 0x0cu8
            && code[0xb35] == 0xc5u8 && code[0xb36] == 0xf1u8 && code[0xb37] == 0x72u8 && code[0xb38] == 0xd1u8 && code[0xb39] == 0x14u8
            && code[0xb3a] == 0xc5u8 && code[0xb3b] == 0xa9u8 && code[0xb3c] == 0xebu8 && code[0xb3d] == 0xc9u8
            && code[0xb3e] == 0xc5u8 && code[0xb3f] == 0xf9u8 && code[0xb40] == 0xfeu8 && code[0xb41] == 0xc1u8
            && code[0xb42] == 0xc5u8 && code[0xb43] == 0xe1u8 && code[0xb44] == 0xefu8 && code[0xb45] == 0xd8u8
            && code[0xb46] == 0xc4u8 && code[0xb47] == 0xc2u8 && code[0xb48] == 0x61u8 && code[0xb49] == 0x00u8 && code[0xb4a] == 0xd9u8
            && code[0xb4b] == 0xc5u8 && code[0xb4c] == 0xe9u8 && code[0xb4d] == 0xfeu8 && code[0xb4e] == 0xd3u8
            && code[0xb4f] == 0xc5u8 && code[0xb50] == 0xf1u8 && code[0xb51] == 0xefu8 && code[0xb52] == 0xcau8
            && code[0xb53] == 0xc5u8 && code[0xb54] == 0xa9u8 && code[0xb55] == 0x72u8 && code[0xb56] == 0xf1u8 && code[0xb57] == 0x07u8
            && code[0xb58] == 0xc5u8 && code[0xb59] == 0xf1u8 && code[0xb5a] == 0x72u8 && code[0xb5b] == 0xd1u8 && code[0xb5c] == 0x19u8
            && code[0xb5d] == 0xc5u8 && code[0xb5e] == 0xa9u8 && code[0xb5f] == 0xebu8 && code[0xb60] == 0xc9u8);
    } else {
        assert(code[0xb70] == 0xc5u8 && code[0xb71] == 0xf9u8 && code[0xb72] == 0xfeu8 && code[0xb73] == 0xc1u8
            && code[0xb74] == 0xc5u8 && code[0xb75] == 0xe1u8 && code[0xb76] == 0xefu8 && code[0xb77] == 0xd8u8
            && code[0xb78] == 0xc4u8 && code[0xb79] == 0xc2u8 && code[0xb7a] == 0x61u8 && code[0xb7b] == 0x00u8 && code[0xb7c] == 0xd8u8
            && code[0xb7d] == 0xc5u8 && code[0xb7e] == 0xe9u8 && code[0xb7f] == 0xfeu8 && code[0xb80] == 0xd3u8
            && code[0xb81] == 0xc5u8 && code[0xb82] == 0xf1u8 && code[0xb83] == 0xefu8 && code[0xb84] == 0xcau8
            && code[0xb85] == 0xc5u8 && code[0xb86] == 0xa9u8 && code[0xb87] == 0x72u8 && code[0xb88] == 0xf1u8 && code[0xb89] == 0x0cu8
            && code[0xb8a] == 0xc5u8 && code[0xb8b] == 0xf1u8 && code[0xb8c] == 0x72u8 && code[0xb8d] == 0xd1u8 && code[0xb8e] == 0x14u8
            && code[0xb8f] == 0xc5u8 && code[0xb90] == 0xa9u8 && code[0xb91] == 0xebu8 && code[0xb92] == 0xc9u8
            && code[0xb93] == 0xc5u8 && code[0xb94] == 0xf9u8 && code[0xb95] == 0xfeu8 && code[0xb96] == 0xc1u8
            && code[0xb97] == 0xc5u8 && code[0xb98] == 0xe1u8 && code[0xb99] == 0xefu8 && code[0xb9a] == 0xd8u8
            && code[0xb9b] == 0xc4u8 && code[0xb9c] == 0xc2u8 && code[0xb9d] == 0x61u8 && code[0xb9e] == 0x00u8 && code[0xb9f] == 0xd9u8
            && code[0xba0] == 0xc5u8 && code[0xba1] == 0xe9u8 && code[0xba2] == 0xfeu8 && code[0xba3] == 0xd3u8
            && code[0xba4] == 0xc5u8 && code[0xba5] == 0xf1u8 && code[0xba6] == 0xefu8 && code[0xba7] == 0xcau8
            && code[0xba8] == 0xc5u8 && code[0xba9] == 0xa9u8 && code[0xbaa] == 0x72u8 && code[0xbab] == 0xf1u8 && code[0xbac] == 0x07u8
            && code[0xbad] == 0xc5u8 && code[0xbae] == 0xf1u8 && code[0xbaf] == 0x72u8 && code[0xbb0] == 0xd1u8 && code[0xbb1] == 0x19u8
            && code[0xbb2] == 0xc5u8 && code[0xbb3] == 0xa9u8 && code[0xbb4] == 0xebu8 && code[0xbb5] == 0xc9u8);
    }
    let s8 = lemma_cc_qr1_half(code, code_base, exts, idx, s0, off, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, false);
    let s16 = lemma_cc_qr1_half(code, code_base, exts, idx + 8, s8, off + 35, aa0, aa1, aa2, aa3, bb0, bb1, bb2, bb3, cc0, cc1, cc2, cc3, dd0, dd1, dd2, dd3, true);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s16, 8, 8);
    s16
}

/// Complete 10-round XMM loop (`0xb1b..0xbcd`) by induction on `rem_rounds`.
proof fn lemma_cc_dr1_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    w: Seq<u32>,
    r_done: nat,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        r_done < 10,
        w.len() == 16,
        exts.len() >= idx + (10 - r_done) * 40,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xb1bu64),
        (spec_reg64(s0, REG_RAX) & 0xffff_ffffu64) == (10 - r_done) as u64,
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(w[0], w[1], w[2], w[3]),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(w[4], w[5], w[6], w[7]),
        spec_xmm(s0, 2u8) == spec_words4_to_xmm(w[8], w[9], w[10], w[11]),
        spec_xmm(s0, 3u8) == spec_words4_to_xmm(w[12], w[13], w[14], w[15]),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        ({
            let wf = spec_chacha20_rounds_from(w, r_done);
            spec_exec_n_from(code, code_base, exts, idx, s0, ((10 - r_done) * 40) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.mem == s0.mem
                && spec_perms_eq(s0, s)
                && s.rip == code_base.wrapping_add(0xbcdu64)
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 0u8) == spec_words4_to_xmm(wf[0], wf[1], wf[2], wf[3])
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(wf[4], wf[5], wf[6], wf[7])
                && spec_xmm(s, 2u8) == spec_words4_to_xmm(wf[8], wf[9], wf[10], wf[11])
                && spec_xmm(s, 3u8) == spec_words4_to_xmm(wf[12], wf[13], wf[14], wf[15])
                && (forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
        }),
    decreases 10 - r_done,
{
    let s1 = lemma_cc_dr1_body(code, code_base, exts, idx, s0, w, (10 - r_done) as u32);
    if r_done + 1 == 10 {
        s1
    } else {
        let wn = spec_chacha20_double_round(w);
        assert(wn.len() == 16) by {
            reveal(spec_chacha20_double_round);
            reveal(spec_quarter_round);
        };
        let r_next = (9 - r_done) as u64;
        assert((r_next & 0xffff_ffffu64) == r_next) by (bit_vector) requires r_next < 10u64;
        assert((spec_reg64(s1, REG_RAX) & 0xffff_ffffu64) == (9 - r_done) as u64);
        let sf = lemma_cc_dr1_loop(code, code_base, exts, idx + 40, s1, wn, r_done + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s1, sf, 40, ((9 - r_done) * 40) as nat);
        sf
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init_rot16(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 7,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x5bu64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x8cu64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x2a0) as u64, 32),
        spec_mem_bytes(s.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
{
    lemma_cc_vex_bits();
    assert(code[0x5b] == 0x48u8 && code[0x5c] == 0xb8u8 && code[0x5d] == 0x02u8 && code[0x5e] == 0x03u8 && code[0x5f] == 0x00u8 && code[0x60] == 0x01u8 && code[0x61] == 0x06u8 && code[0x62] == 0x07u8 && code[0x63] == 0x04u8 && code[0x64] == 0x05u8 && code[0x65] == 0xc4u8 && code[0x66] == 0xe1u8 && code[0x67] == 0xf9u8 && code[0x68] == 0x6eu8 && code[0x69] == 0xc0u8 && code[0x6a] == 0x48u8 && code[0x6b] == 0xb8u8 && code[0x6c] == 0x0au8 && code[0x6d] == 0x0bu8 && code[0x6e] == 0x08u8 && code[0x6f] == 0x09u8 && code[0x70] == 0x0eu8 && code[0x71] == 0x0fu8 && code[0x72] == 0x0cu8 && code[0x73] == 0x0du8 && code[0x74] == 0xc4u8 && code[0x75] == 0xe1u8 && code[0x76] == 0xf9u8 && code[0x77] == 0x6eu8 && code[0x78] == 0xc8u8 && code[0x79] == 0xc5u8 && code[0x7a] == 0xf9u8 && code[0x7b] == 0x6cu8 && code[0x7c] == 0xc1u8 && code[0x7d] == 0xc4u8 && code[0x7e] == 0xe3u8 && code[0x7f] == 0x7du8 && code[0x80] == 0x38u8 && code[0x81] == 0xc0u8 && code[0x82] == 0x01u8 && code[0x83] == 0xc5u8 && code[0x84] == 0xfeu8 && code[0x85] == 0x7fu8 && code[0x86] == 0x84u8 && code[0x87] == 0x24u8 && code[0x88] == 0xa0u8 && code[0x89] == 0x02u8 && code[0x8a] == 0x00u8 && code[0x8b] == 0x00u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x5dint) == Some((0x0504_0706_0100_0302u64, 0x65usize))) by {
        assert((0x02u64 | (0x03u64 << 8u64) | (0x00u64 << 16u64) | (0x01u64 << 24u64)) == 0x0100_0302u64) by (bit_vector);
        assert((0x06u64 | (0x07u64 << 8u64) | (0x04u64 << 16u64) | (0x05u64 << 24u64)) == 0x0504_0706u64) by (bit_vector);
        assert((0x0100_0302u64 | (0x0504_0706u64 << 32u64)) == 0x0504_0706_0100_0302u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x6cint) == Some((0x0d0c_0f0e_0908_0b0au64, 0x74usize))) by {
        assert((0x0au64 | (0x0bu64 << 8u64) | (0x08u64 << 16u64) | (0x09u64 << 24u64)) == 0x0908_0b0au64) by (bit_vector);
        assert((0x0eu64 | (0x0fu64 << 8u64) | (0x0cu64 << 16u64) | (0x0du64 << 24u64)) == 0x0d0c_0f0eu64) by (bit_vector);
        assert((0x0908_0b0au64 | (0x0d0c_0f0eu64 << 32u64)) == 0x0d0c_0f0e_0908_0b0au64) by (bit_vector);
    };
    assert((0x2a0u32 & 0xffu32) as u8 == 0xa0u8 && ((0x2a0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2a0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2a0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x2a0u32);
    lemma_decode_mov_abs_ri64(code, 0x5bint, s0.rip, REG_RAX, 0x0504_0706_0100_0302u64);
    let s1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 10usize, Width::W64, true, REG_RAX, 0x0504_0706_0100_0302u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s1, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x65int, s1.rip, true, 0u8, REG_RAX);
    let s2 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 1) as int], s1, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let r16_lo = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0504_0706_0100_0302u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s1.ymm, 0u8, r16_lo);
    lemma_decode_mov_abs_ri64(code, 0x6aint, s2.rip, REG_RAX, 0x0d0c_0f0e_0908_0b0au64);
    let s3 = lemma_step_mov_ri(code, code_base, exts[(idx + 2) as int], s2, 10usize, Width::W64, true, REG_RAX, 0x0d0c_0f0e_0908_0b0au64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s3, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x74int, s3.rip, true, 1u8, REG_RAX);
    let s4 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 3) as int], s3, 5usize, 1u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    let r16_hi = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s3.ymm, 1u8, r16_hi);
    lemma_read_write_ymm_diff(s3.ymm, 1u8, 0u8, r16_hi);
    lemma_decode_vex2_bin_rr(code, 0x79int, s4.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    let r16_128 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s4, 0u8), spec_ymm(s4, 1u8)), false);
    lemma_read_write_ymm_same(s4.ymm, 0u8, r16_128);
    lemma_decode_vex3_vinserti128_rr(code, 0x7dint, s5.rip, 0u8, 0u8, 0u8, 1u8);
    let s6 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 5) as int], s5, 6usize, SimdBinImmOp::Vinserti128, true, 0u8, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    let r16_256 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vinserti128, spec_ymm(s5, 0u8), spec_ymm(s5, 0u8), 1u8), true);
    lemma_read_write_ymm_same(s5.ymm, 0u8, r16_256);
    assert(spec_ymm(s6, 0u8) =~= spec_rot16_mask32()) by {
        assert(spec_extract_byte(0x0504_0706_0100_0302u64, 0) == 2u8 && spec_extract_byte(0x0504_0706_0100_0302u64, 1) == 3u8
            && spec_extract_byte(0x0504_0706_0100_0302u64, 2) == 0u8 && spec_extract_byte(0x0504_0706_0100_0302u64, 3) == 1u8
            && spec_extract_byte(0x0504_0706_0100_0302u64, 4) == 6u8 && spec_extract_byte(0x0504_0706_0100_0302u64, 5) == 7u8
            && spec_extract_byte(0x0504_0706_0100_0302u64, 6) == 4u8 && spec_extract_byte(0x0504_0706_0100_0302u64, 7) == 5u8) by (bit_vector);
        assert(spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 0) == 10u8 && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 1) == 11u8
            && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 2) == 8u8 && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 3) == 9u8
            && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 4) == 14u8 && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 5) == 15u8
            && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 6) == 12u8 && spec_extract_byte(0x0d0c_0f0e_0908_0b0au64, 7) == 13u8) by (bit_vector);
        assert(r16_128.subrange(0, 16) =~= spec_rot16_mask16());
        assert(spec_ymm(s5, 0u8) == r16_128);
        assert((1u8 & 1u8) != 0u8) by (bit_vector);
        assert forall|i: int| 0 <= i < 32 implies r16_256[i] == spec_rot16_mask32()[i] by {
            if i < 16 { assert(r16_256[i] == spec_ymm(s5, 0u8)[i]); }
            else { assert(r16_256[i] == spec_ymm(s5, 0u8)[i - 16]); }
        };
        assert(r16_256 =~= spec_rot16_mask32());
    };
    assert(spec_reg64(s6, REG_RSP) == frame);
    lemma_mem_range_writable_subrange(s6, frame, 1384nat, (frame + 0x2a0) as u64, 32);
    lemma_mem_range_no_sink_subrange(s6, frame, 1384nat, (frame + 0x2a0) as u64, 32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x83int, s6.rip, true, 0u8, 2u8, 0x2a0u32);
    let s7 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 6) as int], s6, 9usize, true, REG_RSP, 0x2a0i64, 0u8, (frame + 0x2a0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert(spec_mem_bytes(s7.mem, (frame + 0x2a0) as u64, 32) =~= spec_rot16_mask32());
    s7
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init_rot8(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 7,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x8cu64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xbdu64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x2c0) as u64, 32),
        spec_mem_bytes(s.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
{
    lemma_cc_vex_bits();
    assert(code[0x8c] == 0x48u8 && code[0x8d] == 0xb8u8 && code[0x8e] == 0x03u8 && code[0x8f] == 0x00u8 && code[0x90] == 0x01u8 && code[0x91] == 0x02u8 && code[0x92] == 0x07u8 && code[0x93] == 0x04u8 && code[0x94] == 0x05u8 && code[0x95] == 0x06u8 && code[0x96] == 0xc4u8 && code[0x97] == 0xe1u8 && code[0x98] == 0xf9u8 && code[0x99] == 0x6eu8 && code[0x9a] == 0xc0u8 && code[0x9b] == 0x48u8 && code[0x9c] == 0xb8u8 && code[0x9d] == 0x0bu8 && code[0x9e] == 0x08u8 && code[0x9f] == 0x09u8 && code[0xa0] == 0x0au8 && code[0xa1] == 0x0fu8 && code[0xa2] == 0x0cu8 && code[0xa3] == 0x0du8 && code[0xa4] == 0x0eu8 && code[0xa5] == 0xc4u8 && code[0xa6] == 0xe1u8 && code[0xa7] == 0xf9u8 && code[0xa8] == 0x6eu8 && code[0xa9] == 0xc8u8 && code[0xaa] == 0xc5u8 && code[0xab] == 0xf9u8 && code[0xac] == 0x6cu8 && code[0xad] == 0xc1u8 && code[0xae] == 0xc4u8 && code[0xaf] == 0xe3u8 && code[0xb0] == 0x7du8 && code[0xb1] == 0x38u8 && code[0xb2] == 0xc0u8 && code[0xb3] == 0x01u8 && code[0xb4] == 0xc5u8 && code[0xb5] == 0xfeu8 && code[0xb6] == 0x7fu8 && code[0xb7] == 0x84u8 && code[0xb8] == 0x24u8 && code[0xb9] == 0xc0u8 && code[0xba] == 0x02u8 && code[0xbb] == 0x00u8 && code[0xbc] == 0x00u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x8eint) == Some((0x0605_0407_0201_0003u64, 0x96usize))) by {
        assert((0x03u64 | (0x00u64 << 8u64) | (0x01u64 << 16u64) | (0x02u64 << 24u64)) == 0x0201_0003u64) by (bit_vector);
        assert((0x07u64 | (0x04u64 << 8u64) | (0x05u64 << 16u64) | (0x06u64 << 24u64)) == 0x0605_0407u64) by (bit_vector);
        assert((0x0201_0003u64 | (0x0605_0407u64 << 32u64)) == 0x0605_0407_0201_0003u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x9dint) == Some((0x0e0d_0c0f_0a09_080bu64, 0xa5usize))) by {
        assert((0x0bu64 | (0x08u64 << 8u64) | (0x09u64 << 16u64) | (0x0au64 << 24u64)) == 0x0a09_080bu64) by (bit_vector);
        assert((0x0fu64 | (0x0cu64 << 8u64) | (0x0du64 << 16u64) | (0x0eu64 << 24u64)) == 0x0e0d_0c0fu64) by (bit_vector);
        assert((0x0a09_080bu64 | (0x0e0d_0c0fu64 << 32u64)) == 0x0e0d_0c0f_0a09_080bu64) by (bit_vector);
    };
    assert((0x2c0u32 & 0xffu32) as u8 == 0xc0u8 && ((0x2c0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2c0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2c0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x2c0u32);
    lemma_decode_mov_abs_ri64(code, 0x8cint, s0.rip, REG_RAX, 0x0605_0407_0201_0003u64);
    let s8 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 10usize, Width::W64, true, REG_RAX, 0x0605_0407_0201_0003u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s8, 0);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s8, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x96int, s8.rip, true, 0u8, REG_RAX);
    let s9 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 1) as int], s8, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 1);
    let r8_lo = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0605_0407_0201_0003u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s8.ymm, 0u8, r8_lo);
    lemma_decode_mov_abs_ri64(code, 0x9bint, s9.rip, REG_RAX, 0x0e0d_0c0f_0a09_080bu64);
    let s10 = lemma_step_mov_ri(code, code_base, exts[(idx + 2) as int], s9, 10usize, Width::W64, true, REG_RAX, 0x0e0d_0c0f_0a09_080bu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 2);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s10, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0xa5int, s10.rip, true, 1u8, REG_RAX);
    let s11 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 3) as int], s10, 5usize, 1u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 3);
    let r8_hi = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s10.ymm, 1u8, r8_hi);
    lemma_read_write_ymm_diff(s10.ymm, 1u8, 0u8, r8_hi);
    lemma_decode_vex2_bin_rr(code, 0xaaint, s11.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s11, 4usize, SimdAluOp::Vpunpcklqdq, false, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 4);
    let r8_128 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s11, 0u8), spec_ymm(s11, 1u8)), false);
    lemma_read_write_ymm_same(s11.ymm, 0u8, r8_128);
    lemma_decode_vex3_vinserti128_rr(code, 0xaeint, s12.rip, 0u8, 0u8, 0u8, 1u8);
    let s13 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 5) as int], s12, 6usize, SimdBinImmOp::Vinserti128, true, 0u8, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 5);
    let r8_256 = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vinserti128, spec_ymm(s12, 0u8), spec_ymm(s12, 0u8), 1u8), true);
    lemma_read_write_ymm_same(s12.ymm, 0u8, r8_256);
    assert(spec_ymm(s13, 0u8) =~= spec_rot8_mask32()) by {
        assert(spec_extract_byte(0x0605_0407_0201_0003u64, 0) == 3u8 && spec_extract_byte(0x0605_0407_0201_0003u64, 1) == 0u8
            && spec_extract_byte(0x0605_0407_0201_0003u64, 2) == 1u8 && spec_extract_byte(0x0605_0407_0201_0003u64, 3) == 2u8
            && spec_extract_byte(0x0605_0407_0201_0003u64, 4) == 7u8 && spec_extract_byte(0x0605_0407_0201_0003u64, 5) == 4u8
            && spec_extract_byte(0x0605_0407_0201_0003u64, 6) == 5u8 && spec_extract_byte(0x0605_0407_0201_0003u64, 7) == 6u8) by (bit_vector);
        assert(spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 0) == 11u8 && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 1) == 8u8
            && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 2) == 9u8 && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 3) == 10u8
            && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 4) == 15u8 && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 5) == 12u8
            && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 6) == 13u8 && spec_extract_byte(0x0e0d_0c0f_0a09_080bu64, 7) == 14u8) by (bit_vector);
        assert(r8_128.subrange(0, 16) =~= spec_rot8_mask16());
        assert(spec_ymm(s12, 0u8) == r8_128);
        assert((1u8 & 1u8) != 0u8) by (bit_vector);
        assert forall|i: int| 0 <= i < 32 implies r8_256[i] == spec_rot8_mask32()[i] by {
            if i < 16 { assert(r8_256[i] == spec_ymm(s12, 0u8)[i]); }
            else { assert(r8_256[i] == spec_ymm(s12, 0u8)[i - 16]); }
        };
        assert(r8_256 =~= spec_rot8_mask32());
    };
    assert(spec_reg64(s13, REG_RSP) == frame);
    lemma_mem_range_writable_subrange(s13, frame, 1384nat, (frame + 0x2c0) as u64, 32);
    lemma_mem_range_no_sink_subrange(s13, frame, 1384nat, (frame + 0x2c0) as u64, 32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xb4int, s13.rip, true, 0u8, 2u8, 0x2c0u32);
    let s14 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 6) as int], s13, 9usize, true, REG_RSP, 0x2c0i64, 0u8, (frame + 0x2c0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 6);
    assert(spec_mem_bytes(s14.mem, (frame + 0x2c0) as u64, 32) =~= spec_rot8_mask32());
    s14
}

proof fn lemma_cc_init_rot_masks(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 14,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x5bu64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 14) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xbdu64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x2a0) as u64, 64),
        spec_mem_bytes(s.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
{
    let s7 = lemma_cc_init_rot16(code, code_base, exts, idx, s0, frame);
    let s14 = lemma_cc_init_rot8(code, code_base, exts, idx + 7, s7, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s14, 7, 7);
    lemma_mem_bytes_eq_of_outside(s7.mem, s14.mem, (frame + 0x2c0) as u64, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_eq_outside_mono(s0.mem, s7.mem, (frame + 0x2a0) as u64, 32, (frame + 0x2a0) as u64, 64);
    lemma_mem_eq_outside_mono(s7.mem, s14.mem, (frame + 0x2c0) as u64, 32, (frame + 0x2a0) as u64, 64);
    lemma_mem_eq_outside_trans(s0.mem, s7.mem, s14.mem, (frame + 0x2a0) as u64, 64);
    s14
}

/// Complete ChaCha20 body (`0x5b..0xdbb`): builds `rot16`/`rot8`, runs optional 8-block AVX2 loop,
/// optional 1-block XMM loop + tail byte loop, and executes the 35-YMM stack scrub.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    s_entry: SpecConcreteState,
    key_ptr: u64,
    start_ctr: u32,
    nonce_ptr: u64,
    in_ptr: u64,
    len: nat,
    out_ptr: u64,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        1 <= len <= 0x1000_0000,
        exts.len() >= idx + (spec_chacha20_steps(len) - 34) as nat + 19,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x5bu64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == key_ptr,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R8) == nonce_ptr,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_reg64(s0, REG_R10) == len as u64,
        spec_reg64(s0, REG_R11) == out_ptr,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        in_ptr as nat + len <= u64::MAX as nat + 1,
        out_ptr as nat + len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, in_ptr, len),
        spec_mem_range_writable_ns(s0, out_ptr, len),
        spec_ranges_disjoint(out_ptr, len, key_ptr, 32),
        spec_ranges_disjoint(out_ptr, len, nonce_ptr, 12),
        spec_ranges_disjoint(out_ptr, len, in_ptr, len),
        spec_ranges_disjoint(out_ptr, len, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, key_ptr, 32),
        spec_ranges_disjoint(frame, 1384nat, nonce_ptr, 12),
        spec_ranges_disjoint(frame, 1384nat, in_ptr, len),
        spec_ranges_disjoint(frame, 1384nat, (frame + 1384u64) as u64, 56),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (spec_chacha20_steps(len) - 34) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xdbbu64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside2(s0.mem, s.mem, out_ptr, len, frame, 1384nat),
        forall|k: int| 0 <= k < 160 ==> #[trigger] s.mem[(frame + k) as u64] == s0.mem[(frame + k) as u64],
        forall|k: int| 0 <= k < len as int ==>
            #[trigger] s.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64]
                    ^ spec_chacha20_stream_byte(
                        spec_mem_bytes(s0.mem, key_ptr, 32),
                        start_ctr,
                        spec_mem_bytes(s0.mem, nonce_ptr, 12),
                        k,
                    )),
{
    let key = spec_mem_bytes(s0.mem, key_ptr, 32);
    let nonce = spec_mem_bytes(s0.mem, nonce_ptr, 12);
    // [0..14] Build rot16 mask at [frame+0x2a0] and rot8 mask at [frame+0x2c0]
    let s14 = lemma_cc_init_rot_masks(code, code_base, exts, idx, s0, frame);
    lemma_mem_bytes_eq_of_outside(s0.mem, s14.mem, (frame + 0x2a0) as u64, 64, key_ptr, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, s14.mem, (frame + 0x2a0) as u64, 64, nonce_ptr, 12);
    assert(code[0xbd] == 0x49u8 && code[0xbe] == 0x81u8 && code[0xbf] == 0xfau8 && code[0xc0] == 0x00u8 && code[0xc1] == 0x02u8 && code[0xc2] == 0x00u8 && code[0xc3] == 0x00u8 && code[0xc4] == 0x0fu8 && code[0xc5] == 0x82u8 && code[0xc6] == 0xcbu8 && code[0xc7] == 0x09u8 && code[0xc8] == 0x00u8 && code[0xc9] == 0x00u8);
    assert((0x200u32 & 0xffu32) as u8 == 0x00u8 && ((0x200u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x200u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x200u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x9cbu32 & 0xffu32) as u8 == 0xcbu8 && ((0x9cbu32 >> 8u32) & 0xffu32) as u8 == 0x09u8
        && ((0x9cbu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x9cbu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x9cbu32);
    assert(code_base.wrapping_add(0xc4u64).wrapping_add(6u64).wrapping_add(0x9cbu64) == code_base.wrapping_add(0xa95u64)) by (bit_vector);
    assert((0x80u8 | 2u8) == 0x82u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    // [14..16] cmp r10, 0x200; jb 0xa95
    let c1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0xbdint, exts[(idx + 14) as int], s14, REG_R10, 0x200u32, true);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, c1, 14);
    assert(uws_x86_ct::isa::model::spec_eval_cond(c1.flags, 2u8) == (len < 512));
    let c2 = lemma_decode_step_jcc(code, code_base, 0xc4int, exts[(idx + 15) as int], c1, 2u8, true, 0x9cbu32, 0xa95int, len < 512);
    lemma_exec_snoc(code, code_base, exts, idx, s0, c1, c2, 15);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(c2, r) == spec_reg64(s0, r));
    let q8 = len / 512;
    let r8 = len % 512;
    let (at_l1, idx_l1, done8, ctr8): (SpecConcreteState, nat, nat, u32) = if len < 512 {
        (c2, idx + 16, 0, start_ctr)
    } else {
        let s8_end = lemma_cc_init_and_loop8(code, code_base, exts, idx + 16, c2, key_ptr, start_ctr, nonce_ptr, in_ptr, len, out_ptr, frame, key, nonce);
        let n8 = 58nat + q8 * 1566;
        lemma_exec_seq(code, code_base, exts, idx, s0, c2, s8_end, 16, n8);
        (s8_end, idx + 16 + n8, q8 * 512, start_ctr.wrapping_add((q8 * 8) as u32))
    };
    let (at_scrub, idx_scrub): (SpecConcreteState, nat) = if r8 == 0 {
        assert(code[0xa95] == 0x4du8 && code[0xa96] == 0x85u8 && code[0xa97] == 0xd2u8
            && code[0xa98] == 0x0fu8 && code[0xa99] == 0x84u8 && code[0xa9a] == 0xdcu8 && code[0xa9b] == 0x01u8 && code[0xa9c] == 0x00u8 && code[0xa9d] == 0x00u8);
        assert((0x1dcu32 & 0xffu32) as u8 == 0xdcu8 && ((0x1dcu32 >> 8u32) & 0xffu32) as u8 == 0x01u8
            && ((0x1dcu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x1dcu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
        lemma_sext_u32_small_eq(0x1dcu32);
        assert(code_base.wrapping_add(0xa98u64).wrapping_add(6u64).wrapping_add(0x1dcu64) == code_base.wrapping_add(0xc7au64)) by (bit_vector);
        assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
        let t1 = lemma_decode_step_test_r64_self(code, code_base, 0xa95int, exts[idx_l1 as int], at_l1, REG_R10);
        lemma_exec_snoc(code, code_base, exts, idx, s0, at_l1, t1, (idx_l1 - idx) as nat);
        assert(uws_x86_ct::isa::model::spec_eval_cond(t1.flags, 4u8) == true);
        let t2 = lemma_decode_step_jcc(code, code_base, 0xa98int, exts[(idx_l1 + 1) as int], t1, 4u8, true, 0x1dcu32, 0xc7aint, true);
        lemma_exec_snoc(code, code_base, exts, idx, s0, t1, t2, (idx_l1 + 1 - idx) as nat);
        (t2, idx_l1 + 2)
    } else {
        assert(in_ptr as int + done8 as int <= u64::MAX as int && out_ptr as int + done8 as int <= u64::MAX as int);
        assert(spec_reg64(at_l1, REG_R9) == (in_ptr as int + done8 as int) as u64);
        assert(spec_reg64(at_l1, REG_R11) == (out_ptr as int + done8 as int) as u64);
        assert(spec_mem_bytes(at_l1.mem, (frame + 0x2a0) as u64, 16) =~= spec_rot16_mask16()) by {
            let b32 = spec_mem_bytes(at_l1.mem, (frame + 0x2a0) as u64, 32);
            assert(b32 == spec_rot16_mask32());
            assert forall|i: int| 0 <= i < 16 implies spec_mem_bytes(at_l1.mem, (frame + 0x2a0) as u64, 16)[i] == spec_rot16_mask16()[i] by {
                assert(b32[i] == at_l1.mem[(frame + 0x2a0 + i) as u64]);
            };
        };
        assert(spec_mem_bytes(at_l1.mem, (frame + 0x2c0) as u64, 16) =~= spec_rot8_mask16()) by {
            let b32 = spec_mem_bytes(at_l1.mem, (frame + 0x2c0) as u64, 32);
            assert(b32 == spec_rot8_mask32());
            assert forall|i: int| 0 <= i < 16 implies spec_mem_bytes(at_l1.mem, (frame + 0x2c0) as u64, 16)[i] == spec_rot8_mask16()[i] by {
                assert(b32[i] == at_l1.mem[(frame + 0x2c0 + i) as u64]);
            };
        };
        assert(spec_mem_bytes(at_l1.mem, key_ptr, 32) == key) by {
            assert(spec_mem_bytes(at_l1.mem, key_ptr, 32) =~= spec_mem_bytes(c2.mem, key_ptr, 32));
        };
        assert(spec_mem_bytes(at_l1.mem, nonce_ptr, 12) == nonce) by {
            assert(spec_mem_bytes(at_l1.mem, nonce_ptr, 12) =~= spec_mem_bytes(c2.mem, nonce_ptr, 12));
        };
        let l1_end = lemma_cc_loop1_and_tail(code, code_base, exts, idx_l1, at_l1, key_ptr, nonce_ptr, in_ptr, out_ptr, done8, len, ctr8, start_ctr, frame, key, nonce);
        let q1 = r8 / 64;
        let rem = r8 % 64;
        let tail_n = if rem == 0 { 1nat } else { 421nat + 6nat * rem };
        let l1_n = 2nat + 12nat + q1 * 432 + tail_n;
        lemma_exec_seq(code, code_base, exts, idx, s0, at_l1, l1_end, (idx_l1 - idx) as nat, l1_n);
        assert forall|k: int| 0 <= k < len as int implies
            #[trigger] l1_end.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64] ^ spec_chacha20_stream_byte(key, start_ctr, nonce, k)) by {
            if k < done8 as int {
                assert(l1_end.mem[(out_ptr as int + k) as u64] == at_l1.mem[(out_ptr as int + k) as u64]);
                assert(at_l1.mem[(out_ptr as int + k) as u64] == (c2.mem[(in_ptr as int + k) as u64] ^ spec_chacha20_stream_byte(key, start_ctr, nonce, k)));
                assert(c2.mem[(in_ptr as int + k) as u64] == s0.mem[(in_ptr as int + k) as u64]);
            } else {
                let k2 = k - done8 as int;
                assert(l1_end.mem[(out_ptr as int + done8 as int + k2) as u64]
                    == (at_l1.mem[(in_ptr as int + done8 as int + k2) as u64] ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done8 as int + k2)));
                assert(at_l1.mem[(in_ptr as int + k) as u64] == s0.mem[(in_ptr as int + k) as u64]);
            }
        };
        (l1_end, idx_l1 + l1_n)
    };
    let s_sc = lemma_cc_scrub35(code, code_base, exts, idx_scrub, at_scrub, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, at_scrub, s_sc, (idx_scrub - idx) as nat, 37);
    assert forall|k: int| 0 <= k < len as int implies
        #[trigger] s_sc.mem[(out_ptr as int + k) as u64]
            == (s0.mem[(in_ptr as int + k) as u64] ^ spec_chacha20_stream_byte(key, start_ctr, nonce, k)) by {
        assert(s_sc.mem[(out_ptr as int + k) as u64] == at_scrub.mem[(out_ptr as int + k) as u64]);
    };
    s_sc
}

/// Complete 1-block XMM loop + tail byte loop (`0xa95..0xc7a`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_and_tail(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    key_ptr: u64,
    nonce_ptr: u64,
    in_ptr: u64,
    out_ptr: u64,
    done: nat,
    orig_len: nat,
    ctr: u32,
    start_ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        done < orig_len,
        done % 64 == 0,
        orig_len <= 0x1000_0000,
        ctr == spec_u32_wrapping_add(start_ctr, (done / 64) as int),
        ({
            let r = orig_len - done;
            let q1 = r / 64;
            let rem = r % 64;
            let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
            exts.len() >= idx + 2 + 12 + q1 * 432 + tail
        }),
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xa95u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == key_ptr,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_reg64(s0, REG_R8) == nonce_ptr,
        spec_reg64(s0, REG_R9) == in_ptr.wrapping_add(done as u64),
        spec_reg64(s0, REG_R10) == (orig_len - done) as u64,
        spec_reg64(s0, REG_R11) == out_ptr.wrapping_add(done as u64),
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        in_ptr as nat + orig_len <= u64::MAX as nat + 1,
        out_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 16) == spec_rot16_mask16(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 16) == spec_rot8_mask16(),
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, in_ptr, orig_len),
        spec_mem_range_writable_ns(s0, out_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, key_ptr, 32),
        spec_ranges_disjoint(out_ptr, orig_len, nonce_ptr, 12),
        spec_ranges_disjoint(out_ptr, orig_len, in_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, key_ptr, 32),
        spec_ranges_disjoint(frame, 1384nat, nonce_ptr, 12),
        spec_ranges_disjoint(frame, 1384nat, in_ptr, orig_len),
        key == spec_mem_bytes(s0.mem, key_ptr, 32),
        nonce == spec_mem_bytes(s0.mem, nonce_ptr, 12),
    ensures
        ({
            let r = orig_len - done;
            let q1 = r / 64;
            let rem = r % 64;
            let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
            spec_exec_n_from(code, code_base, exts, idx, s0, (2 + 12 + q1 * 432 + tail) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0xc7au64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_RSP) == frame
                && (forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP ==>
                    spec_reg64(s, reg) == spec_reg64(s0, reg))
                && spec_mem_eq_outside2(s0.mem, s.mem, (out_ptr as int + done as int) as u64, r as nat, (frame + 0x300) as u64, 0x60)
                && (forall|k: int| 0 <= k < r as int ==>
                    #[trigger] s.mem[(out_ptr as int + done as int + k) as u64]
                        == (s0.mem[(in_ptr as int + done as int + k) as u64]
                            ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)))
        }),
{
    // [0..2] test r10, r10; je 0xc7a (not taken)
    lemma_cc_vex_bits();
    assert(code[0xa95] == 0x4du8 && code[0xa96] == 0x85u8 && code[0xa97] == 0xd2u8 && code[0xa98] == 0x0fu8 && code[0xa99] == 0x84u8 && code[0xa9a] == 0xdcu8 && code[0xa9b] == 0x01u8 && code[0xa9c] == 0x00u8 && code[0xa9d] == 0x00u8 && code[0xa9e] == 0xc5u8 && code[0xa9f] == 0x7au8 && code[0xaa0] == 0x6fu8 && code[0xaa1] == 0x84u8 && code[0xaa2] == 0x24u8 && code[0xaa3] == 0xa0u8 && code[0xaa4] == 0x02u8 && code[0xaa5] == 0x00u8 && code[0xaa6] == 0x00u8 && code[0xaa7] == 0xc5u8 && code[0xaa8] == 0x7au8 && code[0xaa9] == 0x6fu8 && code[0xaaa] == 0x8cu8 && code[0xaab] == 0x24u8 && code[0xaac] == 0xc0u8 && code[0xaad] == 0x02u8 && code[0xaae] == 0x00u8 && code[0xaaf] == 0x00u8 && code[0xab0] == 0x48u8 && code[0xab1] == 0xb8u8 && code[0xab2] == 0x65u8 && code[0xab3] == 0x78u8 && code[0xab4] == 0x70u8 && code[0xab5] == 0x61u8 && code[0xab6] == 0x6eu8 && code[0xab7] == 0x64u8 && code[0xab8] == 0x20u8 && code[0xab9] == 0x33u8 && code[0xaba] == 0xc4u8 && code[0xabb] == 0xe1u8 && code[0xabc] == 0xf9u8 && code[0xabd] == 0x6eu8 && code[0xabe] == 0xe0u8 && code[0xabf] == 0x48u8 && code[0xac0] == 0xb8u8 && code[0xac1] == 0x32u8 && code[0xac2] == 0x2du8 && code[0xac3] == 0x62u8 && code[0xac4] == 0x79u8 && code[0xac5] == 0x74u8 && code[0xac6] == 0x65u8 && code[0xac7] == 0x20u8 && code[0xac8] == 0x6bu8 && code[0xac9] == 0xc4u8 && code[0xaca] == 0xe1u8 && code[0xacb] == 0xf9u8 && code[0xacc] == 0x6eu8 && code[0xacd] == 0xc0u8 && code[0xace] == 0xc5u8 && code[0xacf] == 0xd9u8 && code[0xad0] == 0x6cu8 && code[0xad1] == 0xe0u8 && code[0xad2] == 0xc5u8 && code[0xad3] == 0xfau8 && code[0xad4] == 0x6fu8 && code[0xad5] == 0x29u8 && code[0xad6] == 0xc5u8 && code[0xad7] == 0xfau8 && code[0xad8] == 0x6fu8 && code[0xad9] == 0x71u8 && code[0xada] == 0x10u8 && code[0xadb] == 0xc4u8 && code[0xadc] == 0xc1u8 && code[0xadd] == 0x79u8 && code[0xade] == 0x6eu8 && code[0xadf] == 0x00u8 && code[0xae0] == 0xc4u8 && code[0xae1] == 0xc1u8 && code[0xae2] == 0x7au8 && code[0xae3] == 0x7eu8 && code[0xae4] == 0x48u8 && code[0xae5] == 0x04u8 && code[0xae6] == 0x31u8 && code[0xae7] == 0xc0u8);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0xab2int) == Some((0x3320_646e_6170_7865u64, 0xabausize))) by {
        assert((0x65u64 | (0x78u64 << 8u64) | (0x70u64 << 16u64) | (0x61u64 << 24u64)) == 0x6170_7865u64) by (bit_vector);
        assert((0x6eu64 | (0x64u64 << 8u64) | (0x20u64 << 16u64) | (0x33u64 << 24u64)) == 0x3320_646eu64) by (bit_vector);
        assert((0x6170_7865u64 | (0x3320_646eu64 << 32u64)) == 0x3320_646e_6170_7865u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0xac1int) == Some((0x6b20_6574_7962_2d32u64, 0xac9usize))) by {
        assert((0x32u64 | (0x2du64 << 8u64) | (0x62u64 << 16u64) | (0x79u64 << 24u64)) == 0x7962_2d32u64) by (bit_vector);
        assert((0x74u64 | (0x65u64 << 8u64) | (0x20u64 << 16u64) | (0x6bu64 << 24u64)) == 0x6b20_6574u64) by (bit_vector);
        assert((0x7962_2d32u64 | (0x6b20_6574u64 << 32u64)) == 0x6b20_6574_7962_2d32u64) by (bit_vector);
    };
    assert((0x1dcu32 & 0xffu32) as u8 == 0xdcu8 && ((0x1dcu32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x1dcu32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x1dcu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x1dcu32);
    assert(code_base.wrapping_add(0xa98u64).wrapping_add(6u64).wrapping_add(0x1dcu64) == code_base.wrapping_add(0xc7au64)) by (bit_vector);
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    let t1 = lemma_decode_step_test_r64_self(code, code_base, 0xa95int, exts[idx as int], s0, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, t1, 0);
    let t2 = lemma_decode_step_jcc(code, code_base, 0xa98int, exts[(idx + 1) as int], t1, 4u8, true, 0x1dcu32, 0xc7aint, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, t1, t2, 1);
    // [2..14] setup xmm8, xmm9, xmm4, xmm5, xmm6, xmm0, xmm1, xor eax, eax
    lemma_mem_range_readable_subrange(t2, frame, 1392nat, (frame + 0x2a0) as u64, 16);
    lemma_mem_range_readable_subrange(t2, frame, 1392nat, (frame + 0x2c0) as u64, 16);
    lemma_sext_u32_small_eq(0x2a0u32);
    lemma_sext_u32_small_eq(0x2c0u32);
    assert((0x2a0u32 & 0xffu32) as u8 == 0xa0u8 && ((0x2a0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2a0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2a0u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x2c0u32 & 0xffu32) as u8 == 0xc0u8 && ((0x2c0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2c0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2c0u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_cc_sext_u8_small_eq(16u8);
    lemma_cc_sext_u8_small_eq(4u8);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0xa9eint, t2.rip, false, 8u8, 2u8, 0x2a0u32);
    let u1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], t2, 9usize, false, 8u8, REG_RSP, 0x2a0i64, (frame + 0x2a0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, t2, u1, 2);
    let u1_v = Seq::new(32, |i: int| if i < 16 { t2.mem[(frame as int + 0x2a0 + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(t2.ymm, 8u8, u1_v);
    lemma_xmm_eq_ymm_lo(u1, 8u8, u1_v);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0xaa7int, u1.rip, false, 9u8, 2u8, 0x2c0u32);
    let u2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 3) as int], u1, 9usize, false, 9u8, REG_RSP, 0x2c0i64, (frame + 0x2c0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u1, u2, 3);
    let u2_v = Seq::new(32, |i: int| if i < 16 { u1.mem[(frame as int + 0x2c0 + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(u1.ymm, 9u8, u2_v);
    lemma_xmm_eq_ymm_lo(u2, 9u8, u2_v);
    lemma_write_ymm_preserves_other_xmm(u1, u2, 9u8, u2_v, 8u8);
    lemma_decode_mov_abs_ri64(code, 0xab0int, u2.rip, REG_RAX, 0x3320_646e_6170_7865u64);
    let u3 = lemma_step_mov_ri(code, code_base, exts[(idx + 4) as int], u2, 10usize, Width::W64, true, REG_RAX, 0x3320_646e_6170_7865u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u2, u3, 4);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(u3, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0xabaint, u3.rip, true, 4u8, REG_RAX);
    let u4 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 5) as int], u3, 5usize, 4u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u3, u4, 5);
    let u4_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x3320_646e_6170_7865u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(u3.ymm, 4u8, u4_v);
    lemma_decode_mov_abs_ri64(code, 0xabfint, u4.rip, REG_RAX, 0x6b20_6574_7962_2d32u64);
    let u5 = lemma_step_mov_ri(code, code_base, exts[(idx + 6) as int], u4, 10usize, Width::W64, true, REG_RAX, 0x6b20_6574_7962_2d32u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u4, u5, 6);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(u5, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0xac9int, u5.rip, true, 0u8, REG_RAX);
    let u6 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 7) as int], u5, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u5, u6, 7);
    let u6_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x6b20_6574_7962_2d32u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(u5.ymm, 0u8, u6_v);
    lemma_read_write_ymm_diff(u5.ymm, 0u8, 4u8, u6_v);
    lemma_decode_vex2_bin_rr(code, 0xaceint, u6.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 4u8, 4u8, 0u8);
    let u7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 8) as int], u6, 4usize, SimdAluOp::Vpunpcklqdq, false, 4u8, 4u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u6, u7, 8);
    let u7_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(u6, 4u8), spec_ymm(u6, 0u8)), false);
    lemma_read_write_ymm_same(u6.ymm, 4u8, u7_v);
    lemma_xmm_eq_ymm_lo(u7, 4u8, u7_v);
    lemma_mem_range_readable_subrange(u7, key_ptr, 32, key_ptr, 16);
    lemma_mem_range_readable_subrange(u7, key_ptr, 32, (key_ptr + 16) as u64, 16);
    assert(key_ptr.wrapping_add(0u64) == key_ptr);
    lemma_decode_vex2_vmovdqu_load_base(code, 0xad2int, u7.rip, false, 5u8, REG_RCX, 0u8, 0u32);
    let u8_s = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 9) as int], u7, 4usize, false, 5u8, REG_RCX, 0i64, key_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u7, u8_s, 9);
    let u8_v = Seq::new(32, |i: int| if i < 16 { u7.mem[(key_ptr as int + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(u7.ymm, 5u8, u8_v);
    lemma_xmm_eq_ymm_lo(u8_s, 5u8, u8_v);
    lemma_decode_vex2_vmovdqu_load_base(code, 0xad6int, u8_s.rip, false, 6u8, REG_RCX, 1u8, 16u32);
    let u9 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 10) as int], u8_s, 5usize, false, 6u8, REG_RCX, 16i64, (key_ptr + 16) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u8_s, u9, 10);
    let u9_v = Seq::new(32, |i: int| if i < 16 { u8_s.mem[(key_ptr as int + 16 + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(u8_s.ymm, 6u8, u9_v);
    lemma_xmm_eq_ymm_lo(u9, 6u8, u9_v);
    lemma_mem_range_readable_subrange(u9, nonce_ptr, 12, nonce_ptr, 4);
    lemma_mem_range_readable_subrange(u9, nonce_ptr, 12, (nonce_ptr + 4) as u64, 8);
    assert(nonce_ptr.wrapping_add(0u64) == nonce_ptr);
    lemma_decode_vex_mov_mem_to_xmm(code, 0xadbint, u9.rip, true, false, 0u8, REG_R8, 0u8, 0u32);
    let u10 = lemma_step_vmovd_to_xmm_mem(code, code_base, exts[(idx + 11) as int], u9, 5usize, 0u8, REG_R8, 0i64, nonce_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u9, u10, 11);
    let n0_v = Seq::new(32, |i: int| if i < 4 { u9.mem[(nonce_ptr as int + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(u9.ymm, 0u8, n0_v);
    lemma_xmm_eq_ymm_lo(u10, 0u8, n0_v);
    lemma_decode_vex_mov_mem_to_xmm(code, 0xae0int, u10.rip, true, true, 1u8, REG_R8, 1u8, 4u32);
    let u11 = lemma_step_vmovq_to_xmm_mem(code, code_base, exts[(idx + 12) as int], u10, 6usize, 1u8, REG_R8, 4i64, (nonce_ptr + 4) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u10, u11, 12);
    let n12_v = Seq::new(32, |i: int| if i < 8 { u10.mem[(nonce_ptr as int + 4 + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(u10.ymm, 1u8, n12_v);
    lemma_xmm_eq_ymm_lo(u11, 1u8, n12_v);
    lemma_read_write_ymm_diff(u10.ymm, 1u8, 0u8, n12_v);
    assert forall|r: u8| r == 4u8 || r == 5u8 || r == 6u8 || r == 8u8 || r == 9u8 implies spec_xmm(u11, r) == (
        if r == 4u8 { spec_xmm(u7, 4u8) } else if r == 5u8 { spec_xmm(u8_s, 5u8) } else if r == 6u8 { spec_xmm(u9, 6u8) } else { spec_xmm(u2, r) }
    ) by {
        if r > 4u8 {
            lemma_read_write_ymm_diff(u3.ymm, 4u8, r, u4_v);
            lemma_read_write_ymm_diff(u5.ymm, 0u8, r, u6_v);
            lemma_read_write_ymm_diff(u6.ymm, 4u8, r, u7_v);
        }
        if r > 5u8 {
            lemma_read_write_ymm_diff(u7.ymm, 5u8, r, u8_v);
        }
        if r > 6u8 {
            lemma_read_write_ymm_diff(u8_s.ymm, 6u8, r, u9_v);
        }
        lemma_read_write_ymm_diff(u9.ymm, 0u8, r, n0_v);
        lemma_read_write_ymm_diff(u10.ymm, 1u8, r, n12_v);
    };
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(u11, r) == spec_reg64(s0, r));
    lemma_decode_xor_rr32(code, 0xae6int, u11.rip, REG_RAX, REG_RAX);
    let u12 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 13) as int], u11, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(u11.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, u11, u12, 13);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(u12, r) == spec_reg64(s0, r)) by {
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(u12, r) == spec_reg64(u11, r) by {
            lemma_read_write_reg64_diff(u11.regs, REG_RAX, r, Width::W32, true, 0u64);
        };
    };
    assert(spec_reg64(u12, REG_RSP) == frame
        && (spec_reg64(u12, REG_RDX) & 0xffff_ffffu64) == ctr as u64
        && spec_reg64(u12, REG_R9) == (in_ptr as int + done as int) as u64
        && spec_reg64(u12, REG_R10) == (orig_len - done) as u64
        && spec_reg64(u12, REG_R11) == (out_ptr as int + done as int) as u64);
    assert(spec_xmm(u12, 4u8) =~= spec_words4_to_xmm(0x6170_7865u32, 0x3320_646eu32, 0x7962_2d32u32, 0x6b20_6574u32)) by {
        assert(spec_extract_byte(0x3320_646e_6170_7865u64, 0) == spec_u32_byte(0x6170_7865u32, 0)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 1) == spec_u32_byte(0x6170_7865u32, 1)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 2) == spec_u32_byte(0x6170_7865u32, 2)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 3) == spec_u32_byte(0x6170_7865u32, 3)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 4) == spec_u32_byte(0x3320_646eu32, 0)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 5) == spec_u32_byte(0x3320_646eu32, 1)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 6) == spec_u32_byte(0x3320_646eu32, 2)
            && spec_extract_byte(0x3320_646e_6170_7865u64, 7) == spec_u32_byte(0x3320_646eu32, 3)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 0) == spec_u32_byte(0x7962_2d32u32, 0)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 1) == spec_u32_byte(0x7962_2d32u32, 1)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 2) == spec_u32_byte(0x7962_2d32u32, 2)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 3) == spec_u32_byte(0x7962_2d32u32, 3)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 4) == spec_u32_byte(0x6b20_6574u32, 0)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 5) == spec_u32_byte(0x6b20_6574u32, 1)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 6) == spec_u32_byte(0x6b20_6574u32, 2)
            && spec_extract_byte(0x6b20_6574_7962_2d32u64, 7) == spec_u32_byte(0x6b20_6574u32, 3)) by (bit_vector);
    };
    let n0 = spec_read_u32_le(nonce, 0);
    let n1 = spec_read_u32_le(nonce, 4);
    let n2 = spec_read_u32_le(nonce, 8);
    assert(u9.mem == s0.mem && u10.mem == s0.mem);
    lemma_u32_byte_eq_shift(0u32, 0); lemma_u32_byte_eq_shift(0u32, 1);
    lemma_u32_byte_eq_shift(0u32, 2); lemma_u32_byte_eq_shift(0u32, 3);
    assert(spec_u32_byte(0u32, 0) == 0u8 && spec_u32_byte(0u32, 1) == 0u8
        && spec_u32_byte(0u32, 2) == 0u8 && spec_u32_byte(0u32, 3) == 0u8) by (bit_vector);
    assert(spec_xmm(u12, 0u8) =~= spec_words4_to_xmm(n0, 0u32, 0u32, 0u32)) by {
        assert(spec_xmm(u12, 0u8) == spec_xmm(u11, 0u8));
        assert(spec_xmm(u11, 0u8) == spec_xmm(u10, 0u8));
        lemma_read_u32_le_bytes(nonce, 0);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(u10, 0u8)[i] == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32)[i] by {
            assert(spec_xmm(u10, 0u8)[i] == n0_v[i]);
            if i < 4 {
                assert(u9.mem[(nonce_ptr as int + i) as u64] == nonce[i]);
                assert(n0_v[i] == nonce[i]);
                if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
            } else {
                assert(n0_v[i] == 0u8);
                if i % 4 == 0 {} else if i % 4 == 1 {} else if i % 4 == 2 {} else {}
            }
        };
    };
    assert(spec_xmm(u12, 1u8) =~= spec_words4_to_xmm(n1, n2, 0u32, 0u32)) by {
        assert(spec_xmm(u12, 1u8) == spec_xmm(u11, 1u8));
        lemma_read_u32_le_bytes(nonce, 4);
        lemma_read_u32_le_bytes(nonce, 8);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(u11, 1u8)[i] == spec_words4_to_xmm(n1, n2, 0u32, 0u32)[i] by {
            assert(spec_xmm(u11, 1u8)[i] == n12_v[i]);
            if i < 8 {
                assert(u10.mem[(nonce_ptr as int + 4 + i) as u64] == nonce[4 + i]);
                assert(n12_v[i] == nonce[4 + i]);
                if i < 4 {
                    if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
                } else {
                    if i == 4 {} else if i == 5 {} else if i == 6 {} else {}
                }
            } else {
                assert(n12_v[i] == 0u8);
                if i % 4 == 0 {} else if i % 4 == 1 {} else if i % 4 == 2 {} else {}
            }
        };
    };
    assert(spec_xmm(u12, 5u8) =~= Seq::new(16, |i: int| key[i])) by {
        assert(u7.mem == s0.mem);
        assert forall|i: int| 0 <= i < 16 implies #[trigger] u7.mem[(key_ptr as int + i) as u64] == key[i] by {};
    };
    assert(spec_xmm(u12, 6u8) =~= Seq::new(16, |i: int| key[16 + i])) by {
        assert(u8_s.mem == s0.mem);
        assert forall|i: int| 0 <= i < 16 implies #[trigger] u8_s.mem[(key_ptr as int + 16 + i) as u64] == key[16 + i] by {};
    };
    assert(spec_xmm(u12, 8u8) == spec_rot16_mask16() && spec_xmm(u12, 9u8) == spec_rot8_mask16()) by {
        assert(u12.ymm == u11.ymm);
        assert(spec_xmm(u11, 8u8) == spec_xmm(u2, 8u8));
        assert(spec_xmm(u11, 9u8) == spec_xmm(u2, 9u8));
    };
    let sf = lemma_cc_loop1_iter(
        code, code_base, exts, idx + 14, u12, in_ptr, out_ptr, done, orig_len, ctr, start_ctr,
        frame, key, nonce, n0, n1, n2,
    );
    let r = orig_len - done;
    let q1 = r / 64;
    let rem = r % 64;
    let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
    lemma_exec_seq(code, code_base, exts, idx, s0, u12, sf, 14, (q1 * 432 + tail) as nat);
    sf
}

/// First 3 instructions of the 1-block loop (`0xae8..0xaf4`): build `xmm7 = (ctr, n0, n1, n2)`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_build_xmm7(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    ctr: u32,
    n0: u32,
    n1: u32,
    n2: u32,
) -> (p3: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 3,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xae8u64),
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(n1, n2, 0u32, 0u32),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(p3),
        p3.regs == s0.regs,
        p3.mem == s0.mem,
        p3.ymm.len() == 512,
        p3.rip == code_base.wrapping_add(0xaf4u64),
        spec_perms_eq(s0, p3),
        spec_xmm(p3, 7u8) == spec_words4_to_xmm(ctr, n0, n1, n2),
        forall|r: u8| 0 <= r < 16u8 && r != 7u8 ==> spec_xmm(p3, r) == spec_xmm(s0, r),
{
    lemma_cc_vex_bits();
    assert(code[0xae8] == 0xc5u8 && code[0xae9] == 0xf9u8 && code[0xaea] == 0x6eu8 && code[0xaeb] == 0xfau8 && code[0xaec] == 0xc5u8 && code[0xaed] == 0xc1u8 && code[0xaee] == 0x62u8 && code[0xaef] == 0xf8u8 && code[0xaf0] == 0xc5u8 && code[0xaf1] == 0xc1u8 && code[0xaf2] == 0x6cu8 && code[0xaf3] == 0xf9u8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0xae8int, s0.rip, false, 7u8, REG_RDX);
    let p1 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[idx as int], s0, 4usize, 7u8, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, p1, 0);
    let p1_v = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s0, REG_RDX) & 0xffff_ffffu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s0.ymm, 7u8, p1_v);
    lemma_xmm_eq_ymm_lo(p1, 7u8, p1_v);
    lemma_read_write_ymm_diff(s0.ymm, 7u8, 0u8, p1_v);
    lemma_read_write_ymm_diff(s0.ymm, 7u8, 1u8, p1_v);
    assert(spec_u32_byte(0u32, 0) == 0u8 && spec_u32_byte(0u32, 1) == 0u8
        && spec_u32_byte(0u32, 2) == 0u8 && spec_u32_byte(0u32, 3) == 0u8) by (bit_vector);
    assert(spec_xmm(p1, 7u8) =~= spec_words4_to_xmm(ctr, 0u32, 0u32, 0u32)) by {
        let rdx = spec_reg64(s0, REG_RDX) & 0xffff_ffffu64;
        lemma_u32_byte_eq_shift(ctr, 0);
        lemma_u32_byte_eq_shift(ctr, 1);
        lemma_u32_byte_eq_shift(ctr, 2);
        lemma_u32_byte_eq_shift(ctr, 3);
        assert((rdx & 0xffu64) as u8 == ((ctr >> 0u32) & 0xffu32) as u8
            && ((rdx >> 8u64) & 0xffu64) as u8 == ((ctr >> 8u32) & 0xffu32) as u8
            && ((rdx >> 16u64) & 0xffu64) as u8 == ((ctr >> 16u32) & 0xffu32) as u8
            && ((rdx >> 24u64) & 0xffu64) as u8 == ((ctr >> 24u32) & 0xffu32) as u8) by (bit_vector)
            requires rdx == ctr as u64;
        assert(spec_extract_byte(rdx, 0) == spec_u32_byte(ctr, 0)
            && spec_extract_byte(rdx, 1) == spec_u32_byte(ctr, 1)
            && spec_extract_byte(rdx, 2) == spec_u32_byte(ctr, 2)
            && spec_extract_byte(rdx, 3) == spec_u32_byte(ctr, 3));
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(p1, 7u8)[i] == spec_words4_to_xmm(ctr, 0u32, 0u32, 0u32)[i] by {
            assert(spec_xmm(p1, 7u8)[i] == p1_v[i]);
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {}
            else {
                assert(p1_v[i] == 0u8);
                if i % 4 == 0 {} else if i % 4 == 1 {} else if i % 4 == 2 {} else {}
            }
        };
    };
    lemma_decode_vex2_bin_rr(code, 0xaecint, p1.rip, 0x62u8, SimdAluOp::Vpunpckldq, false, 7u8, 7u8, 0u8);
    let p2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], p1, 4usize, SimdAluOp::Vpunpckldq, false, 7u8, 7u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p1, p2, 1);
    let p2_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpckldq, spec_ymm(p1, 7u8), spec_ymm(p1, 0u8)), false);
    lemma_read_write_ymm_same(p1.ymm, 7u8, p2_v);
    lemma_xmm_eq_ymm_lo(p2, 7u8, p2_v);
    lemma_read_write_ymm_diff(p1.ymm, 7u8, 1u8, p2_v);
    assert(spec_xmm(p2, 7u8) =~= spec_words4_to_xmm(ctr, n0, 0u32, 0u32)) by {
        assert(spec_xmm(p1, 0u8) == spec_xmm(s0, 0u8));
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(p2, 7u8)[i] == spec_words4_to_xmm(ctr, n0, 0u32, 0u32)[i] by {
            assert(spec_xmm(p2, 7u8)[i] == p2_v[i]);
            assert(p2_v[i] == uws_x86_ct::isa::simd::spec_eval_simd_bin_byte(SimdAluOp::Vpunpckldq, spec_ymm(p1, 7u8), spec_ymm(p1, 0u8), i));
            if i < 4 {
                assert(p2_v[i] == spec_ymm(p1, 7u8)[i]);
                assert(spec_ymm(p1, 7u8)[i] == spec_xmm(p1, 7u8)[i]);
            } else if i < 8 {
                assert(p2_v[i] == spec_ymm(p1, 0u8)[i - 4]);
                assert(spec_ymm(p1, 0u8)[i - 4] == spec_xmm(p1, 0u8)[i - 4]);
            } else if i < 12 {
                assert(p2_v[i] == spec_ymm(p1, 7u8)[i - 4]);
                assert(spec_ymm(p1, 7u8)[i - 4] == spec_xmm(p1, 7u8)[i - 4]);
            } else {
                assert(p2_v[i] == spec_ymm(p1, 0u8)[i - 8]);
                assert(spec_ymm(p1, 0u8)[i - 8] == spec_xmm(p1, 0u8)[i - 8]);
            }
        };
    };
    lemma_decode_vex2_bin_rr(code, 0xaf0int, p2.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 7u8, 7u8, 1u8);
    let p3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], p2, 4usize, SimdAluOp::Vpunpcklqdq, false, 7u8, 7u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p2, p3, 2);
    let p3_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(p2, 7u8), spec_ymm(p2, 1u8)), false);
    lemma_read_write_ymm_same(p2.ymm, 7u8, p3_v);
    lemma_xmm_eq_ymm_lo(p3, 7u8, p3_v);
    assert(spec_xmm(p3, 7u8) =~= spec_words4_to_xmm(ctr, n0, n1, n2)) by {
        assert(spec_xmm(p2, 1u8) == spec_xmm(s0, 1u8));
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(p3, 7u8)[i] == spec_words4_to_xmm(ctr, n0, n1, n2)[i] by {
            assert(spec_xmm(p3, 7u8)[i] == p3_v[i]);
            assert(p3_v[i] == uws_x86_ct::isa::simd::spec_eval_simd_bin_byte(SimdAluOp::Vpunpcklqdq, spec_ymm(p2, 7u8), spec_ymm(p2, 1u8), i));
            if i < 8 {
                assert(p3_v[i] == spec_ymm(p2, 7u8)[i]);
                assert(spec_ymm(p2, 7u8)[i] == spec_xmm(p2, 7u8)[i]);
            } else {
                assert(p3_v[i] == spec_ymm(p2, 1u8)[i - 8]);
                assert(spec_ymm(p2, 1u8)[i - 8] == spec_xmm(p2, 1u8)[i - 8]);
            }
        };
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != 7u8 implies spec_xmm(p3, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, 7u8, r, p1_v);
        lemma_read_write_ymm_diff(p1.ymm, 7u8, r, p2_v);
        lemma_read_write_ymm_diff(p2.ymm, 7u8, r, p3_v);
    };
    p3
}

/// First 10 instructions of the 1-block loop (`0xae8..0xb1b`): build `xmm7`, spill `xmm0/1`, copy `xmm4..7 -> xmm0..3`, `mov eax, 10`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_prep(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
    n0: u32,
    n1: u32,
    n2: u32,
) -> (p10: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 10,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xae8u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        key.len() == 32 && nonce.len() == 12,
        n0 == spec_read_u32_le(nonce, 0) && n1 == spec_read_u32_le(nonce, 4) && n2 == spec_read_u32_le(nonce, 8),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(n1, n2, 0u32, 0u32),
        spec_xmm(s0, 4u8) == spec_words4_to_xmm(0x6170_7865u32, 0x3320_646eu32, 0x7962_2d32u32, 0x6b20_6574u32),
        spec_xmm(s0, 5u8) == Seq::new(16, |i: int| key[i]),
        spec_xmm(s0, 6u8) == Seq::new(16, |i: int| key[16 + i]),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        ({
            let init = spec_chacha20_init(key, ctr, nonce);
            spec_exec_n_from(code, code_base, exts, idx, s0, 10) == Some(p10)
                && p10.regs.len() == 128
                && p10.ymm.len() == 512
                && p10.rip == code_base.wrapping_add(0xb1bu64)
                && spec_perms_eq(s0, p10)
                && (spec_reg64(p10, REG_RAX) & 0xffff_ffffu64) == 10u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(p10, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside(s0.mem, p10.mem, (frame + 0x300) as u64, 0x20)
                && spec_mem_bytes(p10.mem, (frame + 0x300) as u64, 16) == spec_xmm(s0, 0u8)
                && spec_mem_bytes(p10.mem, (frame + 0x310) as u64, 16) == spec_xmm(s0, 1u8)
                && spec_xmm(p10, 0u8) == spec_words4_to_xmm(init[0], init[1], init[2], init[3])
                && spec_xmm(p10, 1u8) == spec_words4_to_xmm(init[4], init[5], init[6], init[7])
                && spec_xmm(p10, 2u8) == spec_words4_to_xmm(init[8], init[9], init[10], init[11])
                && spec_xmm(p10, 3u8) == spec_words4_to_xmm(init[12], init[13], init[14], init[15])
                && spec_xmm(p10, 4u8) == spec_xmm(s0, 4u8)
                && spec_xmm(p10, 5u8) == spec_xmm(s0, 5u8)
                && spec_xmm(p10, 6u8) == spec_xmm(s0, 6u8)
                && spec_xmm(p10, 4u8) == spec_xmm(p10, 0u8)
                && spec_xmm(p10, 5u8) == spec_xmm(p10, 1u8)
                && spec_xmm(p10, 6u8) == spec_xmm(p10, 2u8)
                && spec_xmm(p10, 7u8) == spec_xmm(p10, 3u8)
                && spec_xmm(p10, 8u8) == spec_rot16_mask16()
                && spec_xmm(p10, 9u8) == spec_rot8_mask16()
        }),
{
    let init = spec_chacha20_init(key, ctr, nonce);
    lemma_cc_vex_bits();
    assert(code[0xaf4] == 0xc5u8 && code[0xaf5] == 0xfau8 && code[0xaf6] == 0x7fu8 && code[0xaf7] == 0x84u8 && code[0xaf8] == 0x24u8 && code[0xaf9] == 0x00u8 && code[0xafa] == 0x03u8 && code[0xafb] == 0x00u8 && code[0xafc] == 0x00u8 && code[0xafd] == 0xc5u8 && code[0xafe] == 0xfau8 && code[0xaff] == 0x7fu8 && code[0xb00] == 0x8cu8 && code[0xb01] == 0x24u8 && code[0xb02] == 0x10u8 && code[0xb03] == 0x03u8 && code[0xb04] == 0x00u8 && code[0xb05] == 0x00u8 && code[0xb06] == 0xc5u8 && code[0xb07] == 0xf9u8 && code[0xb08] == 0x6fu8 && code[0xb09] == 0xc4u8 && code[0xb0a] == 0xc5u8 && code[0xb0b] == 0xf9u8 && code[0xb0c] == 0x6fu8 && code[0xb0d] == 0xcdu8 && code[0xb0e] == 0xc5u8 && code[0xb0f] == 0xf9u8 && code[0xb10] == 0x6fu8 && code[0xb11] == 0xd6u8 && code[0xb12] == 0xc5u8 && code[0xb13] == 0xf9u8 && code[0xb14] == 0x6fu8 && code[0xb15] == 0xdfu8 && code[0xb16] == 0xb8u8 && code[0xb17] == 0x0au8 && code[0xb18] == 0x00u8 && code[0xb19] == 0x00u8 && code[0xb1a] == 0x00u8);
    let p3 = lemma_cc_loop1_build_xmm7(code, code_base, exts, idx, s0, ctr, n0, n1, n2);
    lemma_mem_range_writable_subrange(p3, frame, 1384nat, (frame + 0x300) as u64, 16);
    lemma_mem_range_no_sink_subrange(p3, frame, 1384nat, (frame + 0x300) as u64, 16);
    lemma_mem_range_writable_subrange(p3, frame, 1384nat, (frame + 0x310) as u64, 16);
    lemma_mem_range_no_sink_subrange(p3, frame, 1384nat, (frame + 0x310) as u64, 16);
    lemma_sext_u32_small_eq(0x300u32);
    lemma_sext_u32_small_eq(0x310u32);
    assert(
        (0x300u32 & 0xffu32) as u8 == 0x00u8 && ((0x300u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x300u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x300u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x310u32 & 0xffu32) as u8 == 0x10u8 && ((0x310u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x310u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x310u32 >> 24u32) & 0xffu32) as u8 == 0u8
    ) by (bit_vector);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xaf4int, p3.rip, false, 0u8, 2u8, 0x300u32);
    let p4 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], p3, 9usize, false, REG_RSP, 0x300i64, 0u8, (frame + 0x300) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p3, p4, 3);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xafdint, p4.rip, false, 1u8, 2u8, 0x310u32);
    let p5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], p4, 9usize, false, REG_RSP, 0x310i64, 1u8, (frame + 0x310) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p4, p5, 4);
    lemma_decode_vex2_vmovdqa_rr(code, 0xb06int, p5.rip, false, 0u8, 4u8);
    let p6 = lemma_step_vmovdqa_rr(code, code_base, exts[(idx + 5) as int], p5, 4usize, false, 0u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p5, p6, 5);
    let p6_v = spec_zero_upper_32(spec_ymm(p5, 4u8), false);
    lemma_read_write_ymm_same(p5.ymm, 0u8, p6_v);
    lemma_xmm_eq_ymm_lo(p6, 0u8, p6_v);
    lemma_decode_vex2_vmovdqa_rr(code, 0xb0aint, p6.rip, false, 1u8, 5u8);
    let p7 = lemma_step_vmovdqa_rr(code, code_base, exts[(idx + 6) as int], p6, 4usize, false, 1u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p6, p7, 6);
    let p7_v = spec_zero_upper_32(spec_ymm(p6, 5u8), false);
    lemma_read_write_ymm_same(p6.ymm, 1u8, p7_v);
    lemma_xmm_eq_ymm_lo(p7, 1u8, p7_v);
    lemma_decode_vex2_vmovdqa_rr(code, 0xb0eint, p7.rip, false, 2u8, 6u8);
    let p8 = lemma_step_vmovdqa_rr(code, code_base, exts[(idx + 7) as int], p7, 4usize, false, 2u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p7, p8, 7);
    let p8_v = spec_zero_upper_32(spec_ymm(p7, 6u8), false);
    lemma_read_write_ymm_same(p7.ymm, 2u8, p8_v);
    lemma_xmm_eq_ymm_lo(p8, 2u8, p8_v);
    lemma_decode_vex2_vmovdqa_rr(code, 0xb12int, p8.rip, false, 3u8, 7u8);
    let p9 = lemma_step_vmovdqa_rr(code, code_base, exts[(idx + 8) as int], p8, 4usize, false, 3u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p8, p9, 8);
    let p9_v = spec_zero_upper_32(spec_ymm(p8, 7u8), false);
    lemma_read_write_ymm_same(p8.ymm, 3u8, p9_v);
    lemma_xmm_eq_ymm_lo(p9, 3u8, p9_v);
    assert forall|r: u8| 4 <= r < 16u8 && r != 7u8 implies spec_xmm(p9, r) == spec_xmm(p5, r) by {
        lemma_read_write_ymm_diff(p5.ymm, 0u8, r, p6_v);
        lemma_read_write_ymm_diff(p6.ymm, 1u8, r, p7_v);
        lemma_read_write_ymm_diff(p7.ymm, 2u8, r, p8_v);
        lemma_read_write_ymm_diff(p8.ymm, 3u8, r, p9_v);
    };
    assert(spec_xmm(p9, 0u8) == spec_xmm(p5, 4u8)
        && spec_xmm(p9, 1u8) == spec_xmm(p5, 5u8)
        && spec_xmm(p9, 2u8) == spec_xmm(p5, 6u8)
        && spec_xmm(p9, 3u8) == spec_xmm(p5, 7u8)) by {
        lemma_read_write_ymm_diff(p5.ymm, 0u8, 5u8, p6_v);
        lemma_read_write_ymm_diff(p5.ymm, 0u8, 6u8, p6_v);
        lemma_read_write_ymm_diff(p6.ymm, 1u8, 6u8, p7_v);
        lemma_read_write_ymm_diff(p5.ymm, 0u8, 7u8, p6_v);
        lemma_read_write_ymm_diff(p6.ymm, 1u8, 7u8, p7_v);
        lemma_read_write_ymm_diff(p7.ymm, 2u8, 7u8, p8_v);
        lemma_read_write_ymm_diff(p6.ymm, 1u8, 0u8, p7_v);
        lemma_read_write_ymm_diff(p7.ymm, 2u8, 0u8, p8_v);
        lemma_read_write_ymm_diff(p8.ymm, 3u8, 0u8, p9_v);
        lemma_read_write_ymm_diff(p7.ymm, 2u8, 1u8, p8_v);
        lemma_read_write_ymm_diff(p8.ymm, 3u8, 1u8, p9_v);
        lemma_read_write_ymm_diff(p8.ymm, 3u8, 2u8, p9_v);
    };
    assert(spec_xmm(p9, 7u8) == spec_xmm(p5, 7u8)) by {
        lemma_read_write_ymm_diff(p5.ymm, 0u8, 7u8, p6_v);
        lemma_read_write_ymm_diff(p6.ymm, 1u8, 7u8, p7_v);
        lemma_read_write_ymm_diff(p7.ymm, 2u8, 7u8, p8_v);
        lemma_read_write_ymm_diff(p8.ymm, 3u8, 7u8, p9_v);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, 0xb17int) == Some((10u32, 0xb1busize))) by {
        assert((0x0au32 | (0u32 << 8u32) | (0u32 << 16u32) | (0u32 << 24u32)) == 10u32) by (bit_vector);
    };
    lemma_decode_mov_ri32(code, 0xb16int, p9.rip, REG_RAX, 10u32);
    let p10 = lemma_step_mov_ri(code, code_base, exts[(idx + 9) as int], p9, 5usize, Width::W32, true, REG_RAX, 10u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, p9, p10, 9);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(p10, r) == spec_reg64(s0, r)) by {
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(p10, r) == spec_reg64(p9, r) by {
            lemma_read_write_reg64_diff(p9.regs, REG_RAX, r, Width::W32, true, 10u64);
        };
    };
    assert(spec_xmm(p10, 0u8) == spec_words4_to_xmm(init[0], init[1], init[2], init[3])
        && spec_xmm(p10, 1u8) == spec_words4_to_xmm(init[4], init[5], init[6], init[7])
        && spec_xmm(p10, 2u8) == spec_words4_to_xmm(init[8], init[9], init[10], init[11])
        && spec_xmm(p10, 3u8) == spec_words4_to_xmm(init[12], init[13], init[14], init[15])) by {
        lemma_read_u32_le_bytes(key, 0); lemma_read_u32_le_bytes(key, 4);
        lemma_read_u32_le_bytes(key, 8); lemma_read_u32_le_bytes(key, 12);
        lemma_read_u32_le_bytes(key, 16); lemma_read_u32_le_bytes(key, 20);
        lemma_read_u32_le_bytes(key, 24); lemma_read_u32_le_bytes(key, 28);
        assert(spec_xmm(p10, 1u8) =~= spec_words4_to_xmm(init[4], init[5], init[6], init[7]));
        assert(spec_xmm(p10, 2u8) =~= spec_words4_to_xmm(init[8], init[9], init[10], init[11]));
    };
    assert(spec_mem_bytes(p10.mem, (frame + 0x300) as u64, 16) =~= spec_xmm(s0, 0u8)) by {
        lemma_mem_bytes_eq_of_outside(p4.mem, p5.mem, (frame + 0x310) as u64, 16, (frame + 0x300) as u64, 16);
    };
    assert(spec_mem_bytes(p10.mem, (frame + 0x310) as u64, 16) =~= spec_xmm(s0, 1u8));
    lemma_mem_eq_outside_mono(p3.mem, p4.mem, (frame + 0x300) as u64, 16, (frame + 0x300) as u64, 0x20);
    lemma_mem_eq_outside_mono(p4.mem, p5.mem, (frame + 0x310) as u64, 16, (frame + 0x300) as u64, 0x20);
    lemma_mem_eq_outside_trans(p3.mem, p4.mem, p5.mem, (frame + 0x300) as u64, 0x20);
    p10
}

proof fn lemma_cc_u32_byte_eq_le_byte(sum_w: u32, b_idx: int)
    requires 0 <= b_idx < 4,
    ensures spec_u32_byte(sum_w, b_idx) == uws_tls::aead::spec_u32_le_byte(sum_w, b_idx),
{
    lemma_u32_byte_eq_shift(sum_w, b_idx);
    if b_idx == 0 {
        assert((sum_w >> 0u32) == sum_w) by (bit_vector);
    } else if b_idx == 1 {
        assert((1 * 8) as u32 == 8u32);
    } else if b_idx == 2 {
        assert((2 * 8) as u32 == 16u32);
    } else {
        assert((3 * 8) as u32 == 24u32);
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_xmm_eq_block(
    s: SpecConcreteState,
    key: Seq<u8>,
    ctr: u32,
    nonce: Seq<u8>,
)
    requires
        s.ymm.len() == 512,
        key.len() == 32 && nonce.len() == 12,
        ({
            let init = spec_chacha20_init(key, ctr, nonce);
            let wf = spec_chacha20_rounds_from(init, 0);
            wf.len() == 16 && init.len() == 16
                && spec_xmm(s, 0u8) == spec_words4_to_xmm(spec_u32_add(wf[0], init[0]), spec_u32_add(wf[1], init[1]), spec_u32_add(wf[2], init[2]), spec_u32_add(wf[3], init[3]))
                && spec_xmm(s, 1u8) == spec_words4_to_xmm(spec_u32_add(wf[4], init[4]), spec_u32_add(wf[5], init[5]), spec_u32_add(wf[6], init[6]), spec_u32_add(wf[7], init[7]))
                && spec_xmm(s, 2u8) == spec_words4_to_xmm(spec_u32_add(wf[8], init[8]), spec_u32_add(wf[9], init[9]), spec_u32_add(wf[10], init[10]), spec_u32_add(wf[11], init[11]))
                && spec_xmm(s, 3u8) == spec_words4_to_xmm(spec_u32_add(wf[12], init[12]), spec_u32_add(wf[13], init[13]), spec_u32_add(wf[14], init[14]), spec_u32_add(wf[15], init[15]))
        }),
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_xmm(s, l as u8) == Seq::new(16, |i: int| spec_chacha20_block(key, ctr, nonce)[l * 16 + i]),
{
    let init = spec_chacha20_init(key, ctr, nonce);
    let wf = spec_chacha20_rounds_from(init, 0);
    let ks = spec_chacha20_block(key, ctr, nonce);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_xmm(s, l as u8) == Seq::new(16, |i: int| ks[l * 16 + i]) by {
        assert forall|i: int| 0 <= i < 16 implies #[trigger] spec_xmm(s, l as u8)[i] == ks[l * 16 + i] by {
            let k = l * 16 + i;
            let w_idx = k / 4;
            let b_idx = k % 4;
            let sum_w = spec_u32_add(wf[w_idx], init[w_idx]);
            lemma_cc_u32_byte_eq_le_byte(sum_w, b_idx);
        };
        assert(spec_xmm(s, l as u8) =~= Seq::new(16, |i: int| ks[l * 16 + i]));
    };
}

proof fn lemma_cc_rounds_from_len(w: Seq<u32>, r_done: nat)
    requires
        w.len() == 16,
        0 <= r_done <= 10,
    ensures
        spec_chacha20_rounds_from(w, r_done).len() == 16,
    decreases 10 - r_done,
{
    if r_done == 10 {
        assert(spec_chacha20_rounds_from(w, 10) == w) by {
            reveal(spec_chacha20_rounds_from);
        };
    } else {
        let w1 = spec_chacha20_double_round(w);
        assert(w1.len() == 16) by {
            reveal(spec_chacha20_double_round);
            reveal(spec_quarter_round);
        };
        assert(spec_chacha20_rounds_from(w, r_done) == spec_chacha20_rounds_from(w1, r_done + 1)) by {
            reveal(spec_chacha20_rounds_from);
        };
        lemma_cc_rounds_from_len(w1, r_done + 1);
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_vpaddd_step(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    off: int,
    dst: u8,
    src2: u8,
    a0: u32, a1: u32, a2: u32, a3: u32,
    b0: u32, b1: u32, b2: u32, b3: u32,
) -> (s1: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        dst < 4u8 && src2 == dst + 4u8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_xmm(s0, dst) == spec_words4_to_xmm(a0, a1, a2, a3),
        spec_xmm(s0, src2) == spec_words4_to_xmm(b0, b1, b2, b3),
        code[off] == 0xc5u8,
        code[off + 1] == (0xf9u8 - (dst * 8u8) as u8),
        code[off + 2] == 0xfeu8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src2),
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs == s0.regs && s1.mem == s0.mem && s1.ymm.len() == 512,
        s1.rip == code_base.wrapping_add((off + 4) as u64),
        spec_perms_eq(s0, s1),
        spec_xmm(s1, dst) == spec_words4_to_xmm(spec_u32_add(a0, b0), spec_u32_add(a1, b1), spec_u32_add(a2, b2), spec_u32_add(a3, b3)),
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_xmm(s1, r) == spec_xmm(s0, r),
{
    assert((0x81u8 | ((dst ^ 0x0fu8) << 3u8) | 0u8) == (0xf9u8 - (dst * 8u8) as u8)) by (bit_vector)
        requires dst < 4u8;
    lemma_decode_vex2_bin_rr(code, off, s0.rip, 0xfeu8, SimdAluOp::Vpaddd, false, dst, dst, src2);
    let s1 = lemma_step_simd_bin_rr(code, code_base, ext, s0, 4usize, SimdAluOp::Vpaddd, false, dst, dst, src2);
    let fv = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s0, dst), spec_ymm(s0, src2)), false);
    lemma_read_write_ymm_same(s0.ymm, dst, fv);
    lemma_xmm_eq_ymm_lo(s1, dst, fv);
    lemma_vpaddd_4(a0, a1, a2, a3, b0, b1, b2, b3);
    assert(spec_ymm(s0, dst).subrange(0, 16) == spec_words4_to_xmm(a0, a1, a2, a3));
    assert(spec_ymm(s0, src2).subrange(0, 16) == spec_words4_to_xmm(b0, b1, b2, b3));
    assert(fv.subrange(0, 16) =~= Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_pad_zero_32(spec_words4_to_xmm(a0, a1, a2, a3)), spec_pad_zero_32(spec_words4_to_xmm(b0, b1, b2, b3)))[i]));
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, dst, r, fv);
    };
    s1
}

/// Feedforward + length check (`0xbcd..0xbe3 / 0xc3c`, `6` insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_ff_and_cmp(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    d_end: SpecConcreteState,
    r_left: nat,
    ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (c2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 < r_left <= 0x1000_0000,
        exts.len() >= idx + 6,
        d_end.regs.len() == 128 && d_end.ymm.len() == 512,
        d_end.rip == code_base.wrapping_add(0xbcdu64),
        spec_reg64(d_end, REG_RSP) == frame,
        spec_reg64(d_end, REG_R10) == r_left as u64,
        key.len() == 32 && nonce.len() == 12,
        ({
            let init = spec_chacha20_init(key, ctr, nonce);
            let wf = spec_chacha20_rounds_from(init, 0);
            spec_xmm(d_end, 0u8) == spec_words4_to_xmm(wf[0], wf[1], wf[2], wf[3])
                && spec_xmm(d_end, 1u8) == spec_words4_to_xmm(wf[4], wf[5], wf[6], wf[7])
                && spec_xmm(d_end, 2u8) == spec_words4_to_xmm(wf[8], wf[9], wf[10], wf[11])
                && spec_xmm(d_end, 3u8) == spec_words4_to_xmm(wf[12], wf[13], wf[14], wf[15])
                && spec_xmm(d_end, 4u8) == spec_words4_to_xmm(init[0], init[1], init[2], init[3])
                && spec_xmm(d_end, 5u8) == spec_words4_to_xmm(init[4], init[5], init[6], init[7])
                && spec_xmm(d_end, 6u8) == spec_words4_to_xmm(init[8], init[9], init[10], init[11])
                && spec_xmm(d_end, 7u8) == spec_words4_to_xmm(init[12], init[13], init[14], init[15])
        }),
    ensures
        ({
            let ks = spec_chacha20_block(key, ctr, nonce);
            spec_exec_n_from(code, code_base, exts, idx, d_end, 6) == Some(c2)
                && c2.regs == d_end.regs && c2.mem == d_end.mem
                && c2.ymm.len() == 512
                && c2.rip == code_base.wrapping_add(if r_left < 64 { 0xc3cu64 } else { 0xbe3u64 })
                && spec_perms_eq(d_end, c2)
                && (forall|r: u8| 4 <= r < 16u8 && r != 10u8 ==> spec_xmm(c2, r) == spec_xmm(d_end, r))
                && (forall|l: int| 0 <= l < 4 ==> #[trigger] spec_xmm(c2, l as u8) == Seq::new(16, |i: int| ks[l * 16 + i]))
        }),
{
    let init = spec_chacha20_init(key, ctr, nonce);
    let wf = spec_chacha20_rounds_from(init, 0);
    lemma_cc_vex_bits();
    assert(code[0xbcd] == 0xc5u8 && code[0xbce] == 0xf9u8 && code[0xbcf] == 0xfeu8 && code[0xbd0] == 0xc4u8 && code[0xbd1] == 0xc5u8 && code[0xbd2] == 0xf1u8 && code[0xbd3] == 0xfeu8 && code[0xbd4] == 0xcdu8 && code[0xbd5] == 0xc5u8 && code[0xbd6] == 0xe9u8 && code[0xbd7] == 0xfeu8 && code[0xbd8] == 0xd6u8 && code[0xbd9] == 0xc5u8 && code[0xbda] == 0xe1u8 && code[0xbdb] == 0xfeu8 && code[0xbdc] == 0xdfu8 && code[0xbdd] == 0x49u8 && code[0xbde] == 0x83u8 && code[0xbdf] == 0xfau8 && code[0xbe0] == 0x40u8 && code[0xbe1] == 0x72u8 && code[0xbe2] == 0x59u8);
    lemma_cc_sext_u8_small_eq(0x59u8);
    assert(code_base.wrapping_add(0xbe1u64).wrapping_add(2u64).wrapping_add(0x59u64) == code_base.wrapping_add(0xc3cu64)) by (bit_vector);
    assert(init.len() == 16) by {
        reveal(spec_chacha20_init);
    };
    lemma_cc_rounds_from_len(init, 0);
    assert(spec_modrm_byte(3u8, 0u8, 4u8) == 0xc4u8 && spec_modrm_byte(3u8, 1u8, 5u8) == 0xcdu8
        && spec_modrm_byte(3u8, 2u8, 6u8) == 0xd6u8 && spec_modrm_byte(3u8, 3u8, 7u8) == 0xdfu8);
    let f1 = lemma_cc_loop1_vpaddd_step(code, code_base, exts[idx as int], d_end, 0xbcdint, 0u8, 4u8, wf[0], wf[1], wf[2], wf[3], init[0], init[1], init[2], init[3]);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, d_end, f1, 0);
    let f2 = lemma_cc_loop1_vpaddd_step(code, code_base, exts[(idx + 1) as int], f1, 0xbd1int, 1u8, 5u8, wf[4], wf[5], wf[6], wf[7], init[4], init[5], init[6], init[7]);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, f1, f2, 1);
    let f3 = lemma_cc_loop1_vpaddd_step(code, code_base, exts[(idx + 2) as int], f2, 0xbd5int, 2u8, 6u8, wf[8], wf[9], wf[10], wf[11], init[8], init[9], init[10], init[11]);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, f2, f3, 2);
    let f4 = lemma_cc_loop1_vpaddd_step(code, code_base, exts[(idx + 3) as int], f3, 0xbd9int, 3u8, 7u8, wf[12], wf[13], wf[14], wf[15], init[12], init[13], init[14], init[15]);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, f3, f4, 3);
    lemma_cc_xmm_eq_block(f4, key, ctr, nonce);
    let c1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0xbddint, exts[(idx + 4) as int], f4, REG_R10, 0x40u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, f4, c1, 4);
    assert((0x70u8 | 2u8) == 0x72u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    let c2 = lemma_decode_step_jcc(code, code_base, 0xbe1int, exts[(idx + 5) as int], c1, 2u8, false, 0x59u32, 0xc3cint, r_left < 64);
    lemma_exec_snoc(code, code_base, exts, idx, d_end, c1, c2, 5);
    c2
}

/// Tail spill + byte loop (`0xc3c..0xc7a`, `5 + 6 * r_left` insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_tail(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    c2: SpecConcreteState,
    in_t: u64,
    out_t: u64,
    r_left: nat,
    frame: u64,
    ks: Seq<u8>,
) -> (t_end: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 < r_left < 64,
        ks.len() == 64,
        exts.len() >= idx + 5 + 6 * r_left,
        c2.regs.len() == 128 && c2.ymm.len() == 512,
        c2.rip == code_base.wrapping_add(0xc3cu64),
        spec_reg64(c2, REG_RSP) == frame,
        spec_reg64(c2, REG_R9) == in_t,
        spec_reg64(c2, REG_R10) == r_left as u64,
        spec_reg64(c2, REG_R11) == out_t,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        in_t as nat + r_left <= u64::MAX as nat + 1,
        out_t as nat + r_left <= u64::MAX as nat + 1,
        spec_mem_range_readable(c2, frame, 1392nat),
        spec_mem_range_writable_ns(c2, frame, 1384nat),
        spec_mem_range_readable(c2, in_t, r_left),
        spec_mem_range_writable_ns(c2, out_t, r_left),
        spec_ranges_disjoint(out_t, r_left, in_t, r_left),
        spec_ranges_disjoint(out_t, r_left, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, in_t, r_left),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_xmm(c2, l as u8) == Seq::new(16, |i: int| ks[l * 16 + i]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, c2, (5 + 6 * r_left) as nat) == Some(t_end),
        t_end.regs.len() == 128 && t_end.ymm.len() == 512,
        t_end.rip == code_base.wrapping_add(0xc7au64),
        spec_perms_eq(c2, t_end),
        spec_reg64(t_end, REG_RSP) == frame,
        forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP ==>
            spec_reg64(t_end, reg) == spec_reg64(c2, reg),
        spec_mem_eq_outside2(c2.mem, t_end.mem, out_t, r_left, (frame + 0x320) as u64, 0x40),
        forall|k: int| 0 <= k < r_left as int ==>
            #[trigger] t_end.mem[(out_t as int + k) as u64] == (c2.mem[(in_t as int + k) as u64] ^ ks[k]),
{
    lemma_cc_vex_bits();
    assert(code[0xc3c] == 0xc5u8 && code[0xc3d] == 0xfau8 && code[0xc3e] == 0x7fu8 && code[0xc3f] == 0x84u8 && code[0xc40] == 0x24u8 && code[0xc41] == 0x20u8 && code[0xc42] == 0x03u8 && code[0xc43] == 0x00u8 && code[0xc44] == 0x00u8 && code[0xc45] == 0xc5u8 && code[0xc46] == 0xfau8 && code[0xc47] == 0x7fu8 && code[0xc48] == 0x8cu8 && code[0xc49] == 0x24u8 && code[0xc4a] == 0x30u8 && code[0xc4b] == 0x03u8 && code[0xc4c] == 0x00u8 && code[0xc4d] == 0x00u8 && code[0xc4e] == 0xc5u8 && code[0xc4f] == 0xfau8 && code[0xc50] == 0x7fu8 && code[0xc51] == 0x94u8 && code[0xc52] == 0x24u8 && code[0xc53] == 0x40u8 && code[0xc54] == 0x03u8 && code[0xc55] == 0x00u8 && code[0xc56] == 0x00u8 && code[0xc57] == 0xc5u8 && code[0xc58] == 0xfau8 && code[0xc59] == 0x7fu8 && code[0xc5a] == 0x9cu8 && code[0xc5b] == 0x24u8 && code[0xc5c] == 0x50u8 && code[0xc5d] == 0x03u8 && code[0xc5e] == 0x00u8 && code[0xc5f] == 0x00u8 && code[0xc60] == 0x31u8 && code[0xc61] == 0xc0u8);
    assert(
        (0x320u32 & 0xffu32) as u8 == 0x20u8 && ((0x320u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x320u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x320u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x330u32 & 0xffu32) as u8 == 0x30u8 && ((0x330u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x330u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x330u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x340u32 & 0xffu32) as u8 == 0x40u8 && ((0x340u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x340u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x340u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x350u32 & 0xffu32) as u8 == 0x50u8 && ((0x350u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x350u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x350u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x70u8 | 2u8) == 0x72u8 && (2u8 & 0xfu8) == 2u8
    ) by (bit_vector);
    let sc = (frame + 0x320) as u64;
    lemma_sext_u32_small_eq(0x320u32);
    lemma_sext_u32_small_eq(0x330u32);
    lemma_sext_u32_small_eq(0x340u32);
    lemma_sext_u32_small_eq(0x350u32);
    lemma_mem_range_writable_subrange(c2, frame, 1384nat, sc, 16);
    lemma_mem_range_no_sink_subrange(c2, frame, 1384nat, sc, 16);
    lemma_mem_range_writable_subrange(c2, frame, 1384nat, (sc + 16) as u64, 16);
    lemma_mem_range_no_sink_subrange(c2, frame, 1384nat, (sc + 16) as u64, 16);
    lemma_mem_range_writable_subrange(c2, frame, 1384nat, (sc + 32) as u64, 16);
    lemma_mem_range_no_sink_subrange(c2, frame, 1384nat, (sc + 32) as u64, 16);
    lemma_mem_range_writable_subrange(c2, frame, 1384nat, (sc + 48) as u64, 16);
    lemma_mem_range_no_sink_subrange(c2, frame, 1384nat, (sc + 48) as u64, 16);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xc3cint, c2.rip, false, 0u8, 2u8, 0x320u32);
    let t0 = lemma_step_vmovdqu_store(code, code_base, exts[idx as int], c2, 9usize, false, REG_RSP, 0x320i64, 0u8, sc);
    lemma_exec_snoc(code, code_base, exts, idx, c2, c2, t0, 0);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xc45int, t0.rip, false, 1u8, 2u8, 0x330u32);
    let t1 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], t0, 9usize, false, REG_RSP, 0x330i64, 1u8, (sc + 16) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, c2, t0, t1, 1);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xc4eint, t1.rip, false, 2u8, 2u8, 0x340u32);
    let t2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], t1, 9usize, false, REG_RSP, 0x340i64, 2u8, (sc + 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, c2, t1, t2, 2);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xc57int, t2.rip, false, 3u8, 2u8, 0x350u32);
    let t3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], t2, 9usize, false, REG_RSP, 0x350i64, 3u8, (sc + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, c2, t2, t3, 3);
    assert(spec_mem_bytes(t0.mem, sc, 16) =~= spec_xmm(c2, 0u8));
    assert(spec_mem_bytes(t1.mem, (sc + 16) as u64, 16) =~= spec_xmm(c2, 1u8));
    assert(spec_mem_bytes(t2.mem, (sc + 32) as u64, 16) =~= spec_xmm(c2, 2u8));
    assert(spec_mem_bytes(t3.mem, (sc + 48) as u64, 16) =~= spec_xmm(c2, 3u8));
    lemma_mem_bytes_eq_of_outside(t0.mem, t1.mem, (sc + 16) as u64, 16, sc, 16);
    lemma_mem_bytes_eq_of_outside(t1.mem, t2.mem, (sc + 32) as u64, 16, sc, 32);
    lemma_mem_bytes_eq_of_outside(t2.mem, t3.mem, (sc + 48) as u64, 16, sc, 48);
    assert(spec_mem_bytes(t3.mem, sc, 64) =~= ks) by {
        assert forall|k: int| 0 <= k < 64 implies spec_mem_bytes(t3.mem, sc, 64)[k] == ks[k] by {
            let l = k / 16;
            let i = k % 16;
            assert(spec_xmm(c2, l as u8) == Seq::new(16, |j: int| ks[l * 16 + j]));
            assert(spec_mem_bytes(t3.mem, (sc as int + l * 16) as u64, 16)[i] == spec_xmm(c2, l as u8)[i]);
        };
    };
    lemma_mem_eq_outside_mono(c2.mem, t0.mem, sc, 16, sc, 0x40);
    lemma_mem_eq_outside_mono(t0.mem, t1.mem, (sc + 16) as u64, 16, sc, 0x40);
    lemma_mem_eq_outside_mono(t1.mem, t2.mem, (sc + 32) as u64, 16, sc, 0x40);
    lemma_mem_eq_outside_mono(t2.mem, t3.mem, (sc + 48) as u64, 16, sc, 0x40);
    lemma_mem_eq_outside_trans(c2.mem, t0.mem, t1.mem, sc, 0x40);
    lemma_mem_eq_outside_trans(c2.mem, t1.mem, t2.mem, sc, 0x40);
    lemma_mem_eq_outside_trans(c2.mem, t2.mem, t3.mem, sc, 0x40);
    lemma_decode_xor_rr32(code, 0xc60int, t3.rip, REG_RAX, REG_RAX);
    let t4 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], t3, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(t3.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, c2, t3, t4, 4);
    lemma_read_write_reg64_w32_same(t3.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(t4, r) == spec_reg64(c2, r) by {
        lemma_read_write_reg64_diff(t3.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    lemma_mem_range_readable_subrange(t4, in_t, r_left, in_t, r_left);
    lemma_mem_range_readable_subrange(t4, frame, 1392nat, sc, 64);
    lemma_mem_range_writable_subrange(t4, out_t, r_left, out_t, r_left);
    let t_end = lemma_cc_tail_byte_loop(code, code_base, exts, idx + 5, t4, in_t, out_t, sc, r_left, 0, ks);
    lemma_exec_seq(code, code_base, exts, idx, c2, t4, t_end, 5, (6 * r_left) as nat);
    assert forall|k: int| 0 <= k < r_left as int implies
        #[trigger] t_end.mem[(out_t as int + k) as u64] == (c2.mem[(in_t as int + k) as u64] ^ ks[k]) by {
        assert(t_end.mem[(out_t as int + k) as u64] == (t4.mem[(in_t as int + k) as u64] ^ ks[k]));
        lemma_mem_bytes_eq_of_outside(c2.mem, t4.mem, sc, 0x40, (in_t as int + k) as u64, 1);
    };
    t_end
}

/// Inner 1-block loop (`0xae8..0xc7a`) by induction on `orig_len - done`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_iter(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    in_ptr: u64,
    out_ptr: u64,
    done: nat,
    orig_len: nat,
    ctr: u32,
    start_ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
    n0: u32,
    n1: u32,
    n2: u32,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        done < orig_len,
        done % 64 == 0,
        orig_len <= 0x1000_0000,
        ctr == spec_u32_wrapping_add(start_ctr, (done / 64) as int),
        ({
            let r = orig_len - done;
            let q1 = r / 64;
            let rem = r % 64;
            let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
            exts.len() >= idx + q1 * 432 + tail
        }),
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xae8u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_reg64(s0, REG_R9) == in_ptr.wrapping_add(done as u64),
        spec_reg64(s0, REG_R10) == (orig_len - done) as u64,
        spec_reg64(s0, REG_R11) == out_ptr.wrapping_add(done as u64),
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        in_ptr as nat + orig_len <= u64::MAX as nat + 1,
        out_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_range_readable(s0, in_ptr, orig_len),
        spec_mem_range_writable_ns(s0, out_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, in_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, in_ptr, orig_len),
        key.len() == 32 && nonce.len() == 12,
        n0 == spec_read_u32_le(nonce, 0) && n1 == spec_read_u32_le(nonce, 4) && n2 == spec_read_u32_le(nonce, 8),
        spec_xmm(s0, 0u8) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32),
        spec_xmm(s0, 1u8) == spec_words4_to_xmm(n1, n2, 0u32, 0u32),
        spec_xmm(s0, 4u8) == spec_words4_to_xmm(0x6170_7865u32, 0x3320_646eu32, 0x7962_2d32u32, 0x6b20_6574u32),
        spec_xmm(s0, 5u8) == Seq::new(16, |i: int| key[i]),
        spec_xmm(s0, 6u8) == Seq::new(16, |i: int| key[16 + i]),
        spec_xmm(s0, 8u8) == spec_rot16_mask16(),
        spec_xmm(s0, 9u8) == spec_rot8_mask16(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (((orig_len - done) / 64) * 432 + (if (orig_len - done) % 64 == 0 { 1nat } else { (421 + 6 * ((orig_len - done) % 64)) as nat })) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xc7au64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP ==>
            spec_reg64(s, reg) == spec_reg64(s0, reg),
        spec_mem_eq_outside2(s0.mem, s.mem, (out_ptr as int + done as int) as u64, (orig_len - done) as nat, (frame + 0x300) as u64, 0x60),
        forall|k: int| 0 <= k < (orig_len - done) as int ==>
            #[trigger] s.mem[(out_ptr as int + done as int + k) as u64]
                == (s0.mem[(in_ptr as int + done as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)),
    decreases orig_len - done,
{
    let init = spec_chacha20_init(key, ctr, nonce);
    let ks = spec_chacha20_block(key, ctr, nonce);
    let r_left: nat = (orig_len - done) as nat;
    let in_t = (in_ptr as int + done as int) as u64;
    let out_t = (out_ptr as int + done as int) as u64;
    // [0..10] build xmm7, spill xmm0/1, copy xmm4..7 -> xmm0..3, mov eax, 10
    let p10 = lemma_cc_loop1_prep(code, code_base, exts, idx, s0, ctr, frame, key, nonce, n0, n1, n2);
    // [10..410] 10 double rounds
    let d_end = lemma_cc_dr1_loop(code, code_base, exts, idx + 10, p10, init, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, p10, d_end, 10, 400);
    // [410..416] feedforward + cmp r10, 0x40; jb 0xc3c
    let c2 = lemma_cc_loop1_ff_and_cmp(code, code_base, exts, idx + 410, d_end, r_left, ctr, frame, key, nonce);
    lemma_exec_seq(code, code_base, exts, idx, s0, d_end, c2, 410, 6);
    assert(c2.mem == p10.mem);
    assert forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP implies
        spec_reg64(c2, reg) == spec_reg64(s0, reg) by {
        assert(spec_reg64(d_end, reg) == spec_reg64(p10, reg));
        assert(spec_reg64(p10, reg) == spec_reg64(s0, reg));
    };
    if r_left < 64 {
        lemma_mem_range_readable_subrange(c2, in_ptr, orig_len, in_t, r_left);
        lemma_mem_range_writable_subrange(c2, out_ptr, orig_len, out_t, r_left);
        lemma_mem_range_no_sink_subrange(c2, out_ptr, orig_len, out_t, r_left);
        let t_end = lemma_cc_loop1_tail(code, code_base, exts, idx + 416, c2, in_t, out_t, r_left, frame, ks);
        lemma_exec_seq(code, code_base, exts, idx, s0, c2, t_end, 416, (5 + 6 * r_left) as nat);
        assert forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP implies
            spec_reg64(t_end, reg) == spec_reg64(s0, reg) by {
            assert(spec_reg64(t_end, reg) == spec_reg64(c2, reg));
        };
        assert forall|k: int| 0 <= k < r_left as int implies
            #[trigger] t_end.mem[(out_t as int + k) as u64]
                == (s0.mem[(in_t as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
            lemma_mem_bytes_eq_of_outside(s0.mem, p10.mem, (frame + 0x300) as u64, 0x20, (in_t as int + k) as u64, 1);
            assert((done as int + k) / 64 == done as int / 64);
            assert((done as int + k) % 64 == k);
        };
        t_end
    } else {
        lemma_mem_range_readable_subrange(c2, frame, 1392nat, (frame + 0x300) as u64, 32);
        lemma_mem_range_readable_subrange(c2, in_ptr, orig_len, in_t, 64);
        lemma_mem_range_writable_subrange(c2, out_ptr, orig_len, out_t, 64);
        lemma_mem_range_no_sink_subrange(c2, out_ptr, orig_len, out_t, 64);
        assert(spec_mem_bytes(c2.mem, (frame + 0x300) as u64, 16) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32));
        assert(spec_mem_bytes(c2.mem, (frame + 0x310) as u64, 16) == spec_words4_to_xmm(n1, n2, 0u32, 0u32));
        let cur_s = lemma_cc_loop1_full_block(code, code_base, exts, idx + 416, c2, in_t, out_t, r_left, ctr, frame, ks, n0, n1, n2);
        lemma_exec_seq(code, code_base, exts, idx, s0, c2, cur_s, 416, 16);
        assert forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP implies
            spec_reg64(cur_s, reg) == spec_reg64(s0, reg) by {
            assert(spec_reg64(cur_s, reg) == spec_reg64(c2, reg));
        };
        assert(code[0xc3a] == 0xebu8 && code[0xc3b] == 0x3eu8);
        lemma_cc_sext_u8_small_eq(0x3eu8);
        assert(code_base.wrapping_add(0xc3au64).wrapping_add(2u64).wrapping_add(0x3eu64) == code_base.wrapping_add(0xc7au64)) by (bit_vector);
        if r_left == 64 {
            let j_exit = lemma_decode_step_jmp(code, code_base, 0xc3aint, exts[(idx + 432) as int], cur_s, false, 0x3eu32, 0xc7aint);
            lemma_exec_snoc(code, code_base, exts, idx, s0, cur_s, j_exit, 432);
            assert forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP implies
                spec_reg64(j_exit, reg) == spec_reg64(s0, reg) by {
                assert(j_exit.regs == cur_s.regs);
            };
            assert forall|k: int| 0 <= k < 64 implies
                #[trigger] j_exit.mem[(out_t as int + k) as u64]
                    == (s0.mem[(in_t as int + k) as u64]
                        ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
                lemma_mem_bytes_eq_of_outside(s0.mem, p10.mem, (frame + 0x300) as u64, 0x20, (in_t as int + k) as u64, 1);
                assert((done as int + k) / 64 == done as int / 64);
                assert((done as int + k) % 64 == k);
            };
            j_exit
        } else {
            assert(spec_xmm(cur_s, 4u8) == spec_xmm(s0, 4u8)
                && spec_xmm(cur_s, 5u8) == spec_xmm(s0, 5u8)
                && spec_xmm(cur_s, 6u8) == spec_xmm(s0, 6u8)
                && spec_xmm(cur_s, 8u8) == spec_xmm(s0, 8u8)
                && spec_xmm(cur_s, 9u8) == spec_xmm(s0, 9u8));
            let s_end = lemma_cc_loop1_iter(
                code, code_base, exts, idx + 432, cur_s, in_ptr, out_ptr, done + 64, orig_len,
                ctr.wrapping_add(1u32), start_ctr, frame, key, nonce, n0, n1, n2,
            );
            let q1 = r_left / 64;
            let rem = r_left % 64;
            let tail: nat = if rem == 0 { 1nat } else { (421 + 6 * rem) as nat };
            lemma_exec_seq(code, code_base, exts, idx, s0, cur_s, s_end, 432, ((q1 - 1) * 432 + tail) as nat);
            assert forall|reg: u8| 0 <= reg < 16u8 && reg != REG_RAX && reg != REG_RDX && reg != REG_R9 && reg != REG_R10 && reg != REG_R11 && reg != REG_RSP implies
                spec_reg64(s_end, reg) == spec_reg64(s0, reg) by {
                assert(spec_reg64(s_end, reg) == spec_reg64(cur_s, reg));
            };
            assert forall|k: int| 0 <= k < r_left as int implies
                #[trigger] s_end.mem[(out_t as int + k) as u64]
                    == (s0.mem[(in_t as int + k) as u64]
                        ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
                if k < 64 {
                    lemma_mem_bytes_eq_of_outside(s0.mem, p10.mem, (frame + 0x300) as u64, 0x20, (in_t as int + k) as u64, 1);
                    assert(s_end.mem[(out_t as int + k) as u64] == cur_s.mem[(out_t as int + k) as u64]);
                    assert((done as int + k) / 64 == done as int / 64);
                    assert((done as int + k) % 64 == k);
                } else {
                    let k2 = k - 64;
                    assert(s_end.mem[(out_ptr as int + (done + 64) as int + k2) as u64]
                        == (cur_s.mem[(in_ptr as int + (done + 64) as int + k2) as u64]
                            ^ spec_chacha20_stream_byte(key, start_ctr, nonce, (done + 64) as int + k2)));
                    lemma_mem_bytes_eq_of_outside(s0.mem, p10.mem, (frame + 0x300) as u64, 0x20, (in_t as int + k) as u64, 1);
                    lemma_mem_bytes_eq_of_outside(c2.mem, cur_s.mem, out_t, 64, (in_t as int + k) as u64, 1);
                }
            };
            s_end
        }
    }
}

/// Full 64-byte XOR+store+reload+advance (`0xbe3..0xc3a`, `17` insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop1_full_block(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    in_p: u64,
    out_p: u64,
    r_left: nat,
    ctr: u32,
    frame: u64,
    ks: Seq<u8>,
    n0: u32,
    n1: u32,
    n2: u32,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        r_left >= 64 && r_left <= u64::MAX as nat,
        ks.len() == 64,
        exts.len() >= idx + 16,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xbe3u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R10) == r_left as u64,
        spec_reg64(s0, REG_R11) == out_p,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        in_p as nat + 64 <= u64::MAX as nat + 1,
        out_p as nat + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, in_p, 64),
        spec_mem_range_writable_ns(s0, out_p, 64),
        spec_mem_range_readable(s0, (frame + 0x300) as u64, 32),
        spec_ranges_disjoint(out_p, 64, in_p, 64),
        spec_ranges_disjoint(out_p, 64, (frame + 0x300) as u64, 32),
        spec_mem_bytes(s0.mem, (frame + 0x300) as u64, 16) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32),
        spec_mem_bytes(s0.mem, (frame + 0x310) as u64, 16) == spec_words4_to_xmm(n1, n2, 0u32, 0u32),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_xmm(s0, l as u8) == Seq::new(16, |i: int| ks[l * 16 + i]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(if r_left > 64 { 0xae8u64 } else { 0xc3au64 }),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        (spec_reg64(s, REG_RDX) & 0xffff_ffffu64) == ctr.wrapping_add(1u32) as u64,
        spec_reg64(s, REG_R9) == in_p.wrapping_add(64u64),
        spec_reg64(s, REG_R10) == (r_left - 64) as u64,
        spec_reg64(s, REG_R11) == out_p.wrapping_add(64u64),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, 0u8) == spec_words4_to_xmm(n0, 0u32, 0u32, 0u32),
        spec_xmm(s, 1u8) == spec_words4_to_xmm(n1, n2, 0u32, 0u32),
        forall|r: u8| 4 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, out_p, 64),
        forall|k: int| 0 <= k < 64 ==> #[trigger] s.mem[(out_p as int + k) as u64] == (s0.mem[(in_p as int + k) as u64] ^ ks[k]),
{
    // [0..8] 4x (vpxor xmm(l), xmm(l), [r9 + l*16]; vmovdqu [r11 + l*16], xmm(l))
    lemma_cc_vex_bits();
    assert(code[0xbe3] == 0xc4u8 && code[0xbe4] == 0xc1u8 && code[0xbe5] == 0x79u8 && code[0xbe6] == 0xefu8 && code[0xbe7] == 0x01u8 && code[0xbe8] == 0xc4u8 && code[0xbe9] == 0xc1u8 && code[0xbea] == 0x7au8 && code[0xbeb] == 0x7fu8 && code[0xbec] == 0x03u8 && code[0xbed] == 0xc4u8 && code[0xbee] == 0xc1u8 && code[0xbef] == 0x71u8 && code[0xbf0] == 0xefu8 && code[0xbf1] == 0x49u8 && code[0xbf2] == 0x10u8 && code[0xbf3] == 0xc4u8 && code[0xbf4] == 0xc1u8 && code[0xbf5] == 0x7au8 && code[0xbf6] == 0x7fu8 && code[0xbf7] == 0x4bu8 && code[0xbf8] == 0x10u8 && code[0xbf9] == 0xc4u8 && code[0xbfa] == 0xc1u8 && code[0xbfb] == 0x69u8 && code[0xbfc] == 0xefu8 && code[0xbfd] == 0x51u8 && code[0xbfe] == 0x20u8 && code[0xbff] == 0xc4u8 && code[0xc00] == 0xc1u8 && code[0xc01] == 0x7au8 && code[0xc02] == 0x7fu8 && code[0xc03] == 0x53u8 && code[0xc04] == 0x20u8 && code[0xc05] == 0xc4u8 && code[0xc06] == 0xc1u8 && code[0xc07] == 0x61u8 && code[0xc08] == 0xefu8 && code[0xc09] == 0x59u8 && code[0xc0a] == 0x30u8 && code[0xc0b] == 0xc4u8 && code[0xc0c] == 0xc1u8 && code[0xc0d] == 0x7au8 && code[0xc0e] == 0x7fu8 && code[0xc0f] == 0x5bu8 && code[0xc10] == 0x30u8 && code[0xc11] == 0xc5u8 && code[0xc12] == 0xfau8 && code[0xc13] == 0x6fu8 && code[0xc14] == 0x84u8 && code[0xc15] == 0x24u8 && code[0xc16] == 0x00u8 && code[0xc17] == 0x03u8 && code[0xc18] == 0x00u8 && code[0xc19] == 0x00u8 && code[0xc1a] == 0xc5u8 && code[0xc1b] == 0xfau8 && code[0xc1c] == 0x6fu8 && code[0xc1d] == 0x8cu8 && code[0xc1e] == 0x24u8 && code[0xc1f] == 0x10u8 && code[0xc20] == 0x03u8 && code[0xc21] == 0x00u8 && code[0xc22] == 0x00u8 && code[0xc23] == 0x49u8 && code[0xc24] == 0x83u8 && code[0xc25] == 0xc1u8 && code[0xc26] == 0x40u8 && code[0xc27] == 0x49u8 && code[0xc28] == 0x83u8 && code[0xc29] == 0xc3u8 && code[0xc2a] == 0x40u8 && code[0xc2b] == 0x49u8 && code[0xc2c] == 0x83u8 && code[0xc2d] == 0xeau8 && code[0xc2e] == 0x40u8 && code[0xc2f] == 0xffu8 && code[0xc30] == 0xc2u8 && code[0xc31] == 0x4du8 && code[0xc32] == 0x85u8 && code[0xc33] == 0xd2u8 && code[0xc34] == 0x0fu8 && code[0xc35] == 0x85u8 && code[0xc36] == 0xaeu8 && code[0xc37] == 0xfeu8 && code[0xc38] == 0xffu8 && code[0xc39] == 0xffu8);
    assert((0xffff_feaeu32 & 0xffu32) as u8 == 0xaeu8 && ((0xffff_feaeu32 >> 8u32) & 0xffu32) as u8 == 0xfeu8
        && ((0xffff_feaeu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_feaeu32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_cc_sext_u32_neg_eq(0xffff_feaeu32, -0x152i64);
    assert((-0x152i64) as u64 == 0xffff_ffff_ffff_feaeu64) by (bit_vector);
    assert(code_base.wrapping_add(0xc34u64).wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_feaeu64) == code_base.wrapping_add(0xae8u64)) by (bit_vector);
    assert((0x80u8 | 5u8) == 0x85u8 && (5u8 & 0xfu8) == 5u8) by (bit_vector);
    assert(
        (0xc1u8 & 0x1fu8) == 1u8
        && ((0xc1u8 & 0x80u8) == 0u8) == false
        && ((0xc1u8 & 0x20u8) == 0u8) == true
        && (0x79u8 & 0x03u8) == 1u8 && ((0x79u8 & 0x04u8) != 0u8) == false && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0x71u8 & 0x03u8) == 1u8 && ((0x71u8 & 0x04u8) != 0u8) == false && (((0x71u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 1u8
        && (0x69u8 & 0x03u8) == 1u8 && ((0x69u8 & 0x04u8) != 0u8) == false && (((0x69u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 2u8
        && (0x61u8 & 0x03u8) == 1u8 && ((0x61u8 & 0x04u8) != 0u8) == false && (((0x61u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 3u8
        && (0x7au8 & 0x03u8) == 2u8 && ((0x7au8 & 0x04u8) != 0u8) == false && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0x300u32 & 0xffu32) as u8 == 0x00u8 && ((0x300u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x300u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x300u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x310u32 & 0xffu32) as u8 == 0x10u8 && ((0x310u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x310u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x310u32 >> 24u32) & 0xffu32) as u8 == 0u8
    ) by (bit_vector);
    assert(
        (0xc1u8 & 0x1fu8) == 1u8
        && ((0xc1u8 & 0x80u8) == 0u8) == false
        && ((0xc1u8 & 0x20u8) == 0u8) == true
        && (0x79u8 & 0x03u8) == 1u8 && ((0x79u8 & 0x04u8) != 0u8) == false && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0x71u8 & 0x03u8) == 1u8 && ((0x71u8 & 0x04u8) != 0u8) == false && (((0x71u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 1u8
        && (0x69u8 & 0x03u8) == 1u8 && ((0x69u8 & 0x04u8) != 0u8) == false && (((0x69u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 2u8
        && (0x61u8 & 0x03u8) == 1u8 && ((0x61u8 & 0x04u8) != 0u8) == false && (((0x61u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 3u8
        && (0x7au8 & 0x03u8) == 2u8 && ((0x7au8 & 0x04u8) != 0u8) == false && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0x300u32 & 0xffu32) as u8 == 0x00u8 && ((0x300u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x300u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x300u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x310u32 & 0xffu32) as u8 == 0x10u8 && ((0x310u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x310u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x310u32 >> 24u32) & 0xffu32) as u8 == 0u8
    ) by (bit_vector);
    lemma_cc_sext_u8_small_eq(16u8);
    lemma_cc_sext_u8_small_eq(32u8);
    lemma_cc_sext_u8_small_eq(48u8);
    let x0 = {
        lemma_mem_range_readable_subrange(s0, in_p, 64, in_p, 16);
        lemma_mem_range_writable_subrange(s0, out_p, 64, out_p, 16);
        lemma_mem_range_no_sink_subrange(s0, out_p, 64, out_p, 16);
        lemma_decode_vex3_bin_rm_base(code, 0xbe3int, s0.rip, 0xc1u8, 0x79u8, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, REG_R9, 0u8, 0u32);
        let a = lemma_step_simd_bin_rm(code, code_base, exts[idx as int], s0, 5usize, SimdAluOp::Vpxor, false, 0u8, 0u8, REG_R9, 0i64, in_p);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s0, a, 0);
        let pt = spec_mem_bytes(s0.mem, in_p, 16);
        let mv = Seq::new(32, |i: int| if i < 16 { s0.mem[(in_p as int + i) as u64] } else { 0u8 });
        let out_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, 0u8), mv), false);
        lemma_read_write_ymm_same(s0.ymm, 0u8, out_v);
        lemma_xmm_eq_ymm_lo(a, 0u8, out_v);
        let ct = Seq::new(16, |i: int| pt[i] ^ ks[i]);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(a, 0u8)[i] == ct[i] by {
            assert(spec_ymm(s0, 0u8)[i] == spec_xmm(s0, 0u8)[i]);
            assert(out_v[i] == (spec_ymm(s0, 0u8)[i] ^ mv[i]));
            let kb = ks[i]; let pb = pt[i];
            assert((kb ^ pb) == (pb ^ kb)) by (bit_vector);
        };
        assert(spec_xmm(a, 0u8) =~= ct);
        assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_xmm(a, r) == spec_xmm(s0, r) by {
            lemma_read_write_ymm_diff(s0.ymm, 0u8, r, out_v);
        };
        lemma_decode_vex3_vmovdqu_base(code, 0xbe8int, a.rip, true, 0xc1u8, 0x7au8, false, 0u8, REG_R11, 0u8, 0u32);
        let b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], a, 5usize, false, REG_R11, 0i64, 0u8, out_p);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a, b, 1);
        lemma_mem_eq_outside_mono(a.mem, b.mem, out_p, 16, out_p, 64);
        assert forall|k: int| 0 <= k < 16 implies #[trigger] b.mem[(out_p as int + k) as u64] == (s0.mem[(in_p as int + k) as u64] ^ ks[k]) by {
            assert(spec_mem_bytes(b.mem, out_p, 16)[k] == spec_read_ymm_concrete(a.ymm, 0u8)[k]);
            assert(spec_read_ymm_concrete(a.ymm, 0u8)[k] == spec_xmm(a, 0u8)[k]);
        };
        b
    };
    let x1 = {
        let in_ea = (in_p as int + 16) as u64;
        let out_ea = (out_p as int + 16) as u64;
        lemma_mem_range_readable_subrange(s0, in_p, 64, in_ea, 16);
        lemma_mem_range_writable_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_range_no_sink_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_bytes_eq_of_outside(s0.mem, x0.mem, out_p, 64, in_ea, 16);
        lemma_decode_vex3_bin_rm_base(code, 0xbedint, x0.rip, 0xc1u8, 0x71u8, 0xefu8, SimdAluOp::Vpxor, false, 1u8, 1u8, REG_R9, 1u8, 16u32);
        let a = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 2) as int], x0, 6usize, SimdAluOp::Vpxor, false, 1u8, 1u8, REG_R9, 16i64, in_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, x0, a, 2);
        let pt = spec_mem_bytes(s0.mem, in_ea, 16);
        let mv = Seq::new(32, |i: int| if i < 16 { x0.mem[(in_ea as int + i) as u64] } else { 0u8 });
        let out_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(x0, 1u8), mv), false);
        lemma_read_write_ymm_same(x0.ymm, 1u8, out_v);
        lemma_xmm_eq_ymm_lo(a, 1u8, out_v);
        let ct = Seq::new(16, |i: int| pt[i] ^ ks[16 + i]);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(a, 1u8)[i] == ct[i] by {
            assert(spec_xmm(x0, 1u8) == spec_xmm(s0, 1u8));
            assert(spec_ymm(x0, 1u8)[i] == spec_xmm(x0, 1u8)[i]);
            assert(out_v[i] == (spec_ymm(x0, 1u8)[i] ^ mv[i]));
            assert(x0.mem[(in_ea as int + i) as u64] == s0.mem[(in_ea as int + i) as u64]);
            let kb = ks[16 + i]; let pb = pt[i];
            assert((kb ^ pb) == (pb ^ kb)) by (bit_vector);
        };
        assert(spec_xmm(a, 1u8) =~= ct);
        assert forall|r: u8| 0 <= r < 16u8 && r != 1u8 implies spec_xmm(a, r) == spec_xmm(x0, r) by {
            lemma_read_write_ymm_diff(x0.ymm, 1u8, r, out_v);
        };
        lemma_decode_vex3_vmovdqu_base(code, 0xbf3int, a.rip, true, 0xc1u8, 0x7au8, false, 1u8, REG_R11, 1u8, 16u32);
        let b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], a, 6usize, false, REG_R11, 16i64, 1u8, out_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a, b, 3);
        lemma_mem_eq_outside_mono(a.mem, b.mem, out_ea, 16, out_p, 64);
        lemma_mem_eq_outside_trans(s0.mem, x0.mem, b.mem, out_p, 64);
        lemma_mem_bytes_eq_of_outside(x0.mem, b.mem, out_ea, 16, out_p, 16);
        assert forall|k: int| 0 <= k < 32 implies #[trigger] b.mem[(out_p as int + k) as u64] == (s0.mem[(in_p as int + k) as u64] ^ ks[k]) by {
            if k < 16 { assert(b.mem[(out_p as int + k) as u64] == x0.mem[(out_p as int + k) as u64]); }
            else {
                let k2 = k - 16;
                assert(spec_mem_bytes(b.mem, out_ea, 16)[k2] == spec_read_ymm_concrete(a.ymm, 1u8)[k2]);
                assert(spec_read_ymm_concrete(a.ymm, 1u8)[k2] == spec_xmm(a, 1u8)[k2]);
            }
        };
        b
    };
    let x2 = {
        let in_ea = (in_p as int + 32) as u64;
        let out_ea = (out_p as int + 32) as u64;
        lemma_mem_range_readable_subrange(s0, in_p, 64, in_ea, 16);
        lemma_mem_range_writable_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_range_no_sink_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_bytes_eq_of_outside(s0.mem, x1.mem, out_p, 64, in_ea, 16);
        lemma_decode_vex3_bin_rm_base(code, 0xbf9int, x1.rip, 0xc1u8, 0x69u8, 0xefu8, SimdAluOp::Vpxor, false, 2u8, 2u8, REG_R9, 1u8, 32u32);
        let a = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 4) as int], x1, 6usize, SimdAluOp::Vpxor, false, 2u8, 2u8, REG_R9, 32i64, in_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, x1, a, 4);
        let pt = spec_mem_bytes(s0.mem, in_ea, 16);
        let mv = Seq::new(32, |i: int| if i < 16 { x1.mem[(in_ea as int + i) as u64] } else { 0u8 });
        let out_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(x1, 2u8), mv), false);
        lemma_read_write_ymm_same(x1.ymm, 2u8, out_v);
        lemma_xmm_eq_ymm_lo(a, 2u8, out_v);
        let ct = Seq::new(16, |i: int| pt[i] ^ ks[32 + i]);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(a, 2u8)[i] == ct[i] by {
            assert(spec_xmm(x1, 2u8) == spec_xmm(s0, 2u8));
            assert(spec_ymm(x1, 2u8)[i] == spec_xmm(x1, 2u8)[i]);
            assert(out_v[i] == (spec_ymm(x1, 2u8)[i] ^ mv[i]));
            assert(x1.mem[(in_ea as int + i) as u64] == s0.mem[(in_ea as int + i) as u64]);
            let kb = ks[32 + i]; let pb = pt[i];
            assert((kb ^ pb) == (pb ^ kb)) by (bit_vector);
        };
        assert(spec_xmm(a, 2u8) =~= ct);
        assert forall|r: u8| 0 <= r < 16u8 && r != 2u8 implies spec_xmm(a, r) == spec_xmm(x1, r) by {
            lemma_read_write_ymm_diff(x1.ymm, 2u8, r, out_v);
        };
        lemma_decode_vex3_vmovdqu_base(code, 0xbffint, a.rip, true, 0xc1u8, 0x7au8, false, 2u8, REG_R11, 1u8, 32u32);
        let b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 5) as int], a, 6usize, false, REG_R11, 32i64, 2u8, out_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a, b, 5);
        lemma_mem_eq_outside_mono(a.mem, b.mem, out_ea, 16, out_p, 64);
        lemma_mem_eq_outside_trans(s0.mem, x1.mem, b.mem, out_p, 64);
        lemma_mem_bytes_eq_of_outside(x1.mem, b.mem, out_ea, 16, out_p, 32);
        assert forall|k: int| 0 <= k < 48 implies #[trigger] b.mem[(out_p as int + k) as u64] == (s0.mem[(in_p as int + k) as u64] ^ ks[k]) by {
            if k < 32 { assert(b.mem[(out_p as int + k) as u64] == x1.mem[(out_p as int + k) as u64]); }
            else {
                let k2 = k - 32;
                assert(spec_mem_bytes(b.mem, out_ea, 16)[k2] == spec_read_ymm_concrete(a.ymm, 2u8)[k2]);
                assert(spec_read_ymm_concrete(a.ymm, 2u8)[k2] == spec_xmm(a, 2u8)[k2]);
            }
        };
        b
    };
    let x3 = {
        let in_ea = (in_p as int + 48) as u64;
        let out_ea = (out_p as int + 48) as u64;
        lemma_mem_range_readable_subrange(s0, in_p, 64, in_ea, 16);
        lemma_mem_range_writable_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_range_no_sink_subrange(s0, out_p, 64, out_ea, 16);
        lemma_mem_bytes_eq_of_outside(s0.mem, x2.mem, out_p, 64, in_ea, 16);
        lemma_decode_vex3_bin_rm_base(code, 0xc05int, x2.rip, 0xc1u8, 0x61u8, 0xefu8, SimdAluOp::Vpxor, false, 3u8, 3u8, REG_R9, 1u8, 48u32);
        let a = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 6) as int], x2, 6usize, SimdAluOp::Vpxor, false, 3u8, 3u8, REG_R9, 48i64, in_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, x2, a, 6);
        let pt = spec_mem_bytes(s0.mem, in_ea, 16);
        let mv = Seq::new(32, |i: int| if i < 16 { x2.mem[(in_ea as int + i) as u64] } else { 0u8 });
        let out_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(x2, 3u8), mv), false);
        lemma_read_write_ymm_same(x2.ymm, 3u8, out_v);
        lemma_xmm_eq_ymm_lo(a, 3u8, out_v);
        let ct = Seq::new(16, |i: int| pt[i] ^ ks[48 + i]);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(a, 3u8)[i] == ct[i] by {
            assert(spec_xmm(x2, 3u8) == spec_xmm(s0, 3u8));
            assert(spec_ymm(x2, 3u8)[i] == spec_xmm(x2, 3u8)[i]);
            assert(out_v[i] == (spec_ymm(x2, 3u8)[i] ^ mv[i]));
            assert(x2.mem[(in_ea as int + i) as u64] == s0.mem[(in_ea as int + i) as u64]);
            let kb = ks[48 + i]; let pb = pt[i];
            assert((kb ^ pb) == (pb ^ kb)) by (bit_vector);
        };
        assert(spec_xmm(a, 3u8) =~= ct);
        assert forall|r: u8| 0 <= r < 16u8 && r != 3u8 implies spec_xmm(a, r) == spec_xmm(x2, r) by {
            lemma_read_write_ymm_diff(x2.ymm, 3u8, r, out_v);
        };
        lemma_decode_vex3_vmovdqu_base(code, 0xc0bint, a.rip, true, 0xc1u8, 0x7au8, false, 3u8, REG_R11, 1u8, 48u32);
        let b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 7) as int], a, 6usize, false, REG_R11, 48i64, 3u8, out_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, a, b, 7);
        lemma_mem_eq_outside_mono(a.mem, b.mem, out_ea, 16, out_p, 64);
        lemma_mem_eq_outside_trans(s0.mem, x2.mem, b.mem, out_p, 64);
        lemma_mem_bytes_eq_of_outside(x2.mem, b.mem, out_ea, 16, out_p, 48);
        assert forall|k: int| 0 <= k < 64 implies #[trigger] b.mem[(out_p as int + k) as u64] == (s0.mem[(in_p as int + k) as u64] ^ ks[k]) by {
            if k < 48 { assert(b.mem[(out_p as int + k) as u64] == x2.mem[(out_p as int + k) as u64]); }
            else {
                let k2 = k - 48;
                assert(spec_mem_bytes(b.mem, out_ea, 16)[k2] == spec_read_ymm_concrete(a.ymm, 3u8)[k2]);
                assert(spec_read_ymm_concrete(a.ymm, 3u8)[k2] == spec_xmm(a, 3u8)[k2]);
            }
        };
        b
    };
    // [8..10] reload xmm0, xmm1 from [rsp+0x300], [rsp+0x310]
    let sc0 = (frame + 0x300) as u64;
    let sc1 = (frame + 0x310) as u64;
    lemma_mem_bytes_eq_of_outside(s0.mem, x3.mem, out_p, 64, sc0, 32);
    lemma_mem_range_readable_subrange(x3, sc0, 32, sc0, 16);
    lemma_mem_range_readable_subrange(x3, sc0, 32, sc1, 16);
    lemma_sext_u32_small_eq(0x300u32);
    lemma_sext_u32_small_eq(0x310u32);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0xc11int, x3.rip, false, 0u8, 2u8, 0x300u32);
    let r0 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 8) as int], x3, 9usize, false, 0u8, REG_RSP, 0x300i64, sc0);
    lemma_exec_snoc(code, code_base, exts, idx, s0, x3, r0, 8);
    lemma_read_write_xmm_same_128(x3.ymm, 0u8, spec_mem_bytes(x3.mem, sc0, 16));
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0xc1aint, r0.rip, false, 1u8, 2u8, 0x310u32);
    let r1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 9) as int], r0, 9usize, false, 1u8, REG_RSP, 0x310i64, sc1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, r0, r1, 9);
    lemma_read_write_xmm_same_128(r0.ymm, 1u8, spec_mem_bytes(r0.mem, sc1, 16));
    let v0 = Seq::new(32, |i: int| if i < 16 { x3.mem[(sc0 as int + i) as u64] } else { 0u8 });
    let v1 = Seq::new(32, |i: int| if i < 16 { r0.mem[(sc1 as int + i) as u64] } else { 0u8 });
    lemma_write_ymm_preserves_other_xmm(r0, r1, 1u8, v1, 0u8);
    assert forall|r: u8| 4 <= r < 16u8 implies spec_xmm(r1, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(x3, r0, 0u8, v0, r);
        lemma_write_ymm_preserves_other_xmm(r0, r1, 1u8, v1, r);
    };
    // [10..17] add r9, 0x40; add r11, 0x40; sub r10, 0x40; inc edx; test r10, r10; jne 0xae8
    let a1 = {
        lemma_decode_addsub_r64_imm8(code, 0xc23int, r1.rip, 0u8, AluOp::Add, REG_R9, 0x40u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], r1, 4usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Imm(64u64), 64u64, None);
        lemma_read_write_reg64_same(r1.regs, REG_R9, in_p.wrapping_add(64u64));
        assert(spec_reg64(st, REG_R9) == in_p.wrapping_add(64u64));
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 implies spec_reg64(st, r) == spec_reg64(r1, r) by {
            lemma_read_write_reg64_diff(r1.regs, REG_R9, r, Width::W64, true, in_p.wrapping_add(64u64));
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, r1, a1, 10);
    assert(spec_reg64(a1, REG_R11) == out_p && spec_reg64(a1, REG_R10) == r_left as u64 && spec_reg64(a1, REG_RSP) == frame);
    let a2 = {
        lemma_decode_addsub_r64_imm8(code, 0xc27int, a1.rip, 0u8, AluOp::Add, REG_R11, 0x40u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], a1, 4usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Imm(64u64), 64u64, None);
        lemma_read_write_reg64_same(a1.regs, REG_R11, out_p.wrapping_add(64u64));
        assert(spec_reg64(st, REG_R11) == out_p.wrapping_add(64u64));
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R11 implies spec_reg64(st, r) == spec_reg64(a1, r) by {
            lemma_read_write_reg64_diff(a1.regs, REG_R11, r, Width::W64, true, out_p.wrapping_add(64u64));
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, a1, a2, 11);
    assert(spec_reg64(a2, REG_R10) == r_left as u64 && spec_reg64(a2, REG_RSP) == frame);
    let a3 = {
        lemma_decode_addsub_r64_imm8(code, 0xc2bint, a2.rip, 5u8, AluOp::Sub, REG_R10, 0x40u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 12) as int], a2, 4usize, AluOp::Sub, Width::W64, true, REG_R10, Operand::Imm(64u64), 64u64, None);
        let rl = r_left as u64;
        assert(rl >= 64u64);
        assert(rl.wrapping_sub(64u64) == (rl - 64u64) as u64) by (bit_vector)
            requires rl >= 64u64;
        lemma_read_write_reg64_same(a2.regs, REG_R10, (r_left - 64) as u64);
        assert(spec_reg64(st, REG_R10) == (r_left - 64) as u64);
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R10 implies spec_reg64(st, r) == spec_reg64(a2, r) by {
            lemma_read_write_reg64_diff(a2.regs, REG_R10, r, Width::W64, true, (r_left - 64) as u64);
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, a2, a3, 12);
    let a4 = lemma_decode_step_incdec_r32(code, code_base, 0xc2fint, exts[(idx + 13) as int], a3, REG_RDX, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, a3, a4, 13);
    assert(spec_reg64(a4, REG_R10) == (r_left - 64) as u64);
    assert(spec_reg64(a4, REG_R9) == in_p.wrapping_add(64u64));
    assert(spec_reg64(a4, REG_R11) == out_p.wrapping_add(64u64));
    assert(spec_reg64(a4, REG_RSP) == frame);
    let s0_rdx = spec_reg64(s0, REG_RDX);
    let a4_rdx = spec_reg64(a4, REG_RDX);
    assert(a4_rdx == (s0_rdx as u32).wrapping_add(1u32) as u64);
    assert((a4_rdx & 0xffff_ffffu64) == ctr.wrapping_add(1u32) as u64) by (bit_vector)
        requires (s0_rdx & 0xffff_ffffu64) == ctr as u64,
                 a4_rdx == (s0_rdx as u32).wrapping_add(1u32) as u64;
    let a5 = lemma_decode_step_test_r64_self(code, code_base, 0xc31int, exts[(idx + 14) as int], a4, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, a4, a5, 14);
    assert(a5.regs == a4.regs);
    assert(spec_reg64(a5, REG_R10) == spec_reg64(a4, REG_R10));
    assert(a5.flags.zf == (spec_reg64(a4, REG_R10) == 0u64));
    assert(a5.flags.zf == (r_left == 64));
    assert(uws_x86_ct::isa::model::spec_eval_cond(a5.flags, 5u8) == (r_left > 64));
    let a6 = lemma_decode_step_jcc(code, code_base, 0xc34int, exts[(idx + 15) as int], a5, 5u8, true, 0xffff_feaeu32, 0xae8int, r_left > 64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, a5, a6, 15);
    assert(a6.regs == a5.regs);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 implies spec_reg64(a6, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(a6, r) == spec_reg64(a4, r));
        assert(spec_reg64(a4, r) == spec_reg64(a3, r));
        assert(spec_reg64(a3, r) == spec_reg64(a2, r));
        assert(spec_reg64(a2, r) == spec_reg64(a1, r));
        assert(spec_reg64(a1, r) == spec_reg64(r1, r));
        assert(r1.regs == s0.regs);
    };
    a6
}

pub open spec fn spec_u32_broadcast8(w: u32) -> Seq<u32> {
    Seq::new(8, |_l: int| w)
}

pub open spec fn spec_cc_init8_state(key: Seq<u8>, ctr: u32, nonce: Seq<u8>) -> Seq<Seq<u32>> {
    Seq::new(16, |r: int| {
        if r == 0 {
            spec_u32_broadcast8(0x6170_7865u32)
        } else if r == 1 {
            spec_u32_broadcast8(0x3320_646eu32)
        } else if r == 2 {
            spec_u32_broadcast8(0x7962_2d32u32)
        } else if r == 3 {
            spec_u32_broadcast8(0x6b20_6574u32)
        } else if r < 12 {
            spec_u32_broadcast8(spec_read_u32_le(key, (r - 4) * 4))
        } else if r == 12 {
            Seq::new(8, |l: int| ctr.wrapping_add(l as u32))
        } else {
            spec_u32_broadcast8(spec_read_u32_le(nonce, (r - 13) * 4))
        }
    })
}

proof fn lemma_cc_init8_state_lane(key: Seq<u8>, ctr: u32, nonce: Seq<u8>, lane: int)
    requires
        key.len() == 32 && nonce.len() == 12,
        0 <= lane < 8,
    ensures
        Seq::new(16, |r: int| spec_cc_init8_state(key, ctr, nonce)[r][lane])
            == spec_chacha20_init(key, ctr.wrapping_add(lane as u32), nonce),
{
    assert(Seq::new(16, |r: int| spec_cc_init8_state(key, ctr, nonce)[r][lane])
        =~= spec_chacha20_init(key, ctr.wrapping_add(lane as u32), nonce));
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_bcast_mov(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    off: int,
    val: u32,
) -> (s1: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 5 <= code.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xb8u8,
        code[off + 1] == (val & 0xffu32) as u8,
        code[off + 2] == ((val >> 8u32) & 0xffu32) as u8,
        code[off + 3] == ((val >> 16u32) & 0xffu32) as u8,
        code[off + 4] == ((val >> 24u32) & 0xffu32) as u8,
    ensures
        spec_step_bytes(code, code_base, ext, s0) == Some(s1),
        s1.regs.len() == 128 && s1.ymm == s0.ymm && s1.mem == s0.mem,
        s1.rip == code_base.wrapping_add((off + 5) as u64),
        spec_perms_eq(s0, s1),
        spec_reg64(s1, REG_RAX) == val as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s1, r) == spec_reg64(s0, r),
{
    assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, off + 1) == Some((val, (off + 5) as usize))) by {
        let b0 = code[off + 1] as u32;
        let b1 = code[off + 2] as u32;
        let b2 = code[off + 3] as u32;
        let b3 = code[off + 4] as u32;
        assert(((val & 0xffu32) as u8) as u32 == (val & 0xffu32)
            && (((val >> 8u32) & 0xffu32) as u8) as u32 == ((val >> 8u32) & 0xffu32)
            && (((val >> 16u32) & 0xffu32) as u8) as u32 == ((val >> 16u32) & 0xffu32)
            && (((val >> 24u32) & 0xffu32) as u8) as u32 == ((val >> 24u32) & 0xffu32)) by (bit_vector);
        assert(((b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32)) as u32) == val) by (bit_vector)
            requires
                b0 == (val & 0xffu32),
                b1 == ((val >> 8u32) & 0xffu32),
                b2 == ((val >> 16u32) & 0xffu32),
                b3 == ((val >> 24u32) & 0xffu32);
    };
    lemma_decode_mov_ri32(code, off, s0.rip, REG_RAX, val);
    let s1 = lemma_step_mov_ri(code, code_base, ext, s0, 5usize, Width::W32, true, REG_RAX, val as u64);
    lemma_read_write_reg64_w32_same(s0.regs, REG_RAX, val as u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s1, r) == spec_reg64(s0, r) by {
        lemma_read_write_reg64_diff(s0.regs, REG_RAX, r, Width::W32, true, val as u64);
    };
    s1
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_bcast_vmovd(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    off: int,
    val: u32,
) -> (s2: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        s1.regs.len() == 128 && s1.ymm.len() == 512,
        s1.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s1, REG_RAX) == val as u64,
        code[off] == 0xc5u8 && code[off + 1] == 0xf9u8 && code[off + 2] == 0x6eu8 && code[off + 3] == 0xc0u8,
    ensures
        spec_step_bytes(code, code_base, ext, s1) == Some(s2),
        s2.regs == s1.regs && s2.ymm.len() == 512 && s2.mem == s1.mem,
        s2.rip == code_base.wrapping_add((off + 4) as u64),
        spec_perms_eq(s1, s2),
        forall|i: int| 0 <= i < 4 ==> spec_ymm(s2, 0u8)[i] == spec_u32_byte(val, i),
{
    lemma_cc_vex_bits();
    lemma_decode_vex_mov_gpr_to_xmm(code, off, s1.rip, false, 0u8, REG_RAX);
    let s2 = lemma_step_vmovd_to_xmm_reg(code, code_base, ext, s1, 4usize, 0u8, REG_RAX);
    let s1_rax = spec_reg64(s1, REG_RAX);
    let s2_v = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(s1_rax & 0xffff_ffffu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(s1.ymm, 0u8, s2_v);
    assert forall|i: int| 0 <= i < 4 implies spec_ymm(s2, 0u8)[i] == spec_u32_byte(val, i) by {
        let rdx = s1_rax & 0xffff_ffffu64;
        assert((s1_rax & 0xffff_ffffu64) == val as u64) by (bit_vector) requires s1_rax == val as u64;
        lemma_u32_byte_eq_shift(val, i);
        if i == 0 {
            assert((rdx & 0xffu64) as u8 == ((val >> 0u32) & 0xffu32) as u8) by (bit_vector) requires rdx == val as u64;
        } else if i == 1 {
            assert(((rdx >> 8u64) & 0xffu64) as u8 == ((val >> 8u32) & 0xffu32) as u8) by (bit_vector) requires rdx == val as u64;
        } else if i == 2 {
            assert(((rdx >> 16u64) & 0xffu64) as u8 == ((val >> 16u32) & 0xffu32) as u8) by (bit_vector) requires rdx == val as u64;
        } else {
            assert(((rdx >> 24u64) & 0xffu64) as u8 == ((val >> 24u32) & 0xffu32) as u8) by (bit_vector) requires rdx == val as u64;
        }
    };
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_bcast_mov_vmovd(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    val: u32,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 9 <= code.len(),
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xb8u8,
        code[off + 1] == (val & 0xffu32) as u8,
        code[off + 2] == ((val >> 8u32) & 0xffu32) as u8,
        code[off + 3] == ((val >> 16u32) & 0xffu32) as u8,
        code[off + 4] == ((val >> 24u32) & 0xffu32) as u8,
        code[off + 5] == 0xc5u8 && code[off + 6] == 0xf9u8 && code[off + 7] == 0x6eu8 && code[off + 8] == 0xc0u8,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs.len() == 128 && s2.ymm.len() == 512 && s2.mem == s0.mem,
        s2.rip == code_base.wrapping_add((off + 9) as u64),
        spec_perms_eq(s0, s2),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s2, r) == spec_reg64(s0, r),
        forall|i: int| 0 <= i < 4 ==> spec_ymm(s2, 0u8)[i] == spec_u32_byte(val, i),
{
    let s1 = lemma_cc_bcast_mov(code, code_base, exts[idx as int], s0, off, val);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let s2 = lemma_cc_bcast_vmovd(code, code_base, exts[(idx + 1) as int], s1, off + 5, val);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_bcast_load_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    val: u32,
) -> (s3: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 14 <= code.len(),
        exts.len() >= idx + 3,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xb8u8,
        code[off + 1] == (val & 0xffu32) as u8,
        code[off + 2] == ((val >> 8u32) & 0xffu32) as u8,
        code[off + 3] == ((val >> 16u32) & 0xffu32) as u8,
        code[off + 4] == ((val >> 24u32) & 0xffu32) as u8,
        code[off + 5] == 0xc5u8 && code[off + 6] == 0xf9u8 && code[off + 7] == 0x6eu8 && code[off + 8] == 0xc0u8,
        code[off + 9] == 0xc4u8 && code[off + 10] == 0xe2u8 && code[off + 11] == 0x7du8 && code[off + 12] == 0x58u8 && code[off + 13] == 0xc0u8,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(s3),
        s3.regs.len() == 128 && s3.ymm.len() == 512 && s3.mem == s0.mem,
        s3.rip == code_base.wrapping_add((off + 14) as u64),
        spec_perms_eq(s0, s3),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s3, r) == spec_reg64(s0, r),
        spec_ymm(s3, 0u8) == spec_words8_to_ymm(spec_u32_broadcast8(val)),
{
    let s2 = lemma_cc_bcast_mov_vmovd(code, code_base, exts, idx, s0, off, val);
    lemma_cc_vex_bits();
    lemma_decode_vex3_vpbroadcastd_reg(code, off + 9, s2.rip, true, 0u8, 0u8);
    let s3 = lemma_step_vpbroadcastd_reg(code, code_base, exts[(idx + 2) as int], s2, 5usize, true, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    let s3_v = Seq::new(32, |i: int| spec_ymm(s2, 0u8)[i % 4]);
    lemma_read_write_ymm_same(s2.ymm, 0u8, s3_v);
    assert(spec_ymm(s3, 0u8) =~= spec_words8_to_ymm(spec_u32_broadcast8(val)));
    s3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_bcast_u32_imm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    val: u32,
    frame: u64,
    disp: u32,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 23 <= code.len(),
        0xa0u32 <= disp && disp <= 0x2e0u32,
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        code[off] == 0xb8u8,
        code[off + 1] == (val & 0xffu32) as u8,
        code[off + 2] == ((val >> 8u32) & 0xffu32) as u8,
        code[off + 3] == ((val >> 16u32) & 0xffu32) as u8,
        code[off + 4] == ((val >> 24u32) & 0xffu32) as u8,
        code[off + 5] == 0xc5u8 && code[off + 6] == 0xf9u8 && code[off + 7] == 0x6eu8 && code[off + 8] == 0xc0u8,
        code[off + 9] == 0xc4u8 && code[off + 10] == 0xe2u8 && code[off + 11] == 0x7du8 && code[off + 12] == 0x58u8 && code[off + 13] == 0xc0u8,
        code[off + 14] == 0xc5u8 && code[off + 15] == 0xfeu8 && code[off + 16] == 0x7fu8 && code[off + 17] == 0x84u8 && code[off + 18] == 0x24u8,
        code[off + 19] == (disp & 0xffu32) as u8 && code[off + 20] == ((disp >> 8u32) & 0xffu32) as u8
            && code[off + 21] == ((disp >> 16u32) & 0xffu32) as u8 && code[off + 22] == ((disp >> 24u32) & 0xffu32) as u8,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 23) as u64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame as int + disp as int) as u64, 32),
        spec_mem_bytes(s.mem, (frame as int + disp as int) as u64, 32) == spec_words8_to_ymm(spec_u32_broadcast8(val)),
{
    let ea = (frame as int + disp as int) as u64;
    let s3 = lemma_cc_bcast_load_ymm(code, code_base, exts, idx, s0, off, val);
    lemma_cc_vex_bits();
    assert(spec_reg64(s3, REG_RSP) == frame);
    lemma_mem_range_writable_subrange(s3, frame, 1384nat, ea, 32);
    lemma_mem_range_no_sink_subrange(s3, frame, 1384nat, ea, 32);
    lemma_sext_u32_small_eq(disp);
    lemma_decode_vex2_vmovdqu_store_rsp(code, off + 14, s3.rip, true, 0u8, 2u8, disp);
    let s4 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s3, 9usize, true, REG_RSP, disp as i64, 0u8, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert(spec_mem_bytes(s4.mem, ea, 32) == spec_ymm(s3, 0u8));
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init8_key_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    key_ptr: u64,
    frame: u64,
    key: Seq<u8>,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= k <= 8,
        exts.len() >= idx + 16,
        key.len() == 32,
        cur.regs == s0.regs && cur.ymm.len() == 512,
        cur.regs.len() == 128,
        spec_reg64(cur, REG_RCX) == key_ptr,
        spec_reg64(cur, REG_RSP) == frame,
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_ranges_disjoint(frame, 1384nat, key_ptr, 32),
        spec_mem_bytes(s0.mem, key_ptr, 32) == key,
        cur.rip == code_base.wrapping_add((if k == 0 { 0x126int } else { 0x126int + 14 + ((k - 1) as int) * 15 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (k * 2) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, (frame + 0x120) as u64, 0x100),
        forall|j: int| 0 <= j < k as int ==>
            #[trigger] spec_mem_bytes(cur.mem, (frame + 0x120 + j * 0x20) as u64, 32)
                == spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(key, j * 4))),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
        sf.regs == s0.regs && sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x19du64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, (frame + 0x120) as u64, 0x100),
        forall|j: int| 0 <= j < 8 ==>
            #[trigger] spec_mem_bytes(sf.mem, (frame + 0x120 + j * 0x20) as u64, 32)
                == spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(key, j * 4))),
    decreases 8 - k,
{
    if k == 8 {
        cur
    } else {
        let off = if k == 0 { 0x126int } else { 0x126int + 14 + ((k - 1) as int) * 15 };
        let disp_kind: u8 = if k == 0 { 0u8 } else { 1u8 };
        let d8 = (k * 4) as u8;
        let blen: usize = if k == 0 { 5usize } else { 6usize };
        let src_ea = (key_ptr as int + (k as int) * 4) as u64;
        let dst_disp = (0x120 + k * 0x20) as u32;
        let dst_ea = (frame as int + dst_disp as int) as u64;
        lemma_mem_bytes_eq_of_outside(s0.mem, cur.mem, (frame + 0x120) as u64, 0x100, key_ptr, 32);
        lemma_mem_range_readable_subrange(cur, key_ptr, 32, src_ea, 4);
        lemma_mem_range_writable_subrange(cur, frame, 1384nat, dst_ea, 32);
        lemma_mem_range_no_sink_subrange(cur, frame, 1384nat, dst_ea, 32);
        if k > 0 {
            assert((d8 as i8) as i64 == d8 as i64) by (bit_vector)
                requires d8 < 128u8;
        }
        lemma_cc_vex_bits();
        assert((0xfau8 | 0x04u8) == 0xfeu8) by (bit_vector);
        assert(((dst_disp >> 16u32) & 0xffu32) as u8 == 0u8 && ((dst_disp >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
            requires dst_disp < 0x1000u32;
        if k == 0 {
            assert((0x120u32 & 0xffu32) as u8 == 0x20u8 && ((0x120u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x126] == 0xc4u8 && code[0x127] == 0xe2u8 && code[0x128] == 0x7du8 && code[0x129] == 0x58u8 && code[0x12a] == 0x01u8
                && code[0x12b] == 0xc5u8 && code[0x12c] == 0xfeu8 && code[0x12d] == 0x7fu8 && code[0x12e] == 0x84u8 && code[0x12f] == 0x24u8
                && code[0x130] == 0x20u8 && code[0x131] == 0x01u8 && code[0x132] == 0u8 && code[0x133] == 0u8);
        } else if k == 1 {
            assert((0x140u32 & 0xffu32) as u8 == 0x40u8 && ((0x140u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x134] == 0xc4u8 && code[0x135] == 0xe2u8 && code[0x136] == 0x7du8 && code[0x137] == 0x58u8 && code[0x138] == 0x41u8 && code[0x139] == 0x04u8
                && code[0x13a] == 0xc5u8 && code[0x13b] == 0xfeu8 && code[0x13c] == 0x7fu8 && code[0x13d] == 0x84u8 && code[0x13e] == 0x24u8
                && code[0x13f] == 0x40u8 && code[0x140] == 0x01u8 && code[0x141] == 0u8 && code[0x142] == 0u8);
        } else if k == 2 {
            assert((0x160u32 & 0xffu32) as u8 == 0x60u8 && ((0x160u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x143] == 0xc4u8 && code[0x144] == 0xe2u8 && code[0x145] == 0x7du8 && code[0x146] == 0x58u8 && code[0x147] == 0x41u8 && code[0x148] == 0x08u8
                && code[0x149] == 0xc5u8 && code[0x14a] == 0xfeu8 && code[0x14b] == 0x7fu8 && code[0x14c] == 0x84u8 && code[0x14d] == 0x24u8
                && code[0x14e] == 0x60u8 && code[0x14f] == 0x01u8 && code[0x150] == 0u8 && code[0x151] == 0u8);
        } else if k == 3 {
            assert((0x180u32 & 0xffu32) as u8 == 0x80u8 && ((0x180u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x152] == 0xc4u8 && code[0x153] == 0xe2u8 && code[0x154] == 0x7du8 && code[0x155] == 0x58u8 && code[0x156] == 0x41u8 && code[0x157] == 0x0cu8
                && code[0x158] == 0xc5u8 && code[0x159] == 0xfeu8 && code[0x15a] == 0x7fu8 && code[0x15b] == 0x84u8 && code[0x15c] == 0x24u8
                && code[0x15d] == 0x80u8 && code[0x15e] == 0x01u8 && code[0x15f] == 0u8 && code[0x160] == 0u8);
        } else if k == 4 {
            assert((0x1a0u32 & 0xffu32) as u8 == 0xa0u8 && ((0x1a0u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x161] == 0xc4u8 && code[0x162] == 0xe2u8 && code[0x163] == 0x7du8 && code[0x164] == 0x58u8 && code[0x165] == 0x41u8 && code[0x166] == 0x10u8
                && code[0x167] == 0xc5u8 && code[0x168] == 0xfeu8 && code[0x169] == 0x7fu8 && code[0x16a] == 0x84u8 && code[0x16b] == 0x24u8
                && code[0x16c] == 0xa0u8 && code[0x16d] == 0x01u8 && code[0x16e] == 0u8 && code[0x16f] == 0u8);
        } else if k == 5 {
            assert((0x1c0u32 & 0xffu32) as u8 == 0xc0u8 && ((0x1c0u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x170] == 0xc4u8 && code[0x171] == 0xe2u8 && code[0x172] == 0x7du8 && code[0x173] == 0x58u8 && code[0x174] == 0x41u8 && code[0x175] == 0x14u8
                && code[0x176] == 0xc5u8 && code[0x177] == 0xfeu8 && code[0x178] == 0x7fu8 && code[0x179] == 0x84u8 && code[0x17a] == 0x24u8
                && code[0x17b] == 0xc0u8 && code[0x17c] == 0x01u8 && code[0x17d] == 0u8 && code[0x17e] == 0u8);
        } else if k == 6 {
            assert((0x1e0u32 & 0xffu32) as u8 == 0xe0u8 && ((0x1e0u32 >> 8u32) & 0xffu32) as u8 == 0x01u8) by (bit_vector);
            assert(code[0x17f] == 0xc4u8 && code[0x180] == 0xe2u8 && code[0x181] == 0x7du8 && code[0x182] == 0x58u8 && code[0x183] == 0x41u8 && code[0x184] == 0x18u8
                && code[0x185] == 0xc5u8 && code[0x186] == 0xfeu8 && code[0x187] == 0x7fu8 && code[0x188] == 0x84u8 && code[0x189] == 0x24u8
                && code[0x18a] == 0xe0u8 && code[0x18b] == 0x01u8 && code[0x18c] == 0u8 && code[0x18d] == 0u8);
        } else {
            assert((0x200u32 & 0xffu32) as u8 == 0x00u8 && ((0x200u32 >> 8u32) & 0xffu32) as u8 == 0x02u8) by (bit_vector);
            assert(code[0x18e] == 0xc4u8 && code[0x18f] == 0xe2u8 && code[0x190] == 0x7du8 && code[0x191] == 0x58u8 && code[0x192] == 0x41u8 && code[0x193] == 0x1cu8
                && code[0x194] == 0xc5u8 && code[0x195] == 0xfeu8 && code[0x196] == 0x7fu8 && code[0x197] == 0x84u8 && code[0x198] == 0x24u8
                && code[0x199] == 0x00u8 && code[0x19a] == 0x02u8 && code[0x19b] == 0u8 && code[0x19c] == 0u8);
        }
        assert(key_ptr.wrapping_add(d8 as u64) == src_ea && frame.wrapping_add(dst_disp as u64) == dst_ea);
        lemma_cc_sext_u8_small_eq(d8);
        lemma_decode_vex3_vpbroadcastd_mem(code, off, cur.rip, true, 0u8, REG_RCX, disp_kind, d8);
        let n1 = lemma_step_vpbroadcastd_mem(code, code_base, exts[(idx + k * 2) as int], cur, blen, true, 0u8, REG_RCX, d8 as i64, src_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, n1, (k * 2) as nat);
        lemma_read_u32_le_bytes(key, (k as int) * 4);
        assert(spec_ymm(n1, 0u8) =~= spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(key, (k as int) * 4))));
        lemma_sext_u32_small_eq(dst_disp);
        lemma_decode_vex2_vmovdqu_store_rsp(code, off + blen as int, n1.rip, true, 0u8, 2u8, dst_disp);
        let n2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + k * 2 + 1) as int], n1, 9usize, true, REG_RSP, dst_disp as i64, 0u8, dst_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, n1, n2, (k * 2 + 1) as nat);
        lemma_mem_eq_outside_mono(n1.mem, n2.mem, dst_ea, 32, (frame + 0x120) as u64, 0x100);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, n2.mem, (frame + 0x120) as u64, 0x100);
        assert forall|j: int| 0 <= j < (k + 1) as int implies
            #[trigger] spec_mem_bytes(n2.mem, (frame + 0x120 + j * 0x20) as u64, 32)
                == spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(key, j * 4))) by {
            if j < k as int {
                lemma_mem_bytes_eq_of_outside(cur.mem, n2.mem, dst_ea, 32, (frame + 0x120 + j * 0x20) as u64, 32);
            }
        };
        lemma_cc_init8_key_loop(code, code_base, exts, idx, s0, n2, key_ptr, frame, key, k + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init8_ctr_07(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 11,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x19du64),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x1e7u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_ymm(s, 1u8) == spec_words8_to_ymm(Seq::new(8, |l: int| l as u32)),
{
    lemma_cc_vex_bits();
    assert(
        code[0x19d] == 0x48u8 && code[0x19e] == 0xb8u8 && code[0x19f] == 0x00u8 && code[0x1a0] == 0x00u8 && code[0x1a1] == 0x00u8 && code[0x1a2] == 0x00u8 && code[0x1a3] == 0x01u8 && code[0x1a4] == 0x00u8 && code[0x1a5] == 0x00u8 && code[0x1a6] == 0x00u8 && code[0x1a7] == 0xc4u8 && code[0x1a8] == 0xe1u8
        && code[0x1a9] == 0xf9u8 && code[0x1aa] == 0x6eu8 && code[0x1ab] == 0xc8u8 && code[0x1ac] == 0x48u8 && code[0x1ad] == 0xb8u8 && code[0x1ae] == 0x02u8 && code[0x1af] == 0x00u8 && code[0x1b0] == 0x00u8 && code[0x1b1] == 0x00u8 && code[0x1b2] == 0x03u8 && code[0x1b3] == 0x00u8 && code[0x1b4] == 0x00u8
        && code[0x1b5] == 0x00u8 && code[0x1b6] == 0xc4u8 && code[0x1b7] == 0xe1u8 && code[0x1b8] == 0xf9u8 && code[0x1b9] == 0x6eu8 && code[0x1ba] == 0xd0u8 && code[0x1bb] == 0xc5u8 && code[0x1bc] == 0xf1u8 && code[0x1bd] == 0x6cu8 && code[0x1be] == 0xcau8 && code[0x1bf] == 0x48u8 && code[0x1c0] == 0xb8u8
        && code[0x1c1] == 0x04u8 && code[0x1c2] == 0x00u8 && code[0x1c3] == 0x00u8 && code[0x1c4] == 0x00u8 && code[0x1c5] == 0x05u8 && code[0x1c6] == 0x00u8 && code[0x1c7] == 0x00u8 && code[0x1c8] == 0x00u8 && code[0x1c9] == 0xc4u8 && code[0x1ca] == 0xe1u8 && code[0x1cb] == 0xf9u8 && code[0x1cc] == 0x6eu8
        && code[0x1cd] == 0xd0u8 && code[0x1ce] == 0x48u8 && code[0x1cf] == 0xb8u8 && code[0x1d0] == 0x06u8 && code[0x1d1] == 0x00u8 && code[0x1d2] == 0x00u8 && code[0x1d3] == 0x00u8 && code[0x1d4] == 0x07u8 && code[0x1d5] == 0x00u8 && code[0x1d6] == 0x00u8 && code[0x1d7] == 0x00u8 && code[0x1d8] == 0xc4u8
        && code[0x1d9] == 0xe1u8 && code[0x1da] == 0xf9u8 && code[0x1db] == 0x6eu8 && code[0x1dc] == 0xd8u8 && code[0x1dd] == 0xc5u8 && code[0x1de] == 0xe9u8 && code[0x1df] == 0x6cu8 && code[0x1e0] == 0xd3u8 && code[0x1e1] == 0xc4u8 && code[0x1e2] == 0xe3u8 && code[0x1e3] == 0x75u8 && code[0x1e4] == 0x38u8
        && code[0x1e5] == 0xcau8 && code[0x1e6] == 0x01u8
    );
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x19fint) == Some((0x0000_0001_0000_0000u64, 0x1a7usize))) by {
        assert((0u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 0u64) by (bit_vector);
        assert((1u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 1u64) by (bit_vector);
        assert((0u64 | (1u64 << 32u64)) == 0x0000_0001_0000_0000u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x1aeint) == Some((0x0000_0003_0000_0002u64, 0x1b6usize))) by {
        assert((2u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 2u64) by (bit_vector);
        assert((3u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 3u64) by (bit_vector);
        assert((2u64 | (3u64 << 32u64)) == 0x0000_0003_0000_0002u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x1c1int) == Some((0x0000_0005_0000_0004u64, 0x1c9usize))) by {
        assert((4u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 4u64) by (bit_vector);
        assert((5u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 5u64) by (bit_vector);
        assert((4u64 | (5u64 << 32u64)) == 0x0000_0005_0000_0004u64) by (bit_vector);
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x1d0int) == Some((0x0000_0007_0000_0006u64, 0x1d8usize))) by {
        assert((6u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 6u64) by (bit_vector);
        assert((7u64 | (0u64 << 8u64) | (0u64 << 16u64) | (0u64 << 24u64)) == 7u64) by (bit_vector);
        assert((6u64 | (7u64 << 32u64)) == 0x0000_0007_0000_0006u64) by (bit_vector);
    };
    lemma_decode_mov_abs_ri64(code, 0x19dint, s0.rip, REG_RAX, 0x0000_0001_0000_0000u64);
    let k1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 10usize, Width::W64, true, REG_RAX, 0x0000_0001_0000_0000u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, k1, 0);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(k1, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x1a7int, k1.rip, true, 1u8, REG_RAX);
    let k2 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 1) as int], k1, 5usize, 1u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k1, k2, 1);
    let k2_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0000_0001_0000_0000u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(k1.ymm, 1u8, k2_v);
    lemma_decode_mov_abs_ri64(code, 0x1acint, k2.rip, REG_RAX, 0x0000_0003_0000_0002u64);
    let k3 = lemma_step_mov_ri(code, code_base, exts[(idx + 2) as int], k2, 10usize, Width::W64, true, REG_RAX, 0x0000_0003_0000_0002u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k2, k3, 2);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(k3, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x1b6int, k3.rip, true, 2u8, REG_RAX);
    let k4 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 3) as int], k3, 5usize, 2u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k3, k4, 3);
    let k4_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0000_0003_0000_0002u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(k3.ymm, 2u8, k4_v);
    lemma_read_write_ymm_diff(k3.ymm, 2u8, 1u8, k4_v);
    lemma_decode_vex2_bin_rr(code, 0x1bbint, k4.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 1u8, 1u8, 2u8);
    let k5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], k4, 4usize, SimdAluOp::Vpunpcklqdq, false, 1u8, 1u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k4, k5, 4);
    let k5_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(k4, 1u8), spec_ymm(k4, 2u8)), false);
    lemma_read_write_ymm_same(k4.ymm, 1u8, k5_v);
    lemma_xmm_eq_ymm_lo(k5, 1u8, k5_v);
    lemma_decode_mov_abs_ri64(code, 0x1bfint, k5.rip, REG_RAX, 0x0000_0005_0000_0004u64);
    let k6 = lemma_step_mov_ri(code, code_base, exts[(idx + 5) as int], k5, 10usize, Width::W64, true, REG_RAX, 0x0000_0005_0000_0004u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k5, k6, 5);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(k6, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x1c9int, k6.rip, true, 2u8, REG_RAX);
    let k7 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 6) as int], k6, 5usize, 2u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k6, k7, 6);
    let k7_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0000_0005_0000_0004u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(k6.ymm, 2u8, k7_v);
    lemma_decode_mov_abs_ri64(code, 0x1ceint, k7.rip, REG_RAX, 0x0000_0007_0000_0006u64);
    let k8 = lemma_step_mov_ri(code, code_base, exts[(idx + 7) as int], k7, 10usize, Width::W64, true, REG_RAX, 0x0000_0007_0000_0006u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k7, k8, 7);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(k8, r) == spec_reg64(s0, r));
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x1d8int, k8.rip, true, 3u8, REG_RAX);
    let k9 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[(idx + 8) as int], k8, 5usize, 3u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k8, k9, 8);
    let k9_v = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(0x0000_0007_0000_0006u64, i) } else { 0u8 });
    lemma_read_write_ymm_same(k8.ymm, 3u8, k9_v);
    lemma_read_write_ymm_diff(k8.ymm, 3u8, 2u8, k9_v);
    lemma_decode_vex2_bin_rr(code, 0x1ddint, k9.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 2u8, 2u8, 3u8);
    let k10 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 9) as int], k9, 4usize, SimdAluOp::Vpunpcklqdq, false, 2u8, 2u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k9, k10, 9);
    let k10_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(k9, 2u8), spec_ymm(k9, 3u8)), false);
    lemma_read_write_ymm_same(k9.ymm, 2u8, k10_v);
    lemma_xmm_eq_ymm_lo(k10, 2u8, k10_v);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(k10, r) == spec_reg64(s0, r));
    assert(spec_xmm(k5, 1u8) =~= spec_words4_to_xmm(0u32, 1u32, 2u32, 3u32)) by {
        assert(spec_extract_byte(0x0000_0001_0000_0000u64, 0) == 0u8 && spec_extract_byte(0x0000_0001_0000_0000u64, 1) == 0u8
            && spec_extract_byte(0x0000_0001_0000_0000u64, 2) == 0u8 && spec_extract_byte(0x0000_0001_0000_0000u64, 3) == 0u8
            && spec_extract_byte(0x0000_0001_0000_0000u64, 4) == 1u8 && spec_extract_byte(0x0000_0001_0000_0000u64, 5) == 0u8
            && spec_extract_byte(0x0000_0001_0000_0000u64, 6) == 0u8 && spec_extract_byte(0x0000_0001_0000_0000u64, 7) == 0u8) by (bit_vector);
        assert(spec_extract_byte(0x0000_0003_0000_0002u64, 0) == 2u8 && spec_extract_byte(0x0000_0003_0000_0002u64, 1) == 0u8
            && spec_extract_byte(0x0000_0003_0000_0002u64, 2) == 0u8 && spec_extract_byte(0x0000_0003_0000_0002u64, 3) == 0u8
            && spec_extract_byte(0x0000_0003_0000_0002u64, 4) == 3u8 && spec_extract_byte(0x0000_0003_0000_0002u64, 5) == 0u8
            && spec_extract_byte(0x0000_0003_0000_0002u64, 6) == 0u8 && spec_extract_byte(0x0000_0003_0000_0002u64, 7) == 0u8) by (bit_vector);
        lemma_u32_byte_eq_shift(0u32, 0); lemma_u32_byte_eq_shift(0u32, 1); lemma_u32_byte_eq_shift(0u32, 2); lemma_u32_byte_eq_shift(0u32, 3);
        lemma_u32_byte_eq_shift(1u32, 0); lemma_u32_byte_eq_shift(1u32, 1); lemma_u32_byte_eq_shift(1u32, 2); lemma_u32_byte_eq_shift(1u32, 3);
        lemma_u32_byte_eq_shift(2u32, 0); lemma_u32_byte_eq_shift(2u32, 1); lemma_u32_byte_eq_shift(2u32, 2); lemma_u32_byte_eq_shift(2u32, 3);
        lemma_u32_byte_eq_shift(3u32, 0); lemma_u32_byte_eq_shift(3u32, 1); lemma_u32_byte_eq_shift(3u32, 2); lemma_u32_byte_eq_shift(3u32, 3);
        assert(spec_u32_byte(0u32, 0) == 0u8 && spec_u32_byte(0u32, 1) == 0u8 && spec_u32_byte(0u32, 2) == 0u8 && spec_u32_byte(0u32, 3) == 0u8
            && spec_u32_byte(1u32, 0) == 1u8 && spec_u32_byte(1u32, 1) == 0u8 && spec_u32_byte(1u32, 2) == 0u8 && spec_u32_byte(1u32, 3) == 0u8
            && spec_u32_byte(2u32, 0) == 2u8 && spec_u32_byte(2u32, 1) == 0u8 && spec_u32_byte(2u32, 2) == 0u8 && spec_u32_byte(2u32, 3) == 0u8
            && spec_u32_byte(3u32, 0) == 3u8 && spec_u32_byte(3u32, 1) == 0u8 && spec_u32_byte(3u32, 2) == 0u8 && spec_u32_byte(3u32, 3) == 0u8) by (bit_vector);
        assert(spec_ymm(k4, 1u8) == k2_v);
        assert(spec_ymm(k4, 2u8) == k4_v);
        assert forall|i: int| 0 <= i < 16 implies k5_v[i] == spec_words4_to_xmm(0u32, 1u32, 2u32, 3u32)[i] by {
            assert(k5_v[i] == uws_x86_ct::isa::simd::spec_eval_simd_bin_byte(SimdAluOp::Vpunpcklqdq, k2_v, k4_v, i));
            if i < 8 {
                assert(k5_v[i] == k2_v[i]);
                if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {}
                else if i == 4 {} else if i == 5 {} else if i == 6 {} else {}
            } else {
                assert(k5_v[i] == k4_v[i - 8]);
                if i == 8 {} else if i == 9 {} else if i == 10 {} else if i == 11 {}
                else if i == 12 {} else if i == 13 {} else if i == 14 {} else {}
            }
        };
        assert(k5_v.subrange(0, 16) =~= spec_words4_to_xmm(0u32, 1u32, 2u32, 3u32));
    };
    assert(spec_xmm(k10, 1u8) == spec_xmm(k5, 1u8)) by {
        lemma_read_write_ymm_diff(k6.ymm, 2u8, 1u8, k7_v);
        lemma_read_write_ymm_diff(k8.ymm, 3u8, 1u8, k9_v);
        lemma_read_write_ymm_diff(k9.ymm, 2u8, 1u8, k10_v);
    };
    assert(spec_xmm(k10, 2u8) =~= spec_words4_to_xmm(4u32, 5u32, 6u32, 7u32)) by {
        assert(spec_extract_byte(0x0000_0005_0000_0004u64, 0) == 4u8 && spec_extract_byte(0x0000_0005_0000_0004u64, 1) == 0u8
            && spec_extract_byte(0x0000_0005_0000_0004u64, 2) == 0u8 && spec_extract_byte(0x0000_0005_0000_0004u64, 3) == 0u8
            && spec_extract_byte(0x0000_0005_0000_0004u64, 4) == 5u8 && spec_extract_byte(0x0000_0005_0000_0004u64, 5) == 0u8
            && spec_extract_byte(0x0000_0005_0000_0004u64, 6) == 0u8 && spec_extract_byte(0x0000_0005_0000_0004u64, 7) == 0u8) by (bit_vector);
        assert(spec_extract_byte(0x0000_0007_0000_0006u64, 0) == 6u8 && spec_extract_byte(0x0000_0007_0000_0006u64, 1) == 0u8
            && spec_extract_byte(0x0000_0007_0000_0006u64, 2) == 0u8 && spec_extract_byte(0x0000_0007_0000_0006u64, 3) == 0u8
            && spec_extract_byte(0x0000_0007_0000_0006u64, 4) == 7u8 && spec_extract_byte(0x0000_0007_0000_0006u64, 5) == 0u8
            && spec_extract_byte(0x0000_0007_0000_0006u64, 6) == 0u8 && spec_extract_byte(0x0000_0007_0000_0006u64, 7) == 0u8) by (bit_vector);
        lemma_u32_byte_eq_shift(4u32, 0); lemma_u32_byte_eq_shift(4u32, 1); lemma_u32_byte_eq_shift(4u32, 2); lemma_u32_byte_eq_shift(4u32, 3);
        lemma_u32_byte_eq_shift(5u32, 0); lemma_u32_byte_eq_shift(5u32, 1); lemma_u32_byte_eq_shift(5u32, 2); lemma_u32_byte_eq_shift(5u32, 3);
        lemma_u32_byte_eq_shift(6u32, 0); lemma_u32_byte_eq_shift(6u32, 1); lemma_u32_byte_eq_shift(6u32, 2); lemma_u32_byte_eq_shift(6u32, 3);
        lemma_u32_byte_eq_shift(7u32, 0); lemma_u32_byte_eq_shift(7u32, 1); lemma_u32_byte_eq_shift(7u32, 2); lemma_u32_byte_eq_shift(7u32, 3);
        assert(spec_u32_byte(4u32, 0) == 4u8 && spec_u32_byte(4u32, 1) == 0u8 && spec_u32_byte(4u32, 2) == 0u8 && spec_u32_byte(4u32, 3) == 0u8
            && spec_u32_byte(5u32, 0) == 5u8 && spec_u32_byte(5u32, 1) == 0u8 && spec_u32_byte(5u32, 2) == 0u8 && spec_u32_byte(5u32, 3) == 0u8
            && spec_u32_byte(6u32, 0) == 6u8 && spec_u32_byte(6u32, 1) == 0u8 && spec_u32_byte(6u32, 2) == 0u8 && spec_u32_byte(6u32, 3) == 0u8
            && spec_u32_byte(7u32, 0) == 7u8 && spec_u32_byte(7u32, 1) == 0u8 && spec_u32_byte(7u32, 2) == 0u8 && spec_u32_byte(7u32, 3) == 0u8) by (bit_vector);
        assert(spec_ymm(k9, 2u8) == k7_v);
        assert(spec_ymm(k9, 3u8) == k9_v);
        assert forall|i: int| 0 <= i < 16 implies k10_v[i] == spec_words4_to_xmm(4u32, 5u32, 6u32, 7u32)[i] by {
            assert(k10_v[i] == uws_x86_ct::isa::simd::spec_eval_simd_bin_byte(SimdAluOp::Vpunpcklqdq, k7_v, k9_v, i));
            if i < 8 {
                assert(k10_v[i] == k7_v[i]);
                if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {}
                else if i == 4 {} else if i == 5 {} else if i == 6 {} else {}
            } else {
                assert(k10_v[i] == k9_v[i - 8]);
                if i == 8 {} else if i == 9 {} else if i == 10 {} else if i == 11 {}
                else if i == 12 {} else if i == 13 {} else if i == 14 {} else {}
            }
        };
        assert(k10_v.subrange(0, 16) =~= spec_words4_to_xmm(4u32, 5u32, 6u32, 7u32));
    };
    lemma_decode_vex3_vinserti128_rr(code, 0x1e1int, k10.rip, 1u8, 1u8, 2u8, 1u8);
    let k11 = lemma_step_simd_bin_imm_rr(code, code_base, exts[(idx + 10) as int], k10, 6usize, SimdBinImmOp::Vinserti128, true, 1u8, 1u8, 2u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k10, k11, 10);
    let k11_v = spec_zero_upper_32(spec_eval_simd_bin_imm(SimdBinImmOp::Vinserti128, spec_ymm(k10, 1u8), spec_ymm(k10, 2u8), 1u8), true);
    lemma_read_write_ymm_same(k10.ymm, 1u8, k11_v);
    let inc07 = Seq::new(8, |l: int| l as u32);
    assert(spec_ymm(k11, 1u8) =~= spec_words8_to_ymm(inc07)) by {
        assert((1u8 & 1u8) != 0u8) by (bit_vector);
        assert forall|l: int, b: int| 0 <= l < 8 && 0 <= b < 4 implies #[trigger] spec_u32_byte(l as u32, b) == (if b == 0 { l as u8 } else { 0u8 }) by {
            lemma_u32_byte_eq_shift(l as u32, b);
            let lu = l as u32; let bu = b as u32;
            assert(((lu >> (bu * 8u32)) & 0xffu32) as u8 == (if bu == 0u32 { lu as u8 } else { 0u8 })) by (bit_vector)
                requires lu < 8u32, bu < 4u32;
        };
        assert forall|i: int| 0 <= i < 32 implies k11_v[i] == spec_words8_to_ymm(inc07)[i] by {
            if i < 16 {
                assert(k11_v[i] == spec_ymm(k10, 1u8)[i]);
                assert(spec_ymm(k10, 1u8)[i] == spec_xmm(k10, 1u8)[i]);
            } else {
                assert(k11_v[i] == spec_ymm(k10, 2u8)[i - 16]);
                assert(spec_ymm(k10, 2u8)[i - 16] == spec_xmm(k10, 2u8)[i - 16]);
            }
        };
    };
    k11
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init8_ctr(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    start_ctr: u32,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 15,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x19du64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == start_ctr as u64,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(s0, frame, 1384nat),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x1fdu64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x220) as u64, 32),
        spec_mem_bytes(s.mem, (frame + 0x220) as u64, 32)
            == spec_words8_to_ymm(Seq::new(8, |l: int| start_ctr.wrapping_add(l as u32))),
{
    lemma_cc_vex_bits();
    assert(
        code[0x1e7] == 0xc5u8 && code[0x1e8] == 0xf9u8 && code[0x1e9] == 0x6eu8 && code[0x1ea] == 0xc2u8 && code[0x1eb] == 0xc4u8 && code[0x1ec] == 0xe2u8 && code[0x1ed] == 0x7du8 && code[0x1ee] == 0x58u8 && code[0x1ef] == 0xc0u8 && code[0x1f0] == 0xc5u8
        && code[0x1f1] == 0xfdu8 && code[0x1f2] == 0xfeu8 && code[0x1f3] == 0xc1u8 && code[0x1f4] == 0xc5u8 && code[0x1f5] == 0xfeu8 && code[0x1f6] == 0x7fu8 && code[0x1f7] == 0x84u8 && code[0x1f8] == 0x24u8 && code[0x1f9] == 0x20u8 && code[0x1fa] == 0x02u8 && code[0x1fb] == 0x00u8 && code[0x1fc] == 0x00u8
    );
    assert((0x220u32 & 0xffu32) as u8 == 0x20u8 && ((0x220u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x220u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x220u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let k11 = lemma_cc_init8_ctr_07(code, code_base, exts, idx, s0);
    let inc07 = Seq::new(8, |l: int| l as u32);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x1e7int, k11.rip, false, 0u8, REG_RDX);
    let k12 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[(idx + 11) as int], k11, 4usize, 0u8, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k11, k12, 11);
    let k12_v = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(k11, REG_RDX) & 0xffff_ffffu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(k11.ymm, 0u8, k12_v);
    lemma_decode_vex3_vpbroadcastd_reg(code, 0x1ebint, k12.rip, true, 0u8, 0u8);
    let k13 = lemma_step_vpbroadcastd_reg(code, code_base, exts[(idx + 12) as int], k12, 5usize, true, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k12, k13, 12);
    let k13_v = Seq::new(32, |i: int| spec_ymm(k12, 0u8)[i % 4]);
    lemma_read_write_ymm_same(k12.ymm, 0u8, k13_v);
    assert(spec_ymm(k13, 0u8) =~= spec_words8_to_ymm(spec_u32_broadcast8(start_ctr))) by {
        let rdx = spec_reg64(k11, REG_RDX) & 0xffff_ffffu64;
        lemma_u32_byte_eq_shift(start_ctr, 0); lemma_u32_byte_eq_shift(start_ctr, 1);
        lemma_u32_byte_eq_shift(start_ctr, 2); lemma_u32_byte_eq_shift(start_ctr, 3);
        assert((rdx & 0xffu64) as u8 == ((start_ctr >> 0u32) & 0xffu32) as u8
            && ((rdx >> 8u64) & 0xffu64) as u8 == ((start_ctr >> 8u32) & 0xffu32) as u8
            && ((rdx >> 16u64) & 0xffu64) as u8 == ((start_ctr >> 16u32) & 0xffu32) as u8
            && ((rdx >> 24u64) & 0xffu64) as u8 == ((start_ctr >> 24u32) & 0xffu32) as u8) by (bit_vector)
            requires rdx == start_ctr as u64;
    };
    assert(spec_ymm(k13, 1u8) == spec_ymm(k11, 1u8)) by {
        lemma_read_write_ymm_diff(k11.ymm, 0u8, 1u8, k12_v);
        lemma_read_write_ymm_diff(k12.ymm, 0u8, 1u8, k13_v);
    };
    lemma_decode_vex2_bin_rr(code, 0x1f0int, k13.rip, 0xfeu8, SimdAluOp::Vpaddd, true, 0u8, 0u8, 1u8);
    let k14 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 13) as int], k13, 4usize, SimdAluOp::Vpaddd, true, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k13, k14, 13);
    let k14_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(k13, 0u8), spec_ymm(k13, 1u8)), true);
    lemma_read_write_ymm_same(k13.ymm, 0u8, k14_v);
    lemma_vpaddd_8(spec_u32_broadcast8(start_ctr), inc07);
    assert(spec_ymm(k14, 0u8) =~= spec_words8_to_ymm(Seq::new(8, |l: int| start_ctr.wrapping_add(l as u32))));
    lemma_mem_range_writable_subrange(k14, frame, 1384nat, (frame + 0x220) as u64, 32);
    lemma_mem_range_no_sink_subrange(k14, frame, 1384nat, (frame + 0x220) as u64, 32);
    lemma_sext_u32_small_eq(0x220u32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x1f4int, k14.rip, true, 0u8, 2u8, 0x220u32);
    let k15 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 14) as int], k14, 9usize, true, REG_RSP, 0x220i64, 0u8, (frame + 0x220) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k14, k15, 14);
    k15
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init8(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    key_ptr: u64,
    start_ctr: u32,
    nonce_ptr: u64,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 58,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xcau64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == key_ptr,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R8) == nonce_ptr,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_ranges_disjoint(frame, 1384nat, key_ptr, 32),
        spec_ranges_disjoint(frame, 1384nat, nonce_ptr, 12),
        key == spec_mem_bytes(s0.mem, key_ptr, 32),
        nonce == spec_mem_bytes(s0.mem, nonce_ptr, 12),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 58) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x242u64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside2(s0.mem, s.mem, (frame + 0xa0) as u64, 0x200, (frame + 0x2e0) as u64, 0x20),
        spec_mem_bytes(s.mem, (frame + 0x2e0) as u64, 32) == spec_words8_to_ymm(spec_u32_broadcast8(8u32)),
        forall|r: int| 0 <= r < 16 ==>
            spec_mem_bytes(s.mem, (frame + 0xa0 + r * 0x20) as u64, 32)
                == spec_words8_to_ymm(#[trigger] spec_cc_init8_state(key, start_ctr, nonce)[r]),
{
    lemma_cc_vex_bits();
    assert(
        code[0xca] == 0xb8u8 && code[0xcb] == 0x65u8 && code[0xcc] == 0x78u8 && code[0xcd] == 0x70u8 && code[0xce] == 0x61u8 && code[0xcf] == 0xc5u8 && code[0xd0] == 0xf9u8 && code[0xd1] == 0x6eu8 && code[0xd2] == 0xc0u8 && code[0xd3] == 0xc4u8 && code[0xd4] == 0xe2u8 && code[0xd5] == 0x7du8
        && code[0xd6] == 0x58u8 && code[0xd7] == 0xc0u8 && code[0xd8] == 0xc5u8 && code[0xd9] == 0xfeu8 && code[0xda] == 0x7fu8 && code[0xdb] == 0x84u8 && code[0xdc] == 0x24u8 && code[0xdd] == 0xa0u8 && code[0xde] == 0x00u8 && code[0xdf] == 0x00u8 && code[0xe0] == 0x00u8 && code[0xe1] == 0xb8u8
        && code[0xe2] == 0x6eu8 && code[0xe3] == 0x64u8 && code[0xe4] == 0x20u8 && code[0xe5] == 0x33u8 && code[0xe6] == 0xc5u8 && code[0xe7] == 0xf9u8 && code[0xe8] == 0x6eu8 && code[0xe9] == 0xc0u8 && code[0xea] == 0xc4u8 && code[0xeb] == 0xe2u8 && code[0xec] == 0x7du8 && code[0xed] == 0x58u8
        && code[0xee] == 0xc0u8 && code[0xef] == 0xc5u8 && code[0xf0] == 0xfeu8 && code[0xf1] == 0x7fu8 && code[0xf2] == 0x84u8 && code[0xf3] == 0x24u8 && code[0xf4] == 0xc0u8 && code[0xf5] == 0x00u8 && code[0xf6] == 0x00u8 && code[0xf7] == 0x00u8 && code[0xf8] == 0xb8u8 && code[0xf9] == 0x32u8
        && code[0xfa] == 0x2du8 && code[0xfb] == 0x62u8 && code[0xfc] == 0x79u8 && code[0xfd] == 0xc5u8 && code[0xfe] == 0xf9u8 && code[0xff] == 0x6eu8 && code[0x100] == 0xc0u8 && code[0x101] == 0xc4u8 && code[0x102] == 0xe2u8 && code[0x103] == 0x7du8 && code[0x104] == 0x58u8 && code[0x105] == 0xc0u8
        && code[0x106] == 0xc5u8 && code[0x107] == 0xfeu8 && code[0x108] == 0x7fu8 && code[0x109] == 0x84u8 && code[0x10a] == 0x24u8 && code[0x10b] == 0xe0u8 && code[0x10c] == 0x00u8 && code[0x10d] == 0x00u8 && code[0x10e] == 0x00u8 && code[0x10f] == 0xb8u8 && code[0x110] == 0x74u8 && code[0x111] == 0x65u8
        && code[0x112] == 0x20u8 && code[0x113] == 0x6bu8 && code[0x114] == 0xc5u8 && code[0x115] == 0xf9u8 && code[0x116] == 0x6eu8 && code[0x117] == 0xc0u8 && code[0x118] == 0xc4u8 && code[0x119] == 0xe2u8 && code[0x11a] == 0x7du8 && code[0x11b] == 0x58u8 && code[0x11c] == 0xc0u8 && code[0x11d] == 0xc5u8
        && code[0x11e] == 0xfeu8 && code[0x11f] == 0x7fu8 && code[0x120] == 0x84u8 && code[0x121] == 0x24u8 && code[0x122] == 0x00u8 && code[0x123] == 0x01u8 && code[0x124] == 0x00u8 && code[0x125] == 0x00u8
    );
    assert(
        code[0x1fd] == 0xc4u8 && code[0x1fe] == 0xc2u8 && code[0x1ff] == 0x7du8 && code[0x200] == 0x58u8 && code[0x201] == 0x00u8 && code[0x202] == 0xc5u8 && code[0x203] == 0xfeu8 && code[0x204] == 0x7fu8 && code[0x205] == 0x84u8 && code[0x206] == 0x24u8 && code[0x207] == 0x40u8 && code[0x208] == 0x02u8
        && code[0x209] == 0x00u8 && code[0x20a] == 0x00u8 && code[0x20b] == 0xc4u8 && code[0x20c] == 0xc2u8 && code[0x20d] == 0x7du8 && code[0x20e] == 0x58u8 && code[0x20f] == 0x40u8 && code[0x210] == 0x04u8 && code[0x211] == 0xc5u8 && code[0x212] == 0xfeu8 && code[0x213] == 0x7fu8 && code[0x214] == 0x84u8
        && code[0x215] == 0x24u8 && code[0x216] == 0x60u8 && code[0x217] == 0x02u8 && code[0x218] == 0x00u8 && code[0x219] == 0x00u8 && code[0x21a] == 0xc4u8 && code[0x21b] == 0xc2u8 && code[0x21c] == 0x7du8 && code[0x21d] == 0x58u8 && code[0x21e] == 0x40u8 && code[0x21f] == 0x08u8 && code[0x220] == 0xc5u8
        && code[0x221] == 0xfeu8 && code[0x222] == 0x7fu8 && code[0x223] == 0x84u8 && code[0x224] == 0x24u8 && code[0x225] == 0x80u8 && code[0x226] == 0x02u8 && code[0x227] == 0x00u8 && code[0x228] == 0x00u8 && code[0x229] == 0xb8u8 && code[0x22a] == 0x08u8 && code[0x22b] == 0x00u8 && code[0x22c] == 0x00u8
        && code[0x22d] == 0x00u8 && code[0x22e] == 0xc5u8 && code[0x22f] == 0xf9u8 && code[0x230] == 0x6eu8 && code[0x231] == 0xc0u8 && code[0x232] == 0xc4u8 && code[0x233] == 0xe2u8 && code[0x234] == 0x7du8 && code[0x235] == 0x58u8 && code[0x236] == 0xc0u8 && code[0x237] == 0xc5u8 && code[0x238] == 0xfeu8
        && code[0x239] == 0x7fu8 && code[0x23a] == 0x84u8 && code[0x23b] == 0x24u8 && code[0x23c] == 0xe0u8 && code[0x23d] == 0x02u8 && code[0x23e] == 0x00u8 && code[0x23f] == 0x00u8 && code[0x240] == 0x31u8 && code[0x241] == 0xc0u8
    );
    assert(
        (0x6170_7865u32 & 0xffu32) as u8 == 0x65u8 && ((0x6170_7865u32 >> 8u32) & 0xffu32) as u8 == 0x78u8
        && ((0x6170_7865u32 >> 16u32) & 0xffu32) as u8 == 0x70u8 && ((0x6170_7865u32 >> 24u32) & 0xffu32) as u8 == 0x61u8
        && (0x3320_646eu32 & 0xffu32) as u8 == 0x6eu8 && ((0x3320_646eu32 >> 8u32) & 0xffu32) as u8 == 0x64u8
        && ((0x3320_646eu32 >> 16u32) & 0xffu32) as u8 == 0x20u8 && ((0x3320_646eu32 >> 24u32) & 0xffu32) as u8 == 0x33u8
        && (0x7962_2d32u32 & 0xffu32) as u8 == 0x32u8 && ((0x7962_2d32u32 >> 8u32) & 0xffu32) as u8 == 0x2du8
        && ((0x7962_2d32u32 >> 16u32) & 0xffu32) as u8 == 0x62u8 && ((0x7962_2d32u32 >> 24u32) & 0xffu32) as u8 == 0x79u8
        && (0x6b20_6574u32 & 0xffu32) as u8 == 0x74u8 && ((0x6b20_6574u32 >> 8u32) & 0xffu32) as u8 == 0x65u8
        && ((0x6b20_6574u32 >> 16u32) & 0xffu32) as u8 == 0x20u8 && ((0x6b20_6574u32 >> 24u32) & 0xffu32) as u8 == 0x6bu8
        && (8u32 & 0xffu32) as u8 == 8u8 && ((8u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((8u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((8u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0xa0u32 & 0xffu32) as u8 == 0xa0u8 && ((0xa0u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xa0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xa0u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0xc0u32 & 0xffu32) as u8 == 0xc0u8 && ((0xc0u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xc0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xc0u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0xe0u32 & 0xffu32) as u8 == 0xe0u8 && ((0xe0u32 >> 8u32) & 0xffu32) as u8 == 0u8
        && ((0xe0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0xe0u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x100u32 & 0xffu32) as u8 == 0x00u8 && ((0x100u32 >> 8u32) & 0xffu32) as u8 == 0x01u8
        && ((0x100u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x100u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x240u32 & 0xffu32) as u8 == 0x40u8 && ((0x240u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x240u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x240u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x260u32 & 0xffu32) as u8 == 0x60u8 && ((0x260u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x260u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x260u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x280u32 & 0xffu32) as u8 == 0x80u8 && ((0x280u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x280u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x280u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x2e0u32 & 0xffu32) as u8 == 0xe0u8 && ((0x2e0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2e0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2e0u32 >> 24u32) & 0xffu32) as u8 == 0u8
    ) by (bit_vector);
    let c0 = lemma_cc_bcast_u32_imm(code, code_base, exts, idx, s0, 0xcaint, 0x6170_7865u32, frame, 0xa0u32);
    let c1 = lemma_cc_bcast_u32_imm(code, code_base, exts, idx + 4, c0, 0xe1int, 0x3320_646eu32, frame, 0xc0u32);
    lemma_exec_seq(code, code_base, exts, idx, s0, c0, c1, 4, 4);
    let c2 = lemma_cc_bcast_u32_imm(code, code_base, exts, idx + 8, c1, 0xf8int, 0x7962_2d32u32, frame, 0xe0u32);
    lemma_exec_seq(code, code_base, exts, idx, s0, c1, c2, 8, 4);
    let c3 = lemma_cc_bcast_u32_imm(code, code_base, exts, idx + 12, c2, 0x10fint, 0x6b20_6574u32, frame, 0x100u32);
    lemma_exec_seq(code, code_base, exts, idx, s0, c2, c3, 12, 4);
    lemma_mem_bytes_eq_of_outside(s0.mem, c3.mem, (frame + 0xa0) as u64, 0x80, key_ptr, 32);
    let kl = lemma_cc_init8_key_loop(code, code_base, exts, idx + 16, c3, c3, key_ptr, frame, key, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, c3, kl, 16, 16);
    assert(forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(kl, r) == spec_reg64(s0, r));
    // [32..47] ctr vec at [frame+0x220]
    let k15 = lemma_cc_init8_ctr(code, code_base, exts, idx + 32, kl, start_ctr, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, kl, k15, 32, 15);
    assert forall|r: int| 0 <= r < 12 implies #[trigger] spec_mem_bytes(k15.mem, (frame + 0xa0 + r * 0x20) as u64, 32) == spec_mem_bytes(kl.mem, (frame + 0xa0 + r * 0x20) as u64, 32) by {
        lemma_mem_bytes_eq_of_outside(kl.mem, k15.mem, (frame + 0x220) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
    };
    // [47..53] 3x nonce broadcast from [r8 + 0/4/8] -> [rsp + 0x240/0x260/0x280]
    lemma_mem_bytes_eq_of_outside(s0.mem, k15.mem, (frame + 0xa0) as u64, 0x1a0, nonce_ptr, 12);
    lemma_mem_range_readable_subrange(k15, nonce_ptr, 12, nonce_ptr, 4);
    lemma_mem_range_readable_subrange(k15, nonce_ptr, 12, (nonce_ptr + 4) as u64, 4);
    lemma_mem_range_readable_subrange(k15, nonce_ptr, 12, (nonce_ptr + 8) as u64, 4);
    lemma_decode_vex3_vpbroadcastd_mem(code, 0x1fdint, k15.rip, true, 0u8, REG_R8, 0u8, 0u8);
    let n0a = lemma_step_vpbroadcastd_mem(code, code_base, exts[(idx + 47) as int], k15, 5usize, true, 0u8, REG_R8, 0i64, nonce_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, k15, n0a, 47);
    lemma_mem_range_writable_subrange(n0a, frame, 1384nat, (frame + 0x240) as u64, 32);
    lemma_mem_range_no_sink_subrange(n0a, frame, 1384nat, (frame + 0x240) as u64, 32);
    lemma_sext_u32_small_eq(0x240u32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x202int, n0a.rip, true, 0u8, 2u8, 0x240u32);
    let n0b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 48) as int], n0a, 9usize, true, REG_RSP, 0x240i64, 0u8, (frame + 0x240) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, n0a, n0b, 48);
    lemma_cc_sext_u8_small_eq(4u8);
    lemma_cc_sext_u8_small_eq(8u8);
    lemma_decode_vex3_vpbroadcastd_mem(code, 0x20bint, n0b.rip, true, 0u8, REG_R8, 1u8, 4u8);
    let n1a = lemma_step_vpbroadcastd_mem(code, code_base, exts[(idx + 49) as int], n0b, 6usize, true, 0u8, REG_R8, 4i64, (nonce_ptr + 4) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, n0b, n1a, 49);
    lemma_mem_range_writable_subrange(n1a, frame, 1384nat, (frame + 0x260) as u64, 32);
    lemma_mem_range_no_sink_subrange(n1a, frame, 1384nat, (frame + 0x260) as u64, 32);
    lemma_sext_u32_small_eq(0x260u32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x211int, n1a.rip, true, 0u8, 2u8, 0x260u32);
    let n1b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 50) as int], n1a, 9usize, true, REG_RSP, 0x260i64, 0u8, (frame + 0x260) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, n1a, n1b, 50);
    lemma_decode_vex3_vpbroadcastd_mem(code, 0x21aint, n1b.rip, true, 0u8, REG_R8, 1u8, 8u8);
    let n2a = lemma_step_vpbroadcastd_mem(code, code_base, exts[(idx + 51) as int], n1b, 6usize, true, 0u8, REG_R8, 8i64, (nonce_ptr + 8) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, n1b, n2a, 51);
    lemma_mem_range_writable_subrange(n2a, frame, 1384nat, (frame + 0x280) as u64, 32);
    lemma_mem_range_no_sink_subrange(n2a, frame, 1384nat, (frame + 0x280) as u64, 32);
    lemma_sext_u32_small_eq(0x280u32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x220int, n2a.rip, true, 0u8, 2u8, 0x280u32);
    let n2b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 52) as int], n2a, 9usize, true, REG_RSP, 0x280i64, 0u8, (frame + 0x280) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, n2a, n2b, 52);
    // [53..57] inc8 = broadcast(8) -> [frame+0x2e0]
    let inc = lemma_cc_bcast_u32_imm(code, code_base, exts, idx + 53, n2b, 0x229int, 8u32, frame, 0x2e0u32);
    lemma_exec_seq(code, code_base, exts, idx, s0, n2b, inc, 53, 4);
    // [57] xor eax, eax
    lemma_decode_xor_rr32(code, 0x240int, inc.rip, REG_RAX, REG_RAX);
    let sf = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 57) as int], inc, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(inc.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, inc, sf, 57);
    assert(sf.mem == inc.mem);
    assert(forall|r: int| 0 <= r < 12 ==> #[trigger] spec_mem_bytes(sf.mem, (frame + 0xa0 + r * 0x20) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[r])) by {
        assert forall|r: int| 0 <= r < 12 implies #[trigger] spec_mem_bytes(sf.mem, (frame + 0xa0 + r * 0x20) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[r]) by {
            lemma_mem_bytes_eq_of_outside(k15.mem, n0b.mem, (frame + 0x240) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(n0b.mem, n1b.mem, (frame + 0x260) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(n1b.mem, n2b.mem, (frame + 0x280) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(n2b.mem, inc.mem, (frame + 0x2e0) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
            assert(spec_mem_bytes(k15.mem, (frame + 0xa0 + r * 0x20) as u64, 32) == spec_mem_bytes(kl.mem, (frame + 0xa0 + r * 0x20) as u64, 32));
            if r < 4 {
                lemma_mem_bytes_eq_of_outside(c3.mem, kl.mem, (frame + 0x120) as u64, 0x100, (frame + 0xa0 + r * 0x20) as u64, 32);
                if r == 0 {
                    lemma_mem_bytes_eq_of_outside(c0.mem, c1.mem, (frame + 0xc0) as u64, 32, (frame + 0xa0) as u64, 32);
                    lemma_mem_bytes_eq_of_outside(c1.mem, c2.mem, (frame + 0xe0) as u64, 32, (frame + 0xa0) as u64, 32);
                    lemma_mem_bytes_eq_of_outside(c2.mem, c3.mem, (frame + 0x100) as u64, 32, (frame + 0xa0) as u64, 32);
                } else if r == 1 {
                    lemma_mem_bytes_eq_of_outside(c1.mem, c2.mem, (frame + 0xe0) as u64, 32, (frame + 0xc0) as u64, 32);
                    lemma_mem_bytes_eq_of_outside(c2.mem, c3.mem, (frame + 0x100) as u64, 32, (frame + 0xc0) as u64, 32);
                } else if r == 2 {
                    lemma_mem_bytes_eq_of_outside(c2.mem, c3.mem, (frame + 0x100) as u64, 32, (frame + 0xe0) as u64, 32);
                }
            } else {
                let j = r - 4;
                assert(0 <= j < 8);
                assert(spec_mem_bytes(kl.mem, (frame + 0x120 + j * 0x20) as u64, 32)
                    == spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(key, j * 4))));
            }
        };
    };
    assert(spec_mem_bytes(sf.mem, (frame + 0x220) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[12])) by {
        lemma_mem_bytes_eq_of_outside(k15.mem, n0b.mem, (frame + 0x240) as u64, 32, (frame + 0x220) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n0b.mem, n1b.mem, (frame + 0x260) as u64, 32, (frame + 0x220) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n1b.mem, n2b.mem, (frame + 0x280) as u64, 32, (frame + 0x220) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n2b.mem, inc.mem, (frame + 0x2e0) as u64, 32, (frame + 0x220) as u64, 32);
    };
    assert(spec_mem_bytes(sf.mem, (frame + 0x240) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[13])) by {
        lemma_read_u32_le_bytes(nonce, 0);
        lemma_mem_bytes_eq_of_outside(n0b.mem, n1b.mem, (frame + 0x260) as u64, 32, (frame + 0x240) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n1b.mem, n2b.mem, (frame + 0x280) as u64, 32, (frame + 0x240) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n2b.mem, inc.mem, (frame + 0x2e0) as u64, 32, (frame + 0x240) as u64, 32);
        assert(spec_mem_bytes(n0b.mem, (frame + 0x240) as u64, 32) =~= spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(nonce, 0))));
    };
    assert(spec_mem_bytes(sf.mem, (frame + 0x260) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[14])) by {
        lemma_read_u32_le_bytes(nonce, 4);
        lemma_mem_bytes_eq_of_outside(n1b.mem, n2b.mem, (frame + 0x280) as u64, 32, (frame + 0x260) as u64, 32);
        lemma_mem_bytes_eq_of_outside(n2b.mem, inc.mem, (frame + 0x2e0) as u64, 32, (frame + 0x260) as u64, 32);
        assert(spec_mem_bytes(n1b.mem, (frame + 0x260) as u64, 32) =~= spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(nonce, 4))));
    };
    assert(spec_mem_bytes(sf.mem, (frame + 0x280) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, start_ctr, nonce)[15])) by {
        lemma_read_u32_le_bytes(nonce, 8);
        lemma_mem_bytes_eq_of_outside(n2b.mem, inc.mem, (frame + 0x2e0) as u64, 32, (frame + 0x280) as u64, 32);
        assert(spec_mem_bytes(n2b.mem, (frame + 0x280) as u64, 32) =~= spec_words8_to_ymm(spec_u32_broadcast8(spec_read_u32_le(nonce, 8))));
    };
    sf
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d1a(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    off: int,
    wa: Seq<u32>,
    wb: Seq<u32>,
    a: u8,
    b: u8,
) -> (s1: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        a < 8u8 && b < 8u8 && a != b,
        wa.len() == 8 && wb.len() == 8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s0, a) == spec_words8_to_ymm(wa),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xfeu8 && code[off + 3] == spec_modrm_byte(3u8, a, b),
    ensures
        ({
            let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
            spec_step_bytes(code, code_base, ext, s0) == Some(s1)
                && s1.regs == s0.regs && s1.flags == s0.flags && s1.mem == s0.mem
                && s1.ymm.len() == 512 && s1.rip == code_base.wrapping_add((off + 4) as u64)
                && spec_perms_eq(s0, s1)
                && spec_ymm(s1, a) == spec_words8_to_ymm(a1)
                && (forall|r: u8| 0 <= r < 16u8 && r != a ==> spec_ymm(s1, r) == spec_ymm(s0, r))
        }),
{
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    assert((0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) == (0x81u8 | ((a ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires a < 8u8;
    lemma_decode_vex2_bin_rr(code, off, s0.rip, 0xfeu8, SimdAluOp::Vpaddd, true, a, a, b);
    let s1 = lemma_step_simd_bin_rr(code, code_base, ext, s0, 4usize, SimdAluOp::Vpaddd, true, a, a, b);
    let s1_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s0, a), spec_ymm(s0, b)), true);
    lemma_read_write_ymm_same(s0.ymm, a, s1_v);
    assert(spec_ymm(s1, a) == spec_words8_to_ymm(a1)) by {
        lemma_vpaddd_8(wa, wb);
        assert(spec_ymm(s1, a) =~= spec_words8_to_ymm(a1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != a implies spec_ymm(s1, r) == spec_ymm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, a, r, s1_v);
    };
    s1
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d1b(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    off: int,
    a1: Seq<u32>,
    wd: Seq<u32>,
    a: u8,
    d: u8,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        a < 8u8 && d < 16u8 && a != d,
        a1.len() == 8 && wd.len() == 8,
        s1.regs.len() == 128 && s1.ymm.len() == 512,
        s1.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s1, a) == spec_words8_to_ymm(a1),
        spec_ymm(s1, d) == spec_words8_to_ymm(wd),
        code[off] == 0xc5u8 && code[off + 1] == ((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, d, a),
    ensures
        ({
            let dx = Seq::new(8, |l: int| wd[l] ^ a1[l]);
            spec_step_bytes(code, code_base, ext, s1) == Some(s2)
                && s2.regs == s1.regs && s2.flags == s1.flags && s2.mem == s1.mem
                && s2.ymm.len() == 512 && s2.rip == code_base.wrapping_add((off + 4) as u64)
                && spec_perms_eq(s1, s2)
                && spec_ymm(s2, d) == spec_words8_to_ymm(dx)
                && (forall|r: u8| 0 <= r < 16u8 && r != d ==> spec_ymm(s2, r) == spec_ymm(s1, r))
        }),
{
    let dx = Seq::new(8, |l: int| wd[l] ^ a1[l]);
    assert(((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8)
        == ((if d >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires d < 16u8;
    lemma_decode_vex2_bin_rr(code, off, s1.rip, 0xefu8, SimdAluOp::Vpxor, true, d, d, a);
    let s2 = lemma_step_simd_bin_rr(code, code_base, ext, s1, 4usize, SimdAluOp::Vpxor, true, d, d, a);
    let s2_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s1, d), spec_ymm(s1, a)), true);
    lemma_read_write_ymm_same(s1.ymm, d, s2_v);
    assert(spec_ymm(s2, d) == spec_words8_to_ymm(dx)) by {
        lemma_vpxor_8(wd, a1);
        assert(spec_ymm(s2, d) =~= spec_words8_to_ymm(dx));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != d implies spec_ymm(s2, r) == spec_ymm(s1, r) by {
        lemma_read_write_ymm_diff(s1.ymm, d, r, s2_v);
    };
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    wa: Seq<u32>,
    wb: Seq<u32>,
    wd: Seq<u32>,
    a: u8,
    b: u8,
    d: u8,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 8 <= code.len(),
        a < 8u8 && b < 8u8 && d < 16u8,
        a != b && a != d && b != d,
        wa.len() == 8 && wb.len() == 8 && wd.len() == 8,
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s0, a) == spec_words8_to_ymm(wa),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, d) == spec_words8_to_ymm(wd),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xfeu8 && code[off + 3] == spec_modrm_byte(3u8, a, b),
        code[off + 4] == 0xc5u8 && code[off + 5] == ((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0xefu8 && code[off + 7] == spec_modrm_byte(3u8, d, a),
    ensures
        ({
            let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
            let dx = Seq::new(8, |l: int| wd[l] ^ a1[l]);
            spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2)
                && s2.regs == s0.regs && s2.flags == s0.flags && s2.mem == s0.mem
                && s2.ymm.len() == 512 && s2.rip == code_base.wrapping_add((off + 8) as u64)
                && spec_perms_eq(s0, s2)
                && spec_ymm(s2, a) == spec_words8_to_ymm(a1)
                && spec_ymm(s2, d) == spec_words8_to_ymm(dx)
                && (forall|r: u8| 0 <= r < 16u8 && r != a && r != d ==> spec_ymm(s2, r) == spec_ymm(s0, r))
        }),
{
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    let s1 = lemma_cc_qr8_d1a(code, code_base, exts[idx as int], s0, off, wa, wb, a, b);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let s2 = lemma_cc_qr8_d1b(code, code_base, exts[(idx + 1) as int], s1, off + 4, a1, wd, a, d);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d2a(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s2: SpecConcreteState,
    off: int,
    dx: Seq<u32>,
    d: u8,
    frame: u64,
    is_second: bool,
) -> (s3: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 10 <= code.len(),
        d < 16u8,
        dx.len() == 8,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s2, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s2, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32),
        spec_mem_bytes(s2.mem, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32)
            == (if is_second { spec_rot8_mask32() } else { spec_rot16_mask32() }),
        spec_ymm(s2, d) == spec_words8_to_ymm(dx),
        code[off] == 0xc4u8 && code[off + 1] == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }) && code[off + 2] == (((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 3] == 0x00u8 && code[off + 4] == spec_modrm_byte(2u8, d, 4u8) && code[off + 5] == 0x24u8,
        code[off + 6] == (if is_second { 0xc0u8 } else { 0xa0u8 }) && code[off + 7] == 0x02u8 && code[off + 8] == 0x00u8 && code[off + 9] == 0x00u8,
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let d1 = Seq::new(8, |l: int| spec_rotl32(dx[l], r_d));
            spec_step_bytes(code, code_base, ext, s2) == Some(s3)
                && s3.regs == s2.regs && s3.flags == s2.flags && s3.mem == s2.mem
                && s3.ymm.len() == 512 && s3.rip == code_base.wrapping_add((off + 10) as u64)
                && spec_perms_eq(s2, s3)
                && spec_ymm(s3, d) == spec_words8_to_ymm(d1)
                && (forall|r: u8| 0 <= r < 16u8 && r != d ==> spec_ymm(s3, r) == spec_ymm(s2, r))
        }),
{
    let r_d: u32 = if is_second { 8u32 } else { 16u32 };
    let disp: u32 = if is_second { 0x2c0u32 } else { 0x2a0u32 };
    let m_ea = (frame + disp as int) as u64;
    let d1 = Seq::new(8, |l: int| spec_rotl32(dx[l], r_d));
    lemma_sext_u32_small_eq(disp);
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert((disp & 0xffu32) as u8 == (if is_second { 0xc0u8 } else { 0xa0u8 })
        && ((disp >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((disp >> 16u32) & 0xffu32) as u8 == 0x00u8
        && ((disp >> 24u32) & 0xffu32) as u8 == 0x00u8
        && (b1 & 0x1fu8) == 2u8
        && (b2 & 0x03u8) == 1u8
        && ((b2 & 0x04u8) != 0u8) == true
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == d
        && ((b1 & 0x80u8) == 0u8) == (d >= 8u8)
        && (b1 & 0x40u8) != 0u8
        && (b1 & 0x20u8) != 0u8) by (bit_vector)
        requires
            d < 16u8,
            disp == (if is_second { 0x2c0u32 } else { 0x2a0u32 }),
            b1 == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }),
            b2 == (((d ^ 0x0fu8) << 3u8) | 0x05u8);
    lemma_decode_vex3_bin_rm_rsp(code, off, s2.rip, b1, b2, 0x00u8, SimdAluOp::Vpshufb, true, d, d, 2u8, disp);
    let s3 = lemma_step_simd_bin_rm(code, code_base, ext, s2, 10usize, SimdAluOp::Vpshufb, true, d, d, REG_RSP, disp as i64, m_ea);
    let mv = Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { s2.mem[(m_ea as int + i) as u64] } else { 0u8 });
    let s3_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s2, d), mv), true);
    lemma_read_write_ymm_same(s2.ymm, d, s3_v);
    assert(spec_ymm(s3, d) == spec_words8_to_ymm(d1)) by {
        lemma_vpshufb_rot_8(dx, !is_second);
        assert(mv =~= (if is_second { spec_rot8_mask32() } else { spec_rot16_mask32() }));
        assert(spec_ymm(s3, d) =~= spec_words8_to_ymm(d1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != d implies spec_ymm(s3, r) == spec_ymm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, d, r, s3_v);
    };
    s3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d2b(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s3: SpecConcreteState,
    off: int,
    wc: Seq<u32>,
    d1: Seq<u32>,
    c: u8,
    d: u8,
) -> (s4: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 5 <= code.len(),
        c >= 8u8 && c < 16u8 && d >= 8u8 && d < 16u8 && c != d,
        wc.len() == 8 && d1.len() == 8,
        s3.regs.len() == 128 && s3.ymm.len() == 512,
        s3.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s3, c) == spec_words8_to_ymm(wc),
        spec_ymm(s3, d) == spec_words8_to_ymm(d1),
        code[off] == 0xc4u8 && code[off + 1] == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }) && code[off + 2] == (((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 3] == 0xfeu8 && code[off + 4] == spec_modrm_byte(3u8, c, d),
    ensures
        ({
            let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
            spec_step_bytes(code, code_base, ext, s3) == Some(s4)
                && s4.regs == s3.regs && s4.flags == s3.flags && s4.mem == s3.mem
                && s4.ymm.len() == 512 && s4.rip == code_base.wrapping_add((off + 5) as u64)
                && spec_perms_eq(s3, s4)
                && spec_ymm(s4, c) == spec_words8_to_ymm(c1)
                && (forall|r: u8| 0 <= r < 16u8 && r != c ==> spec_ymm(s4, r) == spec_ymm(s3, r))
        }),
{
    let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    assert((b1 & 0x1fu8) == 1u8
        && (b2 & 0x03u8) == 1u8
        && ((b2 & 0x04u8) != 0u8) == true
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == c
        && ((b1 & 0x80u8) == 0u8) == (c >= 8u8)
        && ((b1 & 0x20u8) == 0u8) == (d >= 8u8)) by (bit_vector)
        requires
            c >= 8u8,
            c < 16u8,
            d >= 8u8,
            d < 16u8,
            c != d,
            b1 == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }),
            b2 == (((c ^ 0x0fu8) << 3u8) | 0x05u8);
    lemma_decode_vex3_bin_rr(code, off, s3.rip, b1, b2, 0xfeu8, SimdAluOp::Vpaddd, true, c, c, d);
    let s4 = lemma_step_simd_bin_rr(code, code_base, ext, s3, 5usize, SimdAluOp::Vpaddd, true, c, c, d);
    let s4_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s3, c), spec_ymm(s3, d)), true);
    lemma_read_write_ymm_same(s3.ymm, c, s4_v);
    assert(spec_ymm(s4, c) == spec_words8_to_ymm(c1)) by {
        lemma_vpaddd_8(wc, d1);
        assert(spec_ymm(s4, c) =~= spec_words8_to_ymm(c1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != c implies spec_ymm(s4, r) == spec_ymm(s3, r) by {
        lemma_read_write_ymm_diff(s3.ymm, c, r, s4_v);
    };
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s2: SpecConcreteState,
    off: int,
    wc: Seq<u32>,
    dx: Seq<u32>,
    c: u8,
    d: u8,
    frame: u64,
    is_second: bool,
) -> (s4: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 15 <= code.len(),
        c >= 8u8 && c < 16u8 && d >= 8u8 && d < 16u8 && c != d,
        wc.len() == 8 && dx.len() == 8,
        exts.len() >= idx + 2,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s2, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s2, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32),
        spec_mem_bytes(s2.mem, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32)
            == (if is_second { spec_rot8_mask32() } else { spec_rot16_mask32() }),
        spec_ymm(s2, c) == spec_words8_to_ymm(wc),
        spec_ymm(s2, d) == spec_words8_to_ymm(dx),
        code[off] == 0xc4u8 && code[off + 1] == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }) && code[off + 2] == (((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 3] == 0x00u8 && code[off + 4] == spec_modrm_byte(2u8, d, 4u8) && code[off + 5] == 0x24u8,
        code[off + 6] == (if is_second { 0xc0u8 } else { 0xa0u8 }) && code[off + 7] == 0x02u8 && code[off + 8] == 0x00u8 && code[off + 9] == 0x00u8,
        code[off + 10] == 0xc4u8 && code[off + 11] == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }) && code[off + 12] == (((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 13] == 0xfeu8 && code[off + 14] == spec_modrm_byte(3u8, c, d),
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let d1 = Seq::new(8, |l: int| spec_rotl32(dx[l], r_d));
            let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
            spec_exec_n_from(code, code_base, exts, idx, s2, 2) == Some(s4)
                && s4.regs == s2.regs && s4.flags == s2.flags && s4.mem == s2.mem
                && s4.ymm.len() == 512 && s4.rip == code_base.wrapping_add((off + 15) as u64)
                && spec_perms_eq(s2, s4)
                && spec_ymm(s4, c) == spec_words8_to_ymm(c1)
                && spec_ymm(s4, d) == spec_words8_to_ymm(d1)
                && (forall|r: u8| 0 <= r < 16u8 && r != c && r != d ==> spec_ymm(s4, r) == spec_ymm(s2, r))
        }),
{
    let r_d: u32 = if is_second { 8u32 } else { 16u32 };
    let d1 = Seq::new(8, |l: int| spec_rotl32(dx[l], r_d));
    let s3 = lemma_cc_qr8_d2a(code, code_base, exts[idx as int], s2, off, dx, d, frame, is_second);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s2, s3, 0);
    let s4 = lemma_cc_qr8_d2b(code, code_base, exts[(idx + 1) as int], s3, off + 10, wc, d1, c, d);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s3, s4, 1);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_d_step(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    wa: Seq<u32>,
    wb: Seq<u32>,
    wc: Seq<u32>,
    wd: Seq<u32>,
    a: u8,
    b: u8,
    c: u8,
    d: u8,
    frame: u64,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 23 <= code.len(),
        a < 8u8 && b < 8u8 && c >= 8u8 && c < 16u8 && d >= 8u8 && d < 16u8,
        a != b && a != c && a != d && b != c && b != d && c != d,
        wa.len() == 8 && wb.len() == 8 && wc.len() == 8 && wd.len() == 8,
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32),
        spec_mem_bytes(s0.mem, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32)
            == (if is_second { spec_rot8_mask32() } else { spec_rot16_mask32() }),
        spec_ymm(s0, a) == spec_words8_to_ymm(wa),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, c) == spec_words8_to_ymm(wc),
        spec_ymm(s0, d) == spec_words8_to_ymm(wd),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xfeu8 && code[off + 3] == spec_modrm_byte(3u8, a, b),
        code[off + 4] == 0xc5u8 && code[off + 5] == ((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0xefu8 && code[off + 7] == spec_modrm_byte(3u8, d, a),
        code[off + 8] == 0xc4u8 && code[off + 9] == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }) && code[off + 10] == (((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 11] == 0x00u8 && code[off + 12] == spec_modrm_byte(2u8, d, 4u8) && code[off + 13] == 0x24u8,
        code[off + 14] == (if is_second { 0xc0u8 } else { 0xa0u8 }) && code[off + 15] == 0x02u8 && code[off + 16] == 0x00u8 && code[off + 17] == 0x00u8,
        code[off + 18] == 0xc4u8 && code[off + 19] == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }) && code[off + 20] == (((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 21] == 0xfeu8 && code[off + 22] == spec_modrm_byte(3u8, c, d),
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
            let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], r_d));
            let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
            spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 23) as u64)
                && spec_perms_eq(s0, s)
                && spec_ymm(s, a) == spec_words8_to_ymm(a1)
                && spec_ymm(s, b) == spec_words8_to_ymm(wb)
                && spec_ymm(s, c) == spec_words8_to_ymm(c1)
                && spec_ymm(s, d) == spec_words8_to_ymm(d1)
                && (forall|r: u8| 0 <= r < 16u8 && r != a && r != c && r != d ==> spec_ymm(s, r) == spec_ymm(s0, r))
        }),
{
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    let dx = Seq::new(8, |l: int| wd[l] ^ a1[l]);
    let s2 = lemma_cc_qr8_d1(code, code_base, exts, idx, s0, off, wa, wb, wd, a, b, d);
    let s4 = lemma_cc_qr8_d2(code, code_base, exts, idx + 2, s2, off + 8, wc, dx, c, d, frame, is_second);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b1a(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s0: SpecConcreteState,
    off: int,
    wb: Seq<u32>,
    c1: Seq<u32>,
    b: u8,
    c: u8,
) -> (s1: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        b < 8u8 && c < 16u8 && b != c,
        wb.len() == 8 && c1.len() == 8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, c) == spec_words8_to_ymm(c1),
        code[off] == 0xc5u8 && code[off + 1] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, b, b),
    ensures
        ({
            let bx1 = Seq::new(8, |l: int| c1[l] ^ wb[l]);
            spec_step_bytes(code, code_base, ext, s0) == Some(s1)
                && s1.regs == s0.regs && s1.flags == s0.flags && s1.mem == s0.mem
                && s1.ymm.len() == 512 && s1.rip == code_base.wrapping_add((off + 4) as u64)
                && spec_perms_eq(s0, s1)
                && spec_ymm(s1, b) == spec_words8_to_ymm(bx1)
                && (forall|r: u8| 0 <= r < 16u8 && r != b ==> spec_ymm(s1, r) == spec_ymm(s0, r))
        }),
{
    let bx1 = Seq::new(8, |l: int| c1[l] ^ wb[l]);
    assert(((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8)
        == ((if b >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires b < 8u8, c < 16u8;
    lemma_decode_vex2_bin_rr(code, off, s0.rip, 0xefu8, SimdAluOp::Vpxor, true, b, c, b);
    let s1 = lemma_step_simd_bin_rr(code, code_base, ext, s0, 4usize, SimdAluOp::Vpxor, true, b, c, b);
    let s1_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s0, c), spec_ymm(s0, b)), true);
    lemma_read_write_ymm_same(s0.ymm, b, s1_v);
    assert(spec_ymm(s1, b) == spec_words8_to_ymm(bx1)) by {
        lemma_vpxor_8(c1, wb);
        assert(spec_ymm(s1, b) =~= spec_words8_to_ymm(bx1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != b implies spec_ymm(s1, r) == spec_ymm(s0, r) by {
        lemma_read_write_ymm_diff(s0.ymm, b, r, s1_v);
    };
    s1
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b1b(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    off: int,
    bx1: Seq<u32>,
    b: u8,
    tmp: u8,
    is_second: bool,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 5 <= code.len(),
        b < 8u8 && tmp < 16u8 && tmp != b,
        bx1.len() == 8,
        s1.regs.len() == 128 && s1.ymm.len() == 512,
        s1.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s1, b) == spec_words8_to_ymm(bx1),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0x72u8 && code[off + 3] == spec_modrm_byte(3u8, 6u8, b) && code[off + 4] == (if is_second { 0x07u8 } else { 0x0cu8 }),
    ensures
        ({
            let sh_l: u8 = if is_second { 7u8 } else { 12u8 };
            spec_step_bytes(code, code_base, ext, s1) == Some(s2)
                && s2.regs == s1.regs && s2.flags == s1.flags && s2.mem == s1.mem
                && s2.ymm.len() == 512 && s2.rip == code_base.wrapping_add((off + 5) as u64)
                && spec_perms_eq(s1, s2)
                && spec_ymm(s2, tmp) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(bx1), sh_l), true)
                && (forall|r: u8| 0 <= r < 16u8 && r != tmp ==> spec_ymm(s2, r) == spec_ymm(s1, r))
        }),
{
    let sh_l: u8 = if is_second { 7u8 } else { 12u8 };
    assert((0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) == (0x81u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires tmp < 16u8;
    lemma_decode_vex2_shift_imm(code, off, s1.rip, 0x72u8, 6u8, SimdShiftImmOp::Vpslld, true, tmp, b, sh_l);
    let s2 = lemma_step_simd_shift_imm(code, code_base, ext, s1, 5usize, SimdShiftImmOp::Vpslld, true, tmp, b, sh_l);
    let s2_v = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_ymm(s1, b), sh_l), true);
    lemma_read_write_ymm_same(s1.ymm, tmp, s2_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != tmp implies spec_ymm(s2, r) == spec_ymm(s1, r) by {
        lemma_read_write_ymm_diff(s1.ymm, tmp, r, s2_v);
    };
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    wb: Seq<u32>,
    c1: Seq<u32>,
    b: u8,
    c: u8,
    tmp: u8,
    is_second: bool,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 9 <= code.len(),
        b < 8u8 && c < 16u8 && tmp < 16u8,
        b != c && tmp != b && tmp != c,
        wb.len() == 8 && c1.len() == 8,
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, c) == spec_words8_to_ymm(c1),
        code[off] == 0xc5u8 && code[off + 1] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, b, b),
        code[off + 4] == 0xc5u8 && code[off + 5] == (0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0x72u8 && code[off + 7] == spec_modrm_byte(3u8, 6u8, b) && code[off + 8] == (if is_second { 0x07u8 } else { 0x0cu8 }),
    ensures
        ({
            let sh_l: u8 = if is_second { 7u8 } else { 12u8 };
            let bx1 = Seq::new(8, |l: int| c1[l] ^ wb[l]);
            spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2)
                && s2.regs == s0.regs && s2.flags == s0.flags && s2.mem == s0.mem
                && s2.ymm.len() == 512 && s2.rip == code_base.wrapping_add((off + 9) as u64)
                && spec_perms_eq(s0, s2)
                && spec_ymm(s2, b) == spec_words8_to_ymm(bx1)
                && spec_ymm(s2, tmp) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(bx1), sh_l), true)
                && (forall|r: u8| 0 <= r < 16u8 && r != b && r != tmp ==> spec_ymm(s2, r) == spec_ymm(s0, r))
        }),
{
    let bx1 = Seq::new(8, |l: int| c1[l] ^ wb[l]);
    let s1 = lemma_cc_qr8_b1a(code, code_base, exts[idx as int], s0, off, wb, c1, b, c);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let s2 = lemma_cc_qr8_b1b(code, code_base, exts[(idx + 1) as int], s1, off + 4, bx1, b, tmp, is_second);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b2a(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s2: SpecConcreteState,
    off: int,
    bx1: Seq<u32>,
    b: u8,
    is_second: bool,
) -> (s3: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 5 <= code.len(),
        b < 8u8,
        bx1.len() == 8,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s2, b) == spec_words8_to_ymm(bx1),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0x72u8 && code[off + 3] == spec_modrm_byte(3u8, 2u8, b) && code[off + 4] == (if is_second { 0x19u8 } else { 0x14u8 }),
    ensures
        ({
            let sh_r: u8 = if is_second { 25u8 } else { 20u8 };
            spec_step_bytes(code, code_base, ext, s2) == Some(s3)
                && s3.regs == s2.regs && s3.flags == s2.flags && s3.mem == s2.mem
                && s3.ymm.len() == 512 && s3.rip == code_base.wrapping_add((off + 5) as u64)
                && spec_perms_eq(s2, s3)
                && spec_ymm(s3, b) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, spec_words8_to_ymm(bx1), sh_r), true)
                && (forall|r: u8| 0 <= r < 16u8 && r != b ==> spec_ymm(s3, r) == spec_ymm(s2, r))
        }),
{
    let sh_r: u8 = if is_second { 25u8 } else { 20u8 };
    assert((0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) == (0x81u8 | ((b ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires b < 8u8;
    lemma_decode_vex2_shift_imm(code, off, s2.rip, 0x72u8, 2u8, SimdShiftImmOp::Vpsrld, true, b, b, sh_r);
    let s3 = lemma_step_simd_shift_imm(code, code_base, ext, s2, 5usize, SimdShiftImmOp::Vpsrld, true, b, b, sh_r);
    let s3_v = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, spec_ymm(s2, b), sh_r), true);
    lemma_read_write_ymm_same(s2.ymm, b, s3_v);
    assert forall|r: u8| 0 <= r < 16u8 && r != b implies spec_ymm(s3, r) == spec_ymm(s2, r) by {
        lemma_read_write_ymm_diff(s2.ymm, b, r, s3_v);
    };
    s3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b2b(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s3: SpecConcreteState,
    off: int,
    bx1: Seq<u32>,
    b: u8,
    tmp: u8,
    por_swap: bool,
    is_second: bool,
) -> (s4: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 4 <= code.len(),
        b < 8u8 && tmp < 16u8 && tmp != b,
        por_swap || tmp < 8u8,
        bx1.len() == 8,
        s3.regs.len() == 128 && s3.ymm.len() == 512,
        s3.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s3, b) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, spec_words8_to_ymm(bx1), if is_second { 25u8 } else { 20u8 }), true),
        spec_ymm(s3, tmp) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(bx1), if is_second { 7u8 } else { 12u8 }), true),
        code[off] == 0xc5u8 && code[off + 1] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | (((if por_swap { tmp } else { b }) ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xebu8 && code[off + 3] == spec_modrm_byte(3u8, b, if por_swap { b } else { tmp }),
    ensures
        ({
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let b1 = Seq::new(8, |l: int| spec_rotl32(bx1[l], r_b));
            spec_step_bytes(code, code_base, ext, s3) == Some(s4)
                && s4.regs == s3.regs && s4.flags == s3.flags && s4.mem == s3.mem
                && s4.ymm.len() == 512 && s4.rip == code_base.wrapping_add((off + 4) as u64)
                && spec_perms_eq(s3, s4)
                && spec_ymm(s4, b) == spec_words8_to_ymm(b1)
                && (forall|r: u8| 0 <= r < 16u8 && r != b ==> spec_ymm(s4, r) == spec_ymm(s3, r))
        }),
{
    let sh_l: u8 = if is_second { 7u8 } else { 12u8 };
    let sh_r: u8 = if is_second { 25u8 } else { 20u8 };
    let b1 = Seq::new(8, |l: int| spec_rotl32(bx1[l], sh_l as u32));
    let (ps1, ps2) = if por_swap { (tmp, b) } else { (b, tmp) };
    assert(((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((ps1 ^ 0x0fu8) << 3u8) | 0x05u8)
        == ((if b >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((ps1 ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
        requires b < 8u8, ps1 < 16u8;
    lemma_decode_vex2_bin_rr(code, off, s3.rip, 0xebu8, SimdAluOp::Vpor, true, b, ps1, ps2);
    let s4 = lemma_step_simd_bin_rr(code, code_base, ext, s3, 4usize, SimdAluOp::Vpor, true, b, ps1, ps2);
    let s4_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpor, spec_ymm(s3, ps1), spec_ymm(s3, ps2)), true);
    lemma_read_write_ymm_same(s3.ymm, b, s4_v);
    assert(spec_ymm(s4, b) == spec_words8_to_ymm(b1)) by {
        lemma_rotl_seq_8(bx1, sh_l, sh_r);
        assert(spec_ymm(s4, b) =~= spec_words8_to_ymm(b1));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != b implies spec_ymm(s4, r) == spec_ymm(s3, r) by {
        lemma_read_write_ymm_diff(s3.ymm, b, r, s4_v);
    };
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s2: SpecConcreteState,
    off: int,
    bx1: Seq<u32>,
    b: u8,
    tmp: u8,
    por_swap: bool,
    is_second: bool,
) -> (s4: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 9 <= code.len(),
        b < 8u8 && tmp < 16u8 && tmp != b,
        por_swap || tmp < 8u8,
        bx1.len() == 8,
        exts.len() >= idx + 2,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s2, b) == spec_words8_to_ymm(bx1),
        spec_ymm(s2, tmp) == spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, spec_words8_to_ymm(bx1), if is_second { 7u8 } else { 12u8 }), true),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0x72u8 && code[off + 3] == spec_modrm_byte(3u8, 2u8, b) && code[off + 4] == (if is_second { 0x19u8 } else { 0x14u8 }),
        code[off + 5] == 0xc5u8 && code[off + 6] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | (((if por_swap { tmp } else { b }) ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 7] == 0xebu8 && code[off + 8] == spec_modrm_byte(3u8, b, if por_swap { b } else { tmp }),
    ensures
        ({
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let b1 = Seq::new(8, |l: int| spec_rotl32(bx1[l], r_b));
            spec_exec_n_from(code, code_base, exts, idx, s2, 2) == Some(s4)
                && s4.regs == s2.regs && s4.flags == s2.flags && s4.mem == s2.mem
                && s4.ymm.len() == 512 && s4.rip == code_base.wrapping_add((off + 9) as u64)
                && spec_perms_eq(s2, s4)
                && spec_ymm(s4, b) == spec_words8_to_ymm(b1)
                && (forall|r: u8| 0 <= r < 16u8 && r != b ==> spec_ymm(s4, r) == spec_ymm(s2, r))
        }),
{
    let s3 = lemma_cc_qr8_b2a(code, code_base, exts[idx as int], s2, off, bx1, b, is_second);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s2, s3, 0);
    let s4 = lemma_cc_qr8_b2b(code, code_base, exts[(idx + 1) as int], s3, off + 5, bx1, b, tmp, por_swap, is_second);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s3, s4, 1);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_b_step(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    wb: Seq<u32>,
    c1: Seq<u32>,
    b: u8,
    c: u8,
    tmp: u8,
    por_swap: bool,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 18 <= code.len(),
        b < 8u8 && c < 16u8 && tmp < 16u8,
        b != c && tmp != b && tmp != c,
        por_swap || tmp < 8u8,
        wb.len() == 8 && c1.len() == 8,
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, c) == spec_words8_to_ymm(c1),
        code[off] == 0xc5u8 && code[off + 1] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, b, b),
        code[off + 4] == 0xc5u8 && code[off + 5] == (0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0x72u8 && code[off + 7] == spec_modrm_byte(3u8, 6u8, b) && code[off + 8] == (if is_second { 0x07u8 } else { 0x0cu8 }),
        code[off + 9] == 0xc5u8 && code[off + 10] == (0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 11] == 0x72u8 && code[off + 12] == spec_modrm_byte(3u8, 2u8, b) && code[off + 13] == (if is_second { 0x19u8 } else { 0x14u8 }),
        code[off + 14] == 0xc5u8 && code[off + 15] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | (((if por_swap { tmp } else { b }) ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 16] == 0xebu8 && code[off + 17] == spec_modrm_byte(3u8, b, if por_swap { b } else { tmp }),
    ensures
        ({
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let b1 = Seq::new(8, |l: int| spec_rotl32(c1[l] ^ wb[l], r_b));
            spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 18) as u64)
                && spec_perms_eq(s0, s)
                && spec_ymm(s, b) == spec_words8_to_ymm(b1)
                && (forall|r: u8| 0 <= r < 16u8 && r != b && r != tmp ==> spec_ymm(s, r) == spec_ymm(s0, r))
        }),
{
    let bx1 = Seq::new(8, |l: int| c1[l] ^ wb[l]);
    let s2 = lemma_cc_qr8_b1(code, code_base, exts, idx, s0, off, wb, c1, b, c, tmp, is_second);
    let s4 = lemma_cc_qr8_b2(code, code_base, exts, idx + 2, s2, off + 9, bx1, b, tmp, por_swap, is_second);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    s4
}

/// Half of an 8-lane AVX2 quarter-round (`8` instructions, `41` bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_half(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    wa: Seq<u32>,
    wb: Seq<u32>,
    wc: Seq<u32>,
    wd: Seq<u32>,
    a: u8,
    b: u8,
    c: u8,
    d: u8,
    tmp: u8,
    por_swap: bool,
    frame: u64,
    is_second: bool,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 41 <= code.len(),
        a < 8u8 && b < 8u8 && c >= 8u8 && c < 16u8 && d >= 8u8 && d < 16u8 && tmp < 16u8,
        a != b && a != c && a != d && b != c && b != d && c != d,
        tmp != a && tmp != b && tmp != c && tmp != d,
        por_swap || tmp < 8u8,
        wa.len() == 8 && wb.len() == 8 && wc.len() == 8 && wd.len() == 8,
        exts.len() >= idx + 8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32),
        spec_mem_bytes(s0.mem, (frame + (if is_second { 0x2c0int } else { 0x2a0int })) as u64, 32)
            == (if is_second { spec_rot8_mask32() } else { spec_rot16_mask32() }),
        spec_ymm(s0, a) == spec_words8_to_ymm(wa),
        spec_ymm(s0, b) == spec_words8_to_ymm(wb),
        spec_ymm(s0, c) == spec_words8_to_ymm(wc),
        spec_ymm(s0, d) == spec_words8_to_ymm(wd),
        code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xfeu8 && code[off + 3] == spec_modrm_byte(3u8, a, b),
        code[off + 4] == 0xc5u8 && code[off + 5] == ((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0xefu8 && code[off + 7] == spec_modrm_byte(3u8, d, a),
        code[off + 8] == 0xc4u8 && code[off + 9] == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }) && code[off + 10] == (((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 11] == 0x00u8 && code[off + 12] == spec_modrm_byte(2u8, d, 4u8) && code[off + 13] == 0x24u8,
        code[off + 14] == (if is_second { 0xc0u8 } else { 0xa0u8 }) && code[off + 15] == 0x02u8 && code[off + 16] == 0x00u8 && code[off + 17] == 0x00u8,
        code[off + 18] == 0xc4u8 && code[off + 19] == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }) && code[off + 20] == (((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 21] == 0xfeu8 && code[off + 22] == spec_modrm_byte(3u8, c, d),
        code[off + 23] == 0xc5u8 && code[off + 24] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 25] == 0xefu8 && code[off + 26] == spec_modrm_byte(3u8, b, b),
        code[off + 27] == 0xc5u8 && code[off + 28] == (0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 29] == 0x72u8 && code[off + 30] == spec_modrm_byte(3u8, 6u8, b) && code[off + 31] == (if is_second { 0x07u8 } else { 0x0cu8 }),
        code[off + 32] == 0xc5u8 && code[off + 33] == (0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 34] == 0x72u8 && code[off + 35] == spec_modrm_byte(3u8, 2u8, b) && code[off + 36] == (if is_second { 0x19u8 } else { 0x14u8 }),
        code[off + 37] == 0xc5u8 && code[off + 38] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | (((if por_swap { tmp } else { b }) ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 39] == 0xebu8 && code[off + 40] == spec_modrm_byte(3u8, b, if por_swap { b } else { tmp }),
    ensures
        ({
            let r_d: u32 = if is_second { 8u32 } else { 16u32 };
            let r_b: u32 = if is_second { 7u32 } else { 12u32 };
            let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
            let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], r_d));
            let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
            let b1 = Seq::new(8, |l: int| spec_rotl32(c1[l] ^ wb[l], r_b));
            spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s)
                && s.regs == s0.regs && s.flags == s0.flags && s.mem == s0.mem
                && s.ymm.len() == 512 && s.rip == code_base.wrapping_add((off + 41) as u64)
                && spec_perms_eq(s0, s)
                && spec_ymm(s, a) == spec_words8_to_ymm(a1)
                && spec_ymm(s, b) == spec_words8_to_ymm(b1)
                && spec_ymm(s, c) == spec_words8_to_ymm(c1)
                && spec_ymm(s, d) == spec_words8_to_ymm(d1)
                && (forall|r: u8| 0 <= r < 16u8 && r != a && r != b && r != c && r != d && r != tmp ==> spec_ymm(s, r) == spec_ymm(s0, r))
        }),
{
    let r_d: u32 = if is_second { 8u32 } else { 16u32 };
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], r_d));
    let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
    let s4 = lemma_cc_qr8_d_step(code, code_base, exts, idx, s0, off, wa, wb, wc, wd, a, b, c, d, frame, is_second);
    let s8 = lemma_cc_qr8_b_step(code, code_base, exts, idx + 4, s4, off + 23, wb, c1, b, c, tmp, por_swap, is_second);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s8, 4, 4);
    s8
}

proof fn lemma_qr8_step_eq(st: Seq<Seq<u32>>, a: int, b: int, c: int, d: int)
    requires
        st.len() == 16,
        0 <= a < 16 && 0 <= b < 16 && 0 <= c < 16 && 0 <= d < 16,
        a != b && a != c && a != d && b != c && b != d && c != d,
        st[a].len() == 8 && st[b].len() == 8 && st[c].len() == 8 && st[d].len() == 8,
    ensures
        ({
            let wa = st[a]; let wb = st[b]; let wc = st[c]; let wd = st[d];
            let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
            let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], 16u32));
            let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
            let b1 = Seq::new(8, |l: int| spec_rotl32(c1[l] ^ wb[l], 12u32));
            let a2 = Seq::new(8, |l: int| spec_u32_add(a1[l], b1[l]));
            let d2 = Seq::new(8, |l: int| spec_rotl32(d1[l] ^ a2[l], 8u32));
            let c2 = Seq::new(8, |l: int| spec_u32_add(c1[l], d2[l]));
            let b2 = Seq::new(8, |l: int| spec_rotl32(c2[l] ^ b1[l], 7u32));
            let st_n = spec_qr8_step(st, a, b, c, d);
            st_n[a] == a2 && st_n[b] == b2 && st_n[c] == c2 && st_n[d] == d2
                && (forall|r: int| 0 <= r < 16 && r != a && r != b && r != c && r != d ==> st_n[r] == st[r])
        }),
{
    let wa = st[a]; let wb = st[b]; let wc = st[c]; let wd = st[d];
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], 16u32));
    let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
    let b1 = Seq::new(8, |l: int| spec_rotl32(c1[l] ^ wb[l], 12u32));
    let a2 = Seq::new(8, |l: int| spec_u32_add(a1[l], b1[l]));
    let d2 = Seq::new(8, |l: int| spec_rotl32(d1[l] ^ a2[l], 8u32));
    let c2 = Seq::new(8, |l: int| spec_u32_add(c1[l], d2[l]));
    let b2 = Seq::new(8, |l: int| spec_rotl32(c2[l] ^ b1[l], 7u32));
    assert forall|l: int| 0 <= l < 8 implies (wb[l] ^ c1[l]) == (c1[l] ^ wb[l]) by {
        let x = wb[l]; let y = c1[l];
        assert((x ^ y) == (y ^ x)) by (bit_vector);
    };
    assert(Seq::new(8, |l: int| spec_rotl32(wb[l] ^ c1[l], 12u32)) =~= b1);
    assert forall|l: int| 0 <= l < 8 implies (b1[l] ^ c2[l]) == (c2[l] ^ b1[l]) by {
        let x = b1[l]; let y = c2[l];
        assert((x ^ y) == (y ^ x)) by (bit_vector);
    };
    assert(Seq::new(8, |l: int| spec_rotl32(b1[l] ^ c2[l], 7u32)) =~= b2);
}

/// One 8-lane AVX2 quarter-round (`16` instructions, `82` bytes).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_qr8_seq(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    st: Seq<Seq<u32>>,
    a: u8,
    b: u8,
    c: u8,
    d: u8,
    tmp: u8,
    por_swap: bool,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 82 <= code.len(),
        a < 16u8 && b < 16u8 && c >= 8u8 && c < 16u8 && d >= 8u8 && d < 16u8 && tmp < 16u8,
        a != b && a != c && a != d && b != c && b != d && c != d,
        tmp != a && tmp != b && tmp != c && tmp != d,
        por_swap || tmp < 8u8,
        st.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st[r]).len() == 8,
        exts.len() >= idx + 16,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (frame + 0x2a0) as u64, 32),
        spec_mem_range_readable(s0, (frame + 0x2c0) as u64, 32),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        forall|r: u8| 0 <= r < 16u8 && r != tmp ==> spec_ymm(s0, r) == spec_words8_to_ymm(st[r as int]),
        // Exact 82-byte encoding contract for this QR instance
        code[off] == 0xc5u8 || code[off] == 0xc4u8,
        ({
            let a0 = spec_words8_to_ymm(st[a as int]);
            true
        }),
        // Verify decoding of all 16 instructions via exact bytes
        (if a < 8u8 && b < 8u8 {
            code[off] == 0xc5u8 && code[off + 1] == (0x80u8 | ((a ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 2] == 0xfeu8 && code[off + 3] == spec_modrm_byte(3u8, a, b)
        } else { false }),
        code[off + 4] == 0xc5u8 && code[off + 5] == ((if d >= 8u8 { 0u8 } else { 0x80u8 }) | ((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 6] == 0xefu8 && code[off + 7] == spec_modrm_byte(3u8, d, a),
        code[off + 8] == 0xc4u8 && code[off + 9] == (if d >= 8u8 { 0x62u8 } else { 0xe2u8 }) && code[off + 10] == (((d ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 11] == 0x00u8 && code[off + 12] == spec_modrm_byte(2u8, d, 4u8) && code[off + 13] == 0x24u8,
        code[off + 14] == 0xa0u8 && code[off + 15] == 0x02u8 && code[off + 16] == 0x00u8 && code[off + 17] == 0x00u8,
        code[off + 18] == 0xc4u8 && code[off + 19] == (if c >= 8u8 && d >= 8u8 { 0x41u8 } else if c >= 8u8 { 0x61u8 } else { 0xc1u8 }) && code[off + 20] == (((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 21] == 0xfeu8 && code[off + 22] == spec_modrm_byte(3u8, c, d),
        code[off + 23] == 0xc5u8 && code[off + 24] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | ((c ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 25] == 0xefu8 && code[off + 26] == spec_modrm_byte(3u8, b, b),
        code[off + 27] == 0xc5u8 && code[off + 28] == (0x80u8 | ((tmp ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 29] == 0x72u8 && code[off + 30] == spec_modrm_byte(3u8, 6u8, b) && code[off + 31] == 0x0cu8,
        code[off + 32] == 0xc5u8 && code[off + 33] == (0x80u8 | ((b ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 34] == 0x72u8 && code[off + 35] == spec_modrm_byte(3u8, 2u8, b) && code[off + 36] == 0x14u8,
        code[off + 37] == 0xc5u8 && code[off + 38] == ((if b >= 8u8 { 0u8 } else { 0x80u8 }) | (((if por_swap { tmp } else { b }) ^ 0x0fu8) << 3u8) | 0x05u8) && code[off + 39] == 0xebu8 && code[off + 40] == spec_modrm_byte(3u8, b, if por_swap { b } else { tmp }),
        code[off + 41] == code[off] && code[off + 42] == code[off + 1] && code[off + 43] == code[off + 2] && code[off + 44] == code[off + 3],
        code[off + 45] == code[off + 4] && code[off + 46] == code[off + 5] && code[off + 47] == code[off + 6] && code[off + 48] == code[off + 7],
        code[off + 49] == code[off + 8] && code[off + 50] == code[off + 9] && code[off + 51] == code[off + 10] && code[off + 52] == code[off + 11] && code[off + 53] == code[off + 12] && code[off + 54] == code[off + 13],
        code[off + 55] == 0xc0u8 && code[off + 56] == 0x02u8 && code[off + 57] == 0x00u8 && code[off + 58] == 0x00u8,
        code[off + 59] == code[off + 18] && code[off + 60] == code[off + 19] && code[off + 61] == code[off + 20] && code[off + 62] == code[off + 21] && code[off + 63] == code[off + 22],
        code[off + 64] == code[off + 23] && code[off + 65] == code[off + 24] && code[off + 66] == code[off + 25] && code[off + 67] == code[off + 26],
        code[off + 68] == code[off + 27] && code[off + 69] == code[off + 28] && code[off + 70] == code[off + 29] && code[off + 71] == code[off + 30] && code[off + 72] == 0x07u8,
        code[off + 73] == code[off + 32] && code[off + 74] == code[off + 33] && code[off + 75] == code[off + 34] && code[off + 76] == code[off + 35] && code[off + 77] == 0x19u8,
        code[off + 78] == code[off + 37] && code[off + 79] == code[off + 38] && code[off + 80] == code[off + 39] && code[off + 81] == code[off + 40],
    ensures
        ({
            let st_n = spec_qr8_step(st, a as int, b as int, c as int, d as int);
            spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(s)
                && s.regs == s0.regs
                && s.flags == s0.flags
                && s.mem == s0.mem
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add((off + 82) as u64)
                && spec_perms_eq(s0, s)
                && (forall|r: u8| 0 <= r < 16u8 && r != tmp ==> spec_ymm(s, r) == spec_words8_to_ymm(st_n[r as int]))
        }),
{
    let wa = st[a as int]; let wb = st[b as int]; let wc = st[c as int]; let wd = st[d as int];
    let a1 = Seq::new(8, |l: int| spec_u32_add(wa[l], wb[l]));
    let d1 = Seq::new(8, |l: int| spec_rotl32(wd[l] ^ a1[l], 16));
    let c1 = Seq::new(8, |l: int| spec_u32_add(wc[l], d1[l]));
    let b1 = Seq::new(8, |l: int| spec_rotl32(c1[l] ^ wb[l], 12));
    let a2 = Seq::new(8, |l: int| spec_u32_add(a1[l], b1[l]));
    let d2 = Seq::new(8, |l: int| spec_rotl32(d1[l] ^ a2[l], 8));
    let c2 = Seq::new(8, |l: int| spec_u32_add(c1[l], d2[l]));
    let b2 = Seq::new(8, |l: int| spec_rotl32(c2[l] ^ b1[l], 7));
    let s8 = lemma_cc_qr8_half(code, code_base, exts, idx, s0, off, wa, wb, wc, wd, a, b, c, d, tmp, por_swap, frame, false);
    let s16 = lemma_cc_qr8_half(code, code_base, exts, idx + 8, s8, off + 41, a1, b1, c1, d1, a, b, c, d, tmp, por_swap, frame, true);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s16, 8, 8);
    lemma_qr8_step_eq(st, a as int, b as int, c as int, d as int);
    s16
}

/// Complete AVX2 double round (`0x2d7..0x5b7`, `138` instructions).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr8_q0_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x2e0] == 0xc5u8 && code[0x2e1] == 0xfdu8 && code[0x2e2] == 0xfeu8 && code[0x2e3] == 0xc4u8 && code[0x2e4] == 0xc5u8 && code[0x2e5] == 0x1du8 && code[0x2e6] == 0xefu8 && code[0x2e7] == 0xe0u8 && code[0x2e8] == 0xc4u8 && code[0x2e9] == 0x62u8 && code[0x2ea] == 0x1du8 && code[0x2eb] == 0x00u8
        && code[0x2ec] == 0xa4u8 && code[0x2ed] == 0x24u8 && code[0x2ee] == 0xa0u8 && code[0x2ef] == 0x02u8 && code[0x2f0] == 0x00u8 && code[0x2f1] == 0x00u8 && code[0x2f2] == 0xc4u8 && code[0x2f3] == 0x41u8 && code[0x2f4] == 0x3du8 && code[0x2f5] == 0xfeu8 && code[0x2f6] == 0xc4u8 && code[0x2f7] == 0xc5u8
        && code[0x2f8] == 0xbdu8 && code[0x2f9] == 0xefu8 && code[0x2fa] == 0xe4u8 && code[0x2fb] == 0xc5u8 && code[0x2fc] == 0x85u8 && code[0x2fd] == 0x72u8 && code[0x2fe] == 0xf4u8 && code[0x2ff] == 0x0cu8 && code[0x300] == 0xc5u8 && code[0x301] == 0xddu8 && code[0x302] == 0x72u8 && code[0x303] == 0xd4u8
        && code[0x304] == 0x14u8 && code[0x305] == 0xc5u8 && code[0x306] == 0x85u8 && code[0x307] == 0xebu8 && code[0x308] == 0xe4u8 && code[0x309] == 0xc5u8 && code[0x30a] == 0xfdu8 && code[0x30b] == 0xfeu8 && code[0x30c] == 0xc4u8 && code[0x30d] == 0xc5u8 && code[0x30e] == 0x1du8 && code[0x30f] == 0xefu8
        && code[0x310] == 0xe0u8 && code[0x311] == 0xc4u8 && code[0x312] == 0x62u8 && code[0x313] == 0x1du8 && code[0x314] == 0x00u8 && code[0x315] == 0xa4u8 && code[0x316] == 0x24u8 && code[0x317] == 0xc0u8 && code[0x318] == 0x02u8 && code[0x319] == 0x00u8 && code[0x31a] == 0x00u8 && code[0x31b] == 0xc4u8
        && code[0x31c] == 0x41u8 && code[0x31d] == 0x3du8 && code[0x31e] == 0xfeu8 && code[0x31f] == 0xc4u8 && code[0x320] == 0xc5u8 && code[0x321] == 0xbdu8 && code[0x322] == 0xefu8 && code[0x323] == 0xe4u8 && code[0x324] == 0xc5u8 && code[0x325] == 0x85u8 && code[0x326] == 0x72u8 && code[0x327] == 0xf4u8
        && code[0x328] == 0x07u8 && code[0x329] == 0xc5u8 && code[0x32a] == 0xddu8 && code[0x32b] == 0x72u8 && code[0x32c] == 0xd4u8 && code[0x32d] == 0x19u8 && code[0x32e] == 0xc5u8 && code[0x32f] == 0x85u8 && code[0x330] == 0xebu8 && code[0x331] == 0xe4u8,
{}

proof fn lemma_cc_dr8_q1_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x332] == 0xc5u8 && code[0x333] == 0xf5u8 && code[0x334] == 0xfeu8 && code[0x335] == 0xcdu8 && code[0x336] == 0xc5u8 && code[0x337] == 0x15u8 && code[0x338] == 0xefu8 && code[0x339] == 0xe9u8 && code[0x33a] == 0xc4u8 && code[0x33b] == 0x62u8 && code[0x33c] == 0x15u8 && code[0x33d] == 0x00u8
        && code[0x33e] == 0xacu8 && code[0x33f] == 0x24u8 && code[0x340] == 0xa0u8 && code[0x341] == 0x02u8 && code[0x342] == 0x00u8 && code[0x343] == 0x00u8 && code[0x344] == 0xc4u8 && code[0x345] == 0x41u8 && code[0x346] == 0x35u8 && code[0x347] == 0xfeu8 && code[0x348] == 0xcdu8 && code[0x349] == 0xc5u8
        && code[0x34a] == 0xb5u8 && code[0x34b] == 0xefu8 && code[0x34c] == 0xedu8 && code[0x34d] == 0xc5u8 && code[0x34e] == 0x85u8 && code[0x34f] == 0x72u8 && code[0x350] == 0xf5u8 && code[0x351] == 0x0cu8 && code[0x352] == 0xc5u8 && code[0x353] == 0xd5u8 && code[0x354] == 0x72u8 && code[0x355] == 0xd5u8
        && code[0x356] == 0x14u8 && code[0x357] == 0xc5u8 && code[0x358] == 0x85u8 && code[0x359] == 0xebu8 && code[0x35a] == 0xedu8 && code[0x35b] == 0xc5u8 && code[0x35c] == 0xf5u8 && code[0x35d] == 0xfeu8 && code[0x35e] == 0xcdu8 && code[0x35f] == 0xc5u8 && code[0x360] == 0x15u8 && code[0x361] == 0xefu8
        && code[0x362] == 0xe9u8 && code[0x363] == 0xc4u8 && code[0x364] == 0x62u8 && code[0x365] == 0x15u8 && code[0x366] == 0x00u8 && code[0x367] == 0xacu8 && code[0x368] == 0x24u8 && code[0x369] == 0xc0u8 && code[0x36a] == 0x02u8 && code[0x36b] == 0x00u8 && code[0x36c] == 0x00u8 && code[0x36d] == 0xc4u8
        && code[0x36e] == 0x41u8 && code[0x36f] == 0x35u8 && code[0x370] == 0xfeu8 && code[0x371] == 0xcdu8 && code[0x372] == 0xc5u8 && code[0x373] == 0xb5u8 && code[0x374] == 0xefu8 && code[0x375] == 0xedu8 && code[0x376] == 0xc5u8 && code[0x377] == 0x85u8 && code[0x378] == 0x72u8 && code[0x379] == 0xf5u8
        && code[0x37a] == 0x07u8 && code[0x37b] == 0xc5u8 && code[0x37c] == 0xd5u8 && code[0x37d] == 0x72u8 && code[0x37e] == 0xd5u8 && code[0x37f] == 0x19u8 && code[0x380] == 0xc5u8 && code[0x381] == 0x85u8 && code[0x382] == 0xebu8 && code[0x383] == 0xedu8,
{}

proof fn lemma_cc_dr8_q2_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x384] == 0xc5u8 && code[0x385] == 0xedu8 && code[0x386] == 0xfeu8 && code[0x387] == 0xd6u8 && code[0x388] == 0xc5u8 && code[0x389] == 0x0du8 && code[0x38a] == 0xefu8 && code[0x38b] == 0xf2u8 && code[0x38c] == 0xc4u8 && code[0x38d] == 0x62u8 && code[0x38e] == 0x0du8 && code[0x38f] == 0x00u8
        && code[0x390] == 0xb4u8 && code[0x391] == 0x24u8 && code[0x392] == 0xa0u8 && code[0x393] == 0x02u8 && code[0x394] == 0x00u8 && code[0x395] == 0x00u8 && code[0x396] == 0xc4u8 && code[0x397] == 0x41u8 && code[0x398] == 0x2du8 && code[0x399] == 0xfeu8 && code[0x39a] == 0xd6u8 && code[0x39b] == 0xc5u8
        && code[0x39c] == 0xadu8 && code[0x39d] == 0xefu8 && code[0x39e] == 0xf6u8 && code[0x39f] == 0xc5u8 && code[0x3a0] == 0x85u8 && code[0x3a1] == 0x72u8 && code[0x3a2] == 0xf6u8 && code[0x3a3] == 0x0cu8 && code[0x3a4] == 0xc5u8 && code[0x3a5] == 0xcdu8 && code[0x3a6] == 0x72u8 && code[0x3a7] == 0xd6u8
        && code[0x3a8] == 0x14u8 && code[0x3a9] == 0xc5u8 && code[0x3aa] == 0x85u8 && code[0x3ab] == 0xebu8 && code[0x3ac] == 0xf6u8 && code[0x3ad] == 0xc5u8 && code[0x3ae] == 0xedu8 && code[0x3af] == 0xfeu8 && code[0x3b0] == 0xd6u8 && code[0x3b1] == 0xc5u8 && code[0x3b2] == 0x0du8 && code[0x3b3] == 0xefu8
        && code[0x3b4] == 0xf2u8 && code[0x3b5] == 0xc4u8 && code[0x3b6] == 0x62u8 && code[0x3b7] == 0x0du8 && code[0x3b8] == 0x00u8 && code[0x3b9] == 0xb4u8 && code[0x3ba] == 0x24u8 && code[0x3bb] == 0xc0u8 && code[0x3bc] == 0x02u8 && code[0x3bd] == 0x00u8 && code[0x3be] == 0x00u8 && code[0x3bf] == 0xc4u8
        && code[0x3c0] == 0x41u8 && code[0x3c1] == 0x2du8 && code[0x3c2] == 0xfeu8 && code[0x3c3] == 0xd6u8 && code[0x3c4] == 0xc5u8 && code[0x3c5] == 0xadu8 && code[0x3c6] == 0xefu8 && code[0x3c7] == 0xf6u8 && code[0x3c8] == 0xc5u8 && code[0x3c9] == 0x85u8 && code[0x3ca] == 0x72u8 && code[0x3cb] == 0xf6u8
        && code[0x3cc] == 0x07u8 && code[0x3cd] == 0xc5u8 && code[0x3ce] == 0xcdu8 && code[0x3cf] == 0x72u8 && code[0x3d0] == 0xd6u8 && code[0x3d1] == 0x19u8 && code[0x3d2] == 0xc5u8 && code[0x3d3] == 0x85u8 && code[0x3d4] == 0xebu8 && code[0x3d5] == 0xf6u8,
{}

proof fn lemma_cc_dr8_q3_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x3e8] == 0xc5u8 && code[0x3e9] == 0xe5u8 && code[0x3ea] == 0xfeu8 && code[0x3eb] == 0xdfu8 && code[0x3ec] == 0xc5u8 && code[0x3ed] == 0x05u8 && code[0x3ee] == 0xefu8 && code[0x3ef] == 0xfbu8 && code[0x3f0] == 0xc4u8 && code[0x3f1] == 0x62u8 && code[0x3f2] == 0x05u8 && code[0x3f3] == 0x00u8
        && code[0x3f4] == 0xbcu8 && code[0x3f5] == 0x24u8 && code[0x3f6] == 0xa0u8 && code[0x3f7] == 0x02u8 && code[0x3f8] == 0x00u8 && code[0x3f9] == 0x00u8 && code[0x3fa] == 0xc4u8 && code[0x3fb] == 0x41u8 && code[0x3fc] == 0x25u8 && code[0x3fd] == 0xfeu8 && code[0x3fe] == 0xdfu8 && code[0x3ff] == 0xc5u8
        && code[0x400] == 0xa5u8 && code[0x401] == 0xefu8 && code[0x402] == 0xffu8 && code[0x403] == 0xc5u8 && code[0x404] == 0x9du8 && code[0x405] == 0x72u8 && code[0x406] == 0xf7u8 && code[0x407] == 0x0cu8 && code[0x408] == 0xc5u8 && code[0x409] == 0xc5u8 && code[0x40a] == 0x72u8 && code[0x40b] == 0xd7u8
        && code[0x40c] == 0x14u8 && code[0x40d] == 0xc5u8 && code[0x40e] == 0x9du8 && code[0x40f] == 0xebu8 && code[0x410] == 0xffu8 && code[0x411] == 0xc5u8 && code[0x412] == 0xe5u8 && code[0x413] == 0xfeu8 && code[0x414] == 0xdfu8 && code[0x415] == 0xc5u8 && code[0x416] == 0x05u8 && code[0x417] == 0xefu8
        && code[0x418] == 0xfbu8 && code[0x419] == 0xc4u8 && code[0x41a] == 0x62u8 && code[0x41b] == 0x05u8 && code[0x41c] == 0x00u8 && code[0x41d] == 0xbcu8 && code[0x41e] == 0x24u8 && code[0x41f] == 0xc0u8 && code[0x420] == 0x02u8 && code[0x421] == 0x00u8 && code[0x422] == 0x00u8 && code[0x423] == 0xc4u8
        && code[0x424] == 0x41u8 && code[0x425] == 0x25u8 && code[0x426] == 0xfeu8 && code[0x427] == 0xdfu8 && code[0x428] == 0xc5u8 && code[0x429] == 0xa5u8 && code[0x42a] == 0xefu8 && code[0x42b] == 0xffu8 && code[0x42c] == 0xc5u8 && code[0x42d] == 0x9du8 && code[0x42e] == 0x72u8 && code[0x42f] == 0xf7u8
        && code[0x430] == 0x07u8 && code[0x431] == 0xc5u8 && code[0x432] == 0xc5u8 && code[0x433] == 0x72u8 && code[0x434] == 0xd7u8 && code[0x435] == 0x19u8 && code[0x436] == 0xc5u8 && code[0x437] == 0x9du8 && code[0x438] == 0xebu8 && code[0x439] == 0xffu8,
{}

proof fn lemma_cc_dr8_q4_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x44c] == 0xc5u8 && code[0x44d] == 0xfdu8 && code[0x44e] == 0xfeu8 && code[0x44f] == 0xc5u8 && code[0x450] == 0xc5u8 && code[0x451] == 0x05u8 && code[0x452] == 0xefu8 && code[0x453] == 0xf8u8 && code[0x454] == 0xc4u8 && code[0x455] == 0x62u8 && code[0x456] == 0x05u8 && code[0x457] == 0x00u8
        && code[0x458] == 0xbcu8 && code[0x459] == 0x24u8 && code[0x45a] == 0xa0u8 && code[0x45b] == 0x02u8 && code[0x45c] == 0x00u8 && code[0x45d] == 0x00u8 && code[0x45e] == 0xc4u8 && code[0x45f] == 0x41u8 && code[0x460] == 0x2du8 && code[0x461] == 0xfeu8 && code[0x462] == 0xd7u8 && code[0x463] == 0xc5u8
        && code[0x464] == 0xadu8 && code[0x465] == 0xefu8 && code[0x466] == 0xedu8 && code[0x467] == 0xc5u8 && code[0x468] == 0xf5u8 && code[0x469] == 0x72u8 && code[0x46a] == 0xf5u8 && code[0x46b] == 0x0cu8 && code[0x46c] == 0xc5u8 && code[0x46d] == 0xd5u8 && code[0x46e] == 0x72u8 && code[0x46f] == 0xd5u8
        && code[0x470] == 0x14u8 && code[0x471] == 0xc5u8 && code[0x472] == 0xd5u8 && code[0x473] == 0xebu8 && code[0x474] == 0xe9u8 && code[0x475] == 0xc5u8 && code[0x476] == 0xfdu8 && code[0x477] == 0xfeu8 && code[0x478] == 0xc5u8 && code[0x479] == 0xc5u8 && code[0x47a] == 0x05u8 && code[0x47b] == 0xefu8
        && code[0x47c] == 0xf8u8 && code[0x47d] == 0xc4u8 && code[0x47e] == 0x62u8 && code[0x47f] == 0x05u8 && code[0x480] == 0x00u8 && code[0x481] == 0xbcu8 && code[0x482] == 0x24u8 && code[0x483] == 0xc0u8 && code[0x484] == 0x02u8 && code[0x485] == 0x00u8 && code[0x486] == 0x00u8 && code[0x487] == 0xc4u8
        && code[0x488] == 0x41u8 && code[0x489] == 0x2du8 && code[0x48a] == 0xfeu8 && code[0x48b] == 0xd7u8 && code[0x48c] == 0xc5u8 && code[0x48d] == 0xadu8 && code[0x48e] == 0xefu8 && code[0x48f] == 0xedu8 && code[0x490] == 0xc5u8 && code[0x491] == 0xf5u8 && code[0x492] == 0x72u8 && code[0x493] == 0xf5u8
        && code[0x494] == 0x07u8 && code[0x495] == 0xc5u8 && code[0x496] == 0xd5u8 && code[0x497] == 0x72u8 && code[0x498] == 0xd5u8 && code[0x499] == 0x19u8 && code[0x49a] == 0xc5u8 && code[0x49b] == 0xd5u8 && code[0x49c] == 0xebu8 && code[0x49d] == 0xe9u8,
{}

proof fn lemma_cc_dr8_q5_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x4b0] == 0xc5u8 && code[0x4b1] == 0xf5u8 && code[0x4b2] == 0xfeu8 && code[0x4b3] == 0xceu8 && code[0x4b4] == 0xc5u8 && code[0x4b5] == 0x1du8 && code[0x4b6] == 0xefu8 && code[0x4b7] == 0xe1u8 && code[0x4b8] == 0xc4u8 && code[0x4b9] == 0x62u8 && code[0x4ba] == 0x1du8 && code[0x4bb] == 0x00u8
        && code[0x4bc] == 0xa4u8 && code[0x4bd] == 0x24u8 && code[0x4be] == 0xa0u8 && code[0x4bf] == 0x02u8 && code[0x4c0] == 0x00u8 && code[0x4c1] == 0x00u8 && code[0x4c2] == 0xc4u8 && code[0x4c3] == 0x41u8 && code[0x4c4] == 0x25u8 && code[0x4c5] == 0xfeu8 && code[0x4c6] == 0xdcu8 && code[0x4c7] == 0xc5u8
        && code[0x4c8] == 0xa5u8 && code[0x4c9] == 0xefu8 && code[0x4ca] == 0xf6u8 && code[0x4cb] == 0xc5u8 && code[0x4cc] == 0xfdu8 && code[0x4cd] == 0x72u8 && code[0x4ce] == 0xf6u8 && code[0x4cf] == 0x0cu8 && code[0x4d0] == 0xc5u8 && code[0x4d1] == 0xcdu8 && code[0x4d2] == 0x72u8 && code[0x4d3] == 0xd6u8
        && code[0x4d4] == 0x14u8 && code[0x4d5] == 0xc5u8 && code[0x4d6] == 0xcdu8 && code[0x4d7] == 0xebu8 && code[0x4d8] == 0xf0u8 && code[0x4d9] == 0xc5u8 && code[0x4da] == 0xf5u8 && code[0x4db] == 0xfeu8 && code[0x4dc] == 0xceu8 && code[0x4dd] == 0xc5u8 && code[0x4de] == 0x1du8 && code[0x4df] == 0xefu8
        && code[0x4e0] == 0xe1u8 && code[0x4e1] == 0xc4u8 && code[0x4e2] == 0x62u8 && code[0x4e3] == 0x1du8 && code[0x4e4] == 0x00u8 && code[0x4e5] == 0xa4u8 && code[0x4e6] == 0x24u8 && code[0x4e7] == 0xc0u8 && code[0x4e8] == 0x02u8 && code[0x4e9] == 0x00u8 && code[0x4ea] == 0x00u8 && code[0x4eb] == 0xc4u8
        && code[0x4ec] == 0x41u8 && code[0x4ed] == 0x25u8 && code[0x4ee] == 0xfeu8 && code[0x4ef] == 0xdcu8 && code[0x4f0] == 0xc5u8 && code[0x4f1] == 0xa5u8 && code[0x4f2] == 0xefu8 && code[0x4f3] == 0xf6u8 && code[0x4f4] == 0xc5u8 && code[0x4f5] == 0xfdu8 && code[0x4f6] == 0x72u8 && code[0x4f7] == 0xf6u8
        && code[0x4f8] == 0x07u8 && code[0x4f9] == 0xc5u8 && code[0x4fa] == 0xcdu8 && code[0x4fb] == 0x72u8 && code[0x4fc] == 0xd6u8 && code[0x4fd] == 0x19u8 && code[0x4fe] == 0xc5u8 && code[0x4ff] == 0xcdu8 && code[0x500] == 0xebu8 && code[0x501] == 0xf0u8,
{}

proof fn lemma_cc_dr8_q6_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x502] == 0xc5u8 && code[0x503] == 0xedu8 && code[0x504] == 0xfeu8 && code[0x505] == 0xd7u8 && code[0x506] == 0xc5u8 && code[0x507] == 0x15u8 && code[0x508] == 0xefu8 && code[0x509] == 0xeau8 && code[0x50a] == 0xc4u8 && code[0x50b] == 0x62u8 && code[0x50c] == 0x15u8 && code[0x50d] == 0x00u8
        && code[0x50e] == 0xacu8 && code[0x50f] == 0x24u8 && code[0x510] == 0xa0u8 && code[0x511] == 0x02u8 && code[0x512] == 0x00u8 && code[0x513] == 0x00u8 && code[0x514] == 0xc4u8 && code[0x515] == 0x41u8 && code[0x516] == 0x3du8 && code[0x517] == 0xfeu8 && code[0x518] == 0xc5u8 && code[0x519] == 0xc5u8
        && code[0x51a] == 0xbdu8 && code[0x51b] == 0xefu8 && code[0x51c] == 0xffu8 && code[0x51d] == 0xc5u8 && code[0x51e] == 0xfdu8 && code[0x51f] == 0x72u8 && code[0x520] == 0xf7u8 && code[0x521] == 0x0cu8 && code[0x522] == 0xc5u8 && code[0x523] == 0xc5u8 && code[0x524] == 0x72u8 && code[0x525] == 0xd7u8
        && code[0x526] == 0x14u8 && code[0x527] == 0xc5u8 && code[0x528] == 0xc5u8 && code[0x529] == 0xebu8 && code[0x52a] == 0xf8u8 && code[0x52b] == 0xc5u8 && code[0x52c] == 0xedu8 && code[0x52d] == 0xfeu8 && code[0x52e] == 0xd7u8 && code[0x52f] == 0xc5u8 && code[0x530] == 0x15u8 && code[0x531] == 0xefu8
        && code[0x532] == 0xeau8 && code[0x533] == 0xc4u8 && code[0x534] == 0x62u8 && code[0x535] == 0x15u8 && code[0x536] == 0x00u8 && code[0x537] == 0xacu8 && code[0x538] == 0x24u8 && code[0x539] == 0xc0u8 && code[0x53a] == 0x02u8 && code[0x53b] == 0x00u8 && code[0x53c] == 0x00u8 && code[0x53d] == 0xc4u8
        && code[0x53e] == 0x41u8 && code[0x53f] == 0x3du8 && code[0x540] == 0xfeu8 && code[0x541] == 0xc5u8 && code[0x542] == 0xc5u8 && code[0x543] == 0xbdu8 && code[0x544] == 0xefu8 && code[0x545] == 0xffu8 && code[0x546] == 0xc5u8 && code[0x547] == 0xfdu8 && code[0x548] == 0x72u8 && code[0x549] == 0xf7u8
        && code[0x54a] == 0x07u8 && code[0x54b] == 0xc5u8 && code[0x54c] == 0xc5u8 && code[0x54d] == 0x72u8 && code[0x54e] == 0xd7u8 && code[0x54f] == 0x19u8 && code[0x550] == 0xc5u8 && code[0x551] == 0xc5u8 && code[0x552] == 0xebu8 && code[0x553] == 0xf8u8,
{}

proof fn lemma_cc_dr8_q7_bytes(code: Seq<u8>)
    requires code == UWS_CHACHA20_XOR_AVX2_BYTES@,
    ensures
        code[0x554] == 0xc5u8 && code[0x555] == 0xe5u8 && code[0x556] == 0xfeu8 && code[0x557] == 0xdcu8 && code[0x558] == 0xc5u8 && code[0x559] == 0x0du8 && code[0x55a] == 0xefu8 && code[0x55b] == 0xf3u8 && code[0x55c] == 0xc4u8 && code[0x55d] == 0x62u8 && code[0x55e] == 0x0du8 && code[0x55f] == 0x00u8
        && code[0x560] == 0xb4u8 && code[0x561] == 0x24u8 && code[0x562] == 0xa0u8 && code[0x563] == 0x02u8 && code[0x564] == 0x00u8 && code[0x565] == 0x00u8 && code[0x566] == 0xc4u8 && code[0x567] == 0x41u8 && code[0x568] == 0x35u8 && code[0x569] == 0xfeu8 && code[0x56a] == 0xceu8 && code[0x56b] == 0xc5u8
        && code[0x56c] == 0xb5u8 && code[0x56d] == 0xefu8 && code[0x56e] == 0xe4u8 && code[0x56f] == 0xc5u8 && code[0x570] == 0xfdu8 && code[0x571] == 0x72u8 && code[0x572] == 0xf4u8 && code[0x573] == 0x0cu8 && code[0x574] == 0xc5u8 && code[0x575] == 0xddu8 && code[0x576] == 0x72u8 && code[0x577] == 0xd4u8
        && code[0x578] == 0x14u8 && code[0x579] == 0xc5u8 && code[0x57a] == 0xddu8 && code[0x57b] == 0xebu8 && code[0x57c] == 0xe0u8 && code[0x57d] == 0xc5u8 && code[0x57e] == 0xe5u8 && code[0x57f] == 0xfeu8 && code[0x580] == 0xdcu8 && code[0x581] == 0xc5u8 && code[0x582] == 0x0du8 && code[0x583] == 0xefu8
        && code[0x584] == 0xf3u8 && code[0x585] == 0xc4u8 && code[0x586] == 0x62u8 && code[0x587] == 0x0du8 && code[0x588] == 0x00u8 && code[0x589] == 0xb4u8 && code[0x58a] == 0x24u8 && code[0x58b] == 0xc0u8 && code[0x58c] == 0x02u8 && code[0x58d] == 0x00u8 && code[0x58e] == 0x00u8 && code[0x58f] == 0xc4u8
        && code[0x590] == 0x41u8 && code[0x591] == 0x35u8 && code[0x592] == 0xfeu8 && code[0x593] == 0xceu8 && code[0x594] == 0xc5u8 && code[0x595] == 0xb5u8 && code[0x596] == 0xefu8 && code[0x597] == 0xe4u8 && code[0x598] == 0xc5u8 && code[0x599] == 0xfdu8 && code[0x59a] == 0x72u8 && code[0x59b] == 0xf4u8
        && code[0x59c] == 0x07u8 && code[0x59d] == 0xc5u8 && code[0x59e] == 0xddu8 && code[0x59f] == 0x72u8 && code[0x5a0] == 0xd4u8 && code[0x5a1] == 0x19u8 && code[0x5a2] == 0xc5u8 && code[0x5a3] == 0xddu8 && code[0x5a4] == 0xebu8 && code[0x5a5] == 0xe0u8,
{}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr8_col_half(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    st0: Seq<Seq<u32>>,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        st0.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
        exts.len() >= idx + 67,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x2d7u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s0, r) == spec_words8_to_ymm(st0[r as int]),
    ensures
        ({
            let st1 = spec_qr8_step(st0, 0, 4, 8, 12);
            let st2 = spec_qr8_step(st1, 1, 5, 9, 13);
            let st3 = spec_qr8_step(st2, 2, 6, 10, 14);
            let st4 = spec_qr8_step(st3, 3, 7, 11, 15);
            spec_exec_n_from(code, code_base, exts, idx, s0, 67) == Some(s)
                && s.regs == s0.regs && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x43au64)
                && spec_perms_eq(s0, s)
                && spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x300) as u64, 32)
                && spec_mem_bytes(s.mem, (frame + 0x300) as u64, 32) == spec_words8_to_ymm(st4[12])
                && spec_mem_bytes(s.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32()
                && spec_mem_bytes(s.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32()
                && (forall|r: u8| 0 <= r < 16u8 && r != 12u8 ==> spec_ymm(s, r) == spec_words8_to_ymm(st4[r as int]))
        }),
{
    lemma_cc_vex_bits();
    assert(
        code[0x2d7] == 0xc5u8 && code[0x2d8] == 0x7eu8 && code[0x2d9] == 0x7fu8 && code[0x2da] == 0xbcu8 && code[0x2db] == 0x24u8 && code[0x2dc] == 0x00u8 && code[0x2dd] == 0x03u8 && code[0x2de] == 0x00u8 && code[0x2df] == 0x00u8
    );
    assert(
        code[0x3d6] == 0xc5u8 && code[0x3d7] == 0x7eu8 && code[0x3d8] == 0x6fu8 && code[0x3d9] == 0xbcu8 && code[0x3da] == 0x24u8 && code[0x3db] == 0x00u8 && code[0x3dc] == 0x03u8 && code[0x3dd] == 0x00u8 && code[0x3de] == 0x00u8 && code[0x3df] == 0xc5u8 && code[0x3e0] == 0x7eu8 && code[0x3e1] == 0x7fu8
        && code[0x3e2] == 0xa4u8 && code[0x3e3] == 0x24u8 && code[0x3e4] == 0x00u8 && code[0x3e5] == 0x03u8 && code[0x3e6] == 0x00u8 && code[0x3e7] == 0x00u8
    );
    assert((0x300u32 & 0xffu32) as u8 == 0x00u8 && ((0x300u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x300u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x300u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    let sc = (frame + 0x300) as u64;
    lemma_sext_u32_small_eq(0x300u32);
    lemma_mem_range_writable_subrange(s0, frame, 1384nat, sc, 32);
    lemma_mem_range_no_sink_subrange(s0, frame, 1384nat, sc, 32);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x2d7int, s0.rip, true, 15u8, 2u8, 0x300u32);
    let sp0 = lemma_step_vmovdqu_store(code, code_base, exts[idx as int], s0, 9usize, true, REG_RSP, 0x300i64, 15u8, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, sp0, 0);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp0.mem, sc, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp0.mem, sc, 32, (frame + 0x2c0) as u64, 32);
    lemma_mem_range_readable_subrange(sp0, frame, 1392nat, (frame + 0x2a0) as u64, 32);
    lemma_mem_range_readable_subrange(sp0, frame, 1392nat, (frame + 0x2c0) as u64, 32);
    lemma_cc_dr8_q0_bytes(code);
    assert(forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(sp0, r) == spec_ymm(s0, r));
    let st1 = spec_qr8_step(st0, 0, 4, 8, 12);
    let q0 = lemma_cc_qr8_seq(code, code_base, exts, idx + 1, sp0, 0x2e0int, st0, 0u8, 4u8, 8u8, 12u8, 15u8, true, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, sp0, q0, 1, 16);
    lemma_cc_dr8_q1_bytes(code);
    let st2 = spec_qr8_step(st1, 1, 5, 9, 13);
    let q1 = lemma_cc_qr8_seq(code, code_base, exts, idx + 17, q0, 0x332int, st1, 1u8, 5u8, 9u8, 13u8, 15u8, true, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, q0, q1, 17, 16);
    lemma_cc_dr8_q2_bytes(code);
    let st3 = spec_qr8_step(st2, 2, 6, 10, 14);
    let q2 = lemma_cc_qr8_seq(code, code_base, exts, idx + 33, q1, 0x384int, st2, 2u8, 6u8, 10u8, 14u8, 15u8, true, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, q1, q2, 33, 16);
    assert(st3[15] == st0[15]);
    assert(q2.mem == sp0.mem);
    assert(spec_mem_bytes(sp0.mem, sc, 32) == spec_words8_to_ymm(st0[15])) by {
        assert(spec_mem_bytes(sp0.mem, sc, 32) =~= spec_ymm(s0, 15u8));
    };
    lemma_mem_range_readable_subrange(q2, frame, 1392nat, sc, 32);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0x3d6int, q2.rip, true, 15u8, 2u8, 0x300u32);
    let r15 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 49) as int], q2, 9usize, true, 15u8, REG_RSP, 0x300i64, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, q2, r15, 49);
    let r15_v = Seq::new(32, |i: int| if i < 32 { q2.mem[(sc as int + i) as u64] } else { 0u8 });
    assert(r15.ymm == spec_write_ymm_concrete(q2.ymm, 15u8, r15_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { q2.mem[(sc as int + i) as u64] } else { 0u8 }) =~= r15_v);
    };
    lemma_read_write_ymm_same(q2.ymm, 15u8, r15_v);
    assert(r15_v =~= spec_mem_bytes(q2.mem, sc, 32));
    assert(r15_v =~= spec_words8_to_ymm(st3[15]));
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x3dfint, r15.rip, true, 12u8, 2u8, 0x300u32);
    let sp12 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 50) as int], r15, 9usize, true, REG_RSP, 0x300i64, 12u8, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, r15, sp12, 50);
    assert(sp12.ymm == r15.ymm);
    assert forall|r: u8| 0 <= r < 16u8 && r != 12u8 implies spec_ymm(sp12, r) == spec_words8_to_ymm(st3[r as int]) by {
        assert(spec_ymm(sp12, r) == spec_ymm(r15, r));
        if r != 15u8 {
            lemma_read_write_ymm_diff(q2.ymm, 15u8, r, r15_v);
            assert(spec_ymm(q2, r) == spec_words8_to_ymm(st3[r as int]));
        }
    };
    assert(spec_mem_bytes(sp12.mem, sc, 32) == spec_words8_to_ymm(st3[12])) by {
        assert(spec_mem_bytes(sp12.mem, sc, 32) =~= spec_ymm(r15, 12u8));
        lemma_read_write_ymm_diff(q2.ymm, 15u8, 12u8, r15_v);
        assert(spec_ymm(q2, 12u8) == spec_words8_to_ymm(st3[12]));
    };
    lemma_mem_eq_outside_trans(s0.mem, sp0.mem, sp12.mem, sc, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp12.mem, sc, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp12.mem, sc, 32, (frame + 0x2c0) as u64, 32);
    lemma_mem_range_readable_subrange(sp12, frame, 1392nat, (frame + 0x2a0) as u64, 32);
    lemma_mem_range_readable_subrange(sp12, frame, 1392nat, (frame + 0x2c0) as u64, 32);
    lemma_cc_dr8_q3_bytes(code);
    let q3 = lemma_cc_qr8_seq(code, code_base, exts, idx + 51, sp12, 0x3e8int, st3, 3u8, 7u8, 11u8, 15u8, 12u8, true, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, sp12, q3, 51, 16);
    assert(spec_qr8_step(st3, 3, 7, 11, 15)[12] == st3[12]);
    assert(spec_mem_bytes(q3.mem, sc, 32) == spec_words8_to_ymm(st3[12]));
    q3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr8_diag_half(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    st4: Seq<Seq<u32>>,
    eax_val: u32,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        1 <= eax_val <= 10,
        st4.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st4[r]).len() == 8,
        exts.len() >= idx + 71,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x43au64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RAX) & 0xffff_ffffu64) == eax_val as u64,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x300) as u64, 32) == spec_words8_to_ymm(st4[12]),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        forall|r: u8| 0 <= r < 16u8 && r != 12u8 ==> spec_ymm(s0, r) == spec_words8_to_ymm(st4[r as int]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 71) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(if eax_val > 1 { 0x2d7u64 } else { 0x5b7u64 }),
        spec_perms_eq(s0, s),
        (spec_reg64(s, REG_RAX) & 0xffff_ffffu64) == (eax_val - 1) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x300) as u64, 32),
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s, r) == spec_words8_to_ymm(spec_qr8_step(spec_qr8_step(spec_qr8_step(spec_qr8_step(st4, 0, 5, 10, 15), 1, 6, 11, 12), 2, 7, 8, 13), 3, 4, 9, 14)[r as int]),
{
    lemma_cc_vex_bits();
    assert(
        code[0x43a] == 0xc5u8 && code[0x43b] == 0x7eu8 && code[0x43c] == 0x6fu8 && code[0x43d] == 0xa4u8 && code[0x43e] == 0x24u8 && code[0x43f] == 0x00u8 && code[0x440] == 0x03u8 && code[0x441] == 0x00u8 && code[0x442] == 0x00u8 && code[0x443] == 0xc5u8 && code[0x444] == 0xfeu8 && code[0x445] == 0x7fu8
        && code[0x446] == 0x8cu8 && code[0x447] == 0x24u8 && code[0x448] == 0x00u8 && code[0x449] == 0x03u8 && code[0x44a] == 0x00u8 && code[0x44b] == 0x00u8
    );
    assert(
        code[0x49e] == 0xc5u8 && code[0x49f] == 0xfeu8 && code[0x4a0] == 0x6fu8 && code[0x4a1] == 0x8cu8 && code[0x4a2] == 0x24u8 && code[0x4a3] == 0x00u8 && code[0x4a4] == 0x03u8 && code[0x4a5] == 0x00u8 && code[0x4a6] == 0x00u8 && code[0x4a7] == 0xc5u8 && code[0x4a8] == 0xfeu8 && code[0x4a9] == 0x7fu8
        && code[0x4aa] == 0x84u8 && code[0x4ab] == 0x24u8 && code[0x4ac] == 0x00u8 && code[0x4ad] == 0x03u8 && code[0x4ae] == 0x00u8 && code[0x4af] == 0x00u8
    );
    assert(
        code[0x5a6] == 0xc5u8 && code[0x5a7] == 0xfeu8 && code[0x5a8] == 0x6fu8 && code[0x5a9] == 0x84u8 && code[0x5aa] == 0x24u8 && code[0x5ab] == 0x00u8 && code[0x5ac] == 0x03u8 && code[0x5ad] == 0x00u8 && code[0x5ae] == 0x00u8 && code[0x5af] == 0xffu8 && code[0x5b0] == 0xc8u8 && code[0x5b1] == 0x0fu8
        && code[0x5b2] == 0x85u8 && code[0x5b3] == 0x20u8 && code[0x5b4] == 0xfdu8 && code[0x5b5] == 0xffu8 && code[0x5b6] == 0xffu8
    );
    assert((0x300u32 & 0xffu32) as u8 == 0x00u8 && ((0x300u32 >> 8u32) & 0xffu32) as u8 == 0x03u8
        && ((0x300u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x300u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    assert((0xffff_fd20u32 & 0xffu32) as u8 == 0x20u8 && ((0xffff_fd20u32 >> 8u32) & 0xffu32) as u8 == 0xfdu8
        && ((0xffff_fd20u32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_fd20u32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_cc_sext_u32_neg_eq(0xffff_fd20u32, -0x2e0i64);
    assert((-0x2e0i64) as u64 == 0xffff_ffff_ffff_fd20u64) by (bit_vector);
    assert(code_base.wrapping_add(0x5b1u64).wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_fd20u64) == code_base.wrapping_add(0x2d7u64)) by (bit_vector);
    assert((0x80u8 | 5u8) == 0x85u8 && (5u8 & 0xfu8) == 5u8) by (bit_vector);
    let sc = (frame + 0x300) as u64;
    lemma_sext_u32_small_eq(0x300u32);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, sc, 32);
    lemma_mem_range_writable_subrange(s0, frame, 1384nat, sc, 32);
    lemma_mem_range_no_sink_subrange(s0, frame, 1384nat, sc, 32);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0x43aint, s0.rip, true, 12u8, 2u8, 0x300u32);
    let r12 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 9usize, true, 12u8, REG_RSP, 0x300i64, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, r12, 0);
    let r12_v = Seq::new(32, |i: int| if i < 32 { s0.mem[(sc as int + i) as u64] } else { 0u8 });
    assert(r12.ymm == spec_write_ymm_concrete(s0.ymm, 12u8, r12_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { s0.mem[(sc as int + i) as u64] } else { 0u8 }) =~= r12_v);
    };
    lemma_read_write_ymm_same(s0.ymm, 12u8, r12_v);
    assert(r12_v =~= spec_words8_to_ymm(st4[12]));
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x443int, r12.rip, true, 1u8, 2u8, 0x300u32);
    let sp1 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], r12, 9usize, true, REG_RSP, 0x300i64, 1u8, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, r12, sp1, 1);
    assert forall|r: u8| 0 <= r < 16u8 && r != 1u8 implies spec_ymm(sp1, r) == spec_words8_to_ymm(st4[r as int]) by {
        assert(sp1.ymm == r12.ymm);
        assert(spec_ymm(sp1, r) == spec_ymm(r12, r));
        if r != 12u8 {
            lemma_read_write_ymm_diff(s0.ymm, 12u8, r, r12_v);
            assert(spec_ymm(s0, r) == spec_words8_to_ymm(st4[r as int]));
        }
    };
    assert(spec_mem_bytes(sp1.mem, sc, 32) == spec_words8_to_ymm(st4[1])) by {
        assert(spec_mem_bytes(sp1.mem, sc, 32) =~= spec_ymm(r12, 1u8));
        lemma_read_write_ymm_diff(s0.ymm, 12u8, 1u8, r12_v);
        assert(spec_ymm(s0, 1u8) == spec_words8_to_ymm(st4[1]));
    };
    lemma_mem_bytes_eq_of_outside(s0.mem, sp1.mem, sc, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp1.mem, sc, 32, (frame + 0x2c0) as u64, 32);
    lemma_mem_range_readable_subrange(sp1, frame, 1392nat, (frame + 0x2a0) as u64, 32);
    lemma_mem_range_readable_subrange(sp1, frame, 1392nat, (frame + 0x2c0) as u64, 32);
    lemma_cc_dr8_q4_bytes(code);
    let st5 = spec_qr8_step(st4, 0, 5, 10, 15);
    assert(st5[1] == st4[1]);
    let q4 = lemma_cc_qr8_seq(code, code_base, exts, idx + 2, sp1, 0x44cint, st4, 0u8, 5u8, 10u8, 15u8, 1u8, false, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, sp1, q4, 2, 16);
    assert(q4.mem == sp1.mem);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0x49eint, q4.rip, true, 1u8, 2u8, 0x300u32);
    let r1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 18) as int], q4, 9usize, true, 1u8, REG_RSP, 0x300i64, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, q4, r1, 18);
    let r1_v = Seq::new(32, |i: int| if i < 32 { q4.mem[(sc as int + i) as u64] } else { 0u8 });
    assert(r1.ymm == spec_write_ymm_concrete(q4.ymm, 1u8, r1_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { q4.mem[(sc as int + i) as u64] } else { 0u8 }) =~= r1_v);
    };
    lemma_read_write_ymm_same(q4.ymm, 1u8, r1_v);
    assert(r1_v =~= spec_mem_bytes(q4.mem, sc, 32));
    assert(r1_v =~= spec_words8_to_ymm(st5[1]));
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x4a7int, r1.rip, true, 0u8, 2u8, 0x300u32);
    let sp0b = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 19) as int], r1, 9usize, true, REG_RSP, 0x300i64, 0u8, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, r1, sp0b, 19);
    lemma_mem_eq_outside_trans(s0.mem, sp1.mem, sp0b.mem, sc, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp0b.mem, sc, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp0b.mem, sc, 32, (frame + 0x2c0) as u64, 32);
    lemma_mem_range_readable_subrange(sp0b, frame, 1392nat, (frame + 0x2a0) as u64, 32);
    lemma_mem_range_readable_subrange(sp0b, frame, 1392nat, (frame + 0x2c0) as u64, 32);
    lemma_cc_dr8_q5_bytes(code);
    assert forall|r: u8| 0 <= r < 16u8 && r != 0u8 implies spec_ymm(sp0b, r) == spec_words8_to_ymm(st5[r as int]) by {
        assert(sp0b.ymm == r1.ymm);
        assert(spec_ymm(sp0b, r) == spec_ymm(r1, r));
        if r != 1u8 {
            lemma_read_write_ymm_diff(q4.ymm, 1u8, r, r1_v);
            assert(spec_ymm(q4, r) == spec_words8_to_ymm(st5[r as int]));
        }
    };
    assert(spec_mem_bytes(sp0b.mem, sc, 32) == spec_words8_to_ymm(st5[0])) by {
        assert(spec_mem_bytes(sp0b.mem, sc, 32) =~= spec_ymm(r1, 0u8));
        lemma_read_write_ymm_diff(q4.ymm, 1u8, 0u8, r1_v);
        assert(spec_ymm(q4, 0u8) == spec_words8_to_ymm(st5[0]));
    };
    let st6 = spec_qr8_step(st5, 1, 6, 11, 12);
    let q5 = lemma_cc_qr8_seq(code, code_base, exts, idx + 20, sp0b, 0x4b0int, st5, 1u8, 6u8, 11u8, 12u8, 0u8, false, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, sp0b, q5, 20, 16);
    lemma_cc_dr8_q6_bytes(code);
    let st7 = spec_qr8_step(st6, 2, 7, 8, 13);
    let q6 = lemma_cc_qr8_seq(code, code_base, exts, idx + 36, q5, 0x502int, st6, 2u8, 7u8, 8u8, 13u8, 0u8, false, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, q5, q6, 36, 16);
    lemma_cc_dr8_q7_bytes(code);
    let st8 = spec_qr8_step(st7, 3, 4, 9, 14);
    assert(st8[0] == st5[0]);
    let q7 = lemma_cc_qr8_seq(code, code_base, exts, idx + 52, q6, 0x554int, st7, 3u8, 4u8, 9u8, 14u8, 0u8, false, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, q6, q7, 52, 16);
    assert(q7.mem == sp0b.mem);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0x5a6int, q7.rip, true, 0u8, 2u8, 0x300u32);
    let r0 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 68) as int], q7, 9usize, true, 0u8, REG_RSP, 0x300i64, sc);
    lemma_exec_snoc(code, code_base, exts, idx, s0, q7, r0, 68);
    let r0_v = Seq::new(32, |i: int| if i < 32 { q7.mem[(sc as int + i) as u64] } else { 0u8 });
    assert(r0.ymm == spec_write_ymm_concrete(q7.ymm, 0u8, r0_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { q7.mem[(sc as int + i) as u64] } else { 0u8 }) =~= r0_v);
    };
    lemma_read_write_ymm_same(q7.ymm, 0u8, r0_v);
    assert(r0_v =~= spec_mem_bytes(q7.mem, sc, 32));
    assert(r0_v =~= spec_words8_to_ymm(st8[0]));
    let d1 = lemma_decode_step_incdec_r32(code, code_base, 0x5afint, exts[(idx + 69) as int], r0, REG_RAX, true);
    lemma_exec_snoc(code, code_base, exts, idx, s0, r0, d1, 69);
    assert(r0.regs == s0.regs);
    let r0_rax = spec_reg64(r0, REG_RAX);
    assert((r0_rax as u32) == eax_val) by (bit_vector)
        requires (r0_rax & 0xffff_ffffu64) == eax_val as u64;
    assert(d1.flags.zf == (eax_val == 1));
    assert(uws_x86_ct::isa::model::spec_eval_cond(d1.flags, 5u8) == (eax_val > 1));
    let j1 = lemma_decode_step_jcc(code, code_base, 0x5b1int, exts[(idx + 70) as int], d1, 5u8, true, 0xffff_fd20u32, 0x2d7int, eax_val > 1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, d1, j1, 70);
    assert(j1.regs == d1.regs);
    let j1_rax = spec_reg64(j1, REG_RAX);
    assert(j1_rax == eax_val.wrapping_sub(1u32) as u64);
    assert((j1_rax & 0xffff_ffffu64) == (eax_val - 1) as u64) by (bit_vector)
        requires j1_rax == eax_val.wrapping_sub(1u32) as u64, eax_val >= 1u32;
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(j1, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(d1, r) == spec_reg64(r0, r));
    };
    assert(j1.ymm == r0.ymm);
    assert(j1.mem == sp0b.mem);
    assert(spec_mem_eq_outside(s0.mem, j1.mem, sc, 32));
    assert forall|r: u8| 0 <= r < 16u8 implies spec_ymm(j1, r) == spec_words8_to_ymm(st8[r as int]) by {
        assert(spec_ymm(j1, r) == spec_ymm(r0, r));
        if r != 0u8 {
            lemma_read_write_ymm_diff(q7.ymm, 0u8, r, r0_v);
            assert(spec_ymm(q7, r) == spec_words8_to_ymm(st8[r as int]));
        }
    };
    j1
}

proof fn lemma_cc_dr8_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    st0: Seq<Seq<u32>>,
    eax_val: u32,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        1 <= eax_val <= 10,
        st0.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
        exts.len() >= idx + 138,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x2d7u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RAX) & 0xffff_ffffu64) == eax_val as u64,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s0, r) == spec_words8_to_ymm(st0[r as int]),
    ensures
        ({
            let st_n = spec_dr8_step(st0);
            spec_exec_n_from(code, code_base, exts, idx, s0, 138) == Some(s)
                && s.regs.len() == 128 && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(if eax_val > 1 { 0x2d7u64 } else { 0x5b7u64 })
                && spec_perms_eq(s0, s)
                && (spec_reg64(s, REG_RAX) & 0xffff_ffffu64) == (eax_val - 1) as u64
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x300) as u64, 32)
                && (forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s, r) == spec_words8_to_ymm(st_n[r as int]))
        }),
{
    let st1 = spec_qr8_step(st0, 0, 4, 8, 12);
    let st2 = spec_qr8_step(st1, 1, 5, 9, 13);
    let st3 = spec_qr8_step(st2, 2, 6, 10, 14);
    let st4 = spec_qr8_step(st3, 3, 7, 11, 15);
    let s1 = lemma_cc_dr8_col_half(code, code_base, exts, idx, s0, st0, frame);
    let s2 = lemma_cc_dr8_diag_half(code, code_base, exts, idx + 67, s1, st4, eax_val, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 67, 71);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s2.mem, (frame + 0x300) as u64, 32);
    assert(forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s2, r) == spec_words8_to_ymm(spec_dr8_step(st0)[r as int]));
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_dr8_matches_all_lanes(st0: Seq<Seq<u32>>)
    requires
        st0.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
    ensures
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][0])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][0]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][1])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][1]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][2])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][2]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][3])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][3]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][4])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][4]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][5])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][5]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][6])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][6]),
        spec_chacha20_double_round(Seq::new(16, |k: int| st0[k][7])) == Seq::new(16, |k: int| spec_dr8_step(st0)[k][7]),
{
    lemma_dr8_matches_spec_lane(st0, 0);
    lemma_dr8_matches_spec_lane(st0, 1);
    lemma_dr8_matches_spec_lane(st0, 2);
    lemma_dr8_matches_spec_lane(st0, 3);
    lemma_dr8_matches_spec_lane(st0, 4);
    lemma_dr8_matches_spec_lane(st0, 5);
    lemma_dr8_matches_spec_lane(st0, 6);
    lemma_dr8_matches_spec_lane(st0, 7);
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_dr8_step_wf(st: Seq<Seq<u32>>)
    requires
        st.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st[r]).len() == 8,
    ensures
        spec_dr8_step(st).len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] spec_dr8_step(st)[r]).len() == 8,
{}

proof fn lemma_dr8_iter_wf(st: Seq<Seq<u32>>, n: nat)
    requires
        st.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st[r]).len() == 8,
    ensures
        spec_dr8_iter(st, n).len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] spec_dr8_iter(st, n)[r]).len() == 8,
    decreases n,
{
    if n > 0 {
        lemma_dr8_step_wf(st);
        lemma_dr8_iter_wf(spec_dr8_step(st), (n - 1) as nat);
    }
}

proof fn lemma_dr8_iter_matches_rounds(st0: Seq<Seq<u32>>, r_done: nat, lane: int)
    requires
        0 <= r_done <= 10,
        0 <= lane < 8,
        st0.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
    ensures
        spec_chacha20_rounds_from(Seq::new(16, |k: int| st0[k][lane]), r_done)
            == Seq::new(16, |k: int| spec_dr8_iter(st0, (10 - r_done) as nat)[k][lane]),
    decreases 10 - r_done,
{
    if r_done == 10 {
        assert(spec_dr8_iter(st0, 0) == st0);
        assert(spec_chacha20_rounds_from(Seq::new(16, |k: int| st0[k][lane]), 10)
            == Seq::new(16, |k: int| st0[k][lane]));
    } else {
        lemma_dr8_matches_spec_lane(st0, lane);
        lemma_dr8_step_wf(st0);
        let st1 = spec_dr8_step(st0);
        assert(spec_dr8_iter(st0, (10 - r_done) as nat) == spec_dr8_iter(st1, (9 - r_done) as nat));
        lemma_dr8_iter_matches_rounds(st1, r_done + 1, lane);
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_dr8_base_case(
    s1: SpecConcreteState,
    st0: Seq<Seq<u32>>,
    st1: Seq<Seq<u32>>,
    r_done: nat,
)
    requires
        0 <= r_done < 10,
        r_done + 1 == 10,
        st0.len() == 16 && st1.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st1[r]).len() == 8,
        st1 == spec_dr8_step(st0),
        s1.ymm.len() == 512,
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s1, r) == spec_words8_to_ymm(st1[r as int]),
    ensures
        forall|lane: int, r: int| 0 <= lane < 8 && 0 <= r < 16 ==>
            #[trigger] spec_get_u32_le(spec_ymm(s1, r as u8), (lane % 4) * 4 + (lane / 4) * 16)
                == spec_chacha20_rounds_from(Seq::new(16, |k: int| st0[k][lane]), r_done)[r],
{
    assert forall|lane: int, r: int| 0 <= lane < 8 && 0 <= r < 16 implies
        #[trigger] spec_get_u32_le(spec_ymm(s1, r as u8), (lane % 4) * 4 + (lane / 4) * 16)
            == spec_chacha20_rounds_from(Seq::new(16, |k: int| st0[k][lane]), r_done)[r] by {
        lemma_dr8_iter_matches_rounds(st0, r_done, lane);
        assert(spec_dr8_iter(st0, 1) == st1) by {
            reveal_with_fuel(spec_dr8_iter, 2);
        };
        assert(spec_ymm(s1, r as u8) == spec_words8_to_ymm(st1[r]));
        lemma_get_u32_le_bytes8(st1[r], lane);
        assert((lane % 4) * 4 + (lane / 4) * 16 == lane * 4);
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_dr8_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    st0: Seq<Seq<u32>>,
    r_done: nat,
    frame: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= r_done < 10,
        st0.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st0[r]).len() == 8,
        exts.len() >= idx + (10 - r_done) * 138,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x2d7u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RAX) & 0xffff_ffffu64) == (10 - r_done) as u64,
        frame as nat + 1384nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s0, r) == spec_words8_to_ymm(st0[r as int]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((10 - r_done) * 138) as nat) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x5b7u64),
        spec_perms_eq(s0, s),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, (frame + 0x300) as u64, 32),
        forall|r: u8| 0 <= r < 16u8 ==> spec_ymm(s, r) == spec_words8_to_ymm(spec_dr8_iter(st0, (10 - r_done) as nat)[r as int]),
        forall|lane: int, r: int| 0 <= lane < 8 && 0 <= r < 16 ==>
            #[trigger] spec_get_u32_le(spec_ymm(s, r as u8), (lane % 4) * 4 + (lane / 4) * 16)
                == spec_chacha20_rounds_from(Seq::new(16, |k: int| st0[k][lane]), r_done)[r],
    decreases 10 - r_done,
{
    let s1 = lemma_cc_dr8_body(code, code_base, exts, idx, s0, st0, (10 - r_done) as u32, frame);
    let st1 = spec_dr8_step(st0);
    if r_done + 1 == 10 {
        lemma_dr8_base_case(s1, st0, st1, r_done);
        assert(spec_dr8_iter(st0, 1) == st1) by {
            reveal_with_fuel(spec_dr8_iter, 2);
        };
        s1
    } else {
        lemma_dr8_matches_all_lanes(st0);
        lemma_mem_bytes_eq_of_outside(s0.mem, s1.mem, (frame + 0x300) as u64, 32, (frame + 0x2a0) as u64, 32);
        lemma_mem_bytes_eq_of_outside(s0.mem, s1.mem, (frame + 0x300) as u64, 32, (frame + 0x2c0) as u64, 32);
        let sf = lemma_cc_dr8_loop(code, code_base, exts, idx + 138, s1, st1, r_done + 1, frame);
        lemma_exec_seq(code, code_base, exts, idx, s0, s1, sf, 138, ((9 - r_done) * 138) as nat);
        lemma_mem_eq_outside_trans(s0.mem, s1.mem, sf.mem, (frame + 0x300) as u64, 32);
        assert(spec_dr8_iter(st0, (10 - r_done) as nat) == spec_dr8_iter(st1, (9 - r_done) as nat));
        sf
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_load(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    st: Seq<Seq<u32>>,
    r: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= r <= 16,
        st.len() == 16,
        forall|k: int| 0 <= k < 16 ==> (#[trigger] st[k]).len() == 8,
        exts.len() >= idx + 16,
        cur.regs == s0.regs && cur.mem == s0.mem,
        cur.regs.len() == 128 && cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        forall|k: int| 0 <= k < 16 ==>
            spec_mem_bytes(s0.mem, (frame + 0xa0 + k * 0x20) as u64, 32) == spec_words8_to_ymm(#[trigger] st[k]),
        cur.rip == code_base.wrapping_add((0x242int + (r as int) * 9) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, r) == Some(cur),
        forall|k: u8| 0 <= k < r as u8 ==> spec_ymm(cur, k) == spec_words8_to_ymm(st[k as int]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
        sf.regs == s0.regs && sf.mem == s0.mem && sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x2d2u64),
        spec_perms_eq(s0, sf),
        forall|k: u8| 0 <= k < 16u8 ==> spec_ymm(sf, k) == spec_words8_to_ymm(st[k as int]),
    decreases 16 - r,
{
    if r == 16 {
        cur
    } else {
        let ru = r as u8;
        let disp = (0xa0 + r * 0x20) as u32;
        let ea = (frame as int + disp as int) as u64;
        lemma_mem_range_readable_subrange(s0, frame, 1392nat, ea, 32);
        lemma_sext_u32_small_eq(disp);
        lemma_cc_vex_bits();
        assert(code[0x242int + (r as int) * 9] == 0xc5u8
            && code[0x242int + (r as int) * 9 + 1] == (if ru >= 8u8 { 0x7eu8 } else { 0xfeu8 })
            && code[0x242int + (r as int) * 9 + 2] == 0x6fu8
            && code[0x242int + (r as int) * 9 + 3] == spec_modrm_byte(2u8, ru, 4u8)
            && code[0x242int + (r as int) * 9 + 4] == 0x24u8
            && code[0x242int + (r as int) * 9 + 5] == (disp & 0xffu32) as u8
            && code[0x242int + (r as int) * 9 + 6] == ((disp >> 8u32) & 0xffu32) as u8
            && code[0x242int + (r as int) * 9 + 7] == ((disp >> 16u32) & 0xffu32) as u8
            && code[0x242int + (r as int) * 9 + 8] == ((disp >> 24u32) & 0xffu32) as u8) by {
            assert(((disp >> 16u32) & 0xffu32) as u8 == 0u8 && ((disp >> 24u32) & 0xffu32) as u8 == 0u8
                && (disp & 0xffu32) as u8 == (disp % 256u32) as u8
                && ((disp >> 8u32) & 0xffu32) as u8 == (disp / 256u32) as u8) by (bit_vector)
                requires disp < 0x1000u32;
            if r == 0 { assert(code[0x242] == 0xc5u8 && code[0x243] == 0xfeu8 && code[0x244] == 0x6fu8 && code[0x245] == 0x84u8 && code[0x246] == 0x24u8 && code[0x247] == 0xa0u8 && code[0x248] == 0x00u8 && code[0x249] == 0u8 && code[0x24a] == 0u8); }
            else if r == 1 { assert(code[0x24b] == 0xc5u8 && code[0x24c] == 0xfeu8 && code[0x24d] == 0x6fu8 && code[0x24e] == 0x8cu8 && code[0x24f] == 0x24u8 && code[0x250] == 0xc0u8 && code[0x251] == 0x00u8 && code[0x252] == 0u8 && code[0x253] == 0u8); }
            else if r == 2 { assert(code[0x254] == 0xc5u8 && code[0x255] == 0xfeu8 && code[0x256] == 0x6fu8 && code[0x257] == 0x94u8 && code[0x258] == 0x24u8 && code[0x259] == 0xe0u8 && code[0x25a] == 0x00u8 && code[0x25b] == 0u8 && code[0x25c] == 0u8); }
            else if r == 3 { assert(code[0x25d] == 0xc5u8 && code[0x25e] == 0xfeu8 && code[0x25f] == 0x6fu8 && code[0x260] == 0x9cu8 && code[0x261] == 0x24u8 && code[0x262] == 0x00u8 && code[0x263] == 0x01u8 && code[0x264] == 0u8 && code[0x265] == 0u8); }
            else if r == 4 { assert(code[0x266] == 0xc5u8 && code[0x267] == 0xfeu8 && code[0x268] == 0x6fu8 && code[0x269] == 0xa4u8 && code[0x26a] == 0x24u8 && code[0x26b] == 0x20u8 && code[0x26c] == 0x01u8 && code[0x26d] == 0u8 && code[0x26e] == 0u8); }
            else if r == 5 { assert(code[0x26f] == 0xc5u8 && code[0x270] == 0xfeu8 && code[0x271] == 0x6fu8 && code[0x272] == 0xacu8 && code[0x273] == 0x24u8 && code[0x274] == 0x40u8 && code[0x275] == 0x01u8 && code[0x276] == 0u8 && code[0x277] == 0u8); }
            else if r == 6 { assert(code[0x278] == 0xc5u8 && code[0x279] == 0xfeu8 && code[0x27a] == 0x6fu8 && code[0x27b] == 0xb4u8 && code[0x27c] == 0x24u8 && code[0x27d] == 0x60u8 && code[0x27e] == 0x01u8 && code[0x27f] == 0u8 && code[0x280] == 0u8); }
            else if r == 7 { assert(code[0x281] == 0xc5u8 && code[0x282] == 0xfeu8 && code[0x283] == 0x6fu8 && code[0x284] == 0xbcu8 && code[0x285] == 0x24u8 && code[0x286] == 0x80u8 && code[0x287] == 0x01u8 && code[0x288] == 0u8 && code[0x289] == 0u8); }
            else if r == 8 { assert(code[0x28a] == 0xc5u8 && code[0x28b] == 0x7eu8 && code[0x28c] == 0x6fu8 && code[0x28d] == 0x84u8 && code[0x28e] == 0x24u8 && code[0x28f] == 0xa0u8 && code[0x290] == 0x01u8 && code[0x291] == 0u8 && code[0x292] == 0u8); }
            else if r == 9 { assert(code[0x293] == 0xc5u8 && code[0x294] == 0x7eu8 && code[0x295] == 0x6fu8 && code[0x296] == 0x8cu8 && code[0x297] == 0x24u8 && code[0x298] == 0xc0u8 && code[0x299] == 0x01u8 && code[0x29a] == 0u8 && code[0x29b] == 0u8); }
            else if r == 10 { assert(code[0x29c] == 0xc5u8 && code[0x29d] == 0x7eu8 && code[0x29e] == 0x6fu8 && code[0x29f] == 0x94u8 && code[0x2a0] == 0x24u8 && code[0x2a1] == 0xe0u8 && code[0x2a2] == 0x01u8 && code[0x2a3] == 0u8 && code[0x2a4] == 0u8); }
            else if r == 11 { assert(code[0x2a5] == 0xc5u8 && code[0x2a6] == 0x7eu8 && code[0x2a7] == 0x6fu8 && code[0x2a8] == 0x9cu8 && code[0x2a9] == 0x24u8 && code[0x2aa] == 0x00u8 && code[0x2ab] == 0x02u8 && code[0x2ac] == 0u8 && code[0x2ad] == 0u8); }
            else if r == 12 { assert(code[0x2ae] == 0xc5u8 && code[0x2af] == 0x7eu8 && code[0x2b0] == 0x6fu8 && code[0x2b1] == 0xa4u8 && code[0x2b2] == 0x24u8 && code[0x2b3] == 0x20u8 && code[0x2b4] == 0x02u8 && code[0x2b5] == 0u8 && code[0x2b6] == 0u8); }
            else if r == 13 { assert(code[0x2b7] == 0xc5u8 && code[0x2b8] == 0x7eu8 && code[0x2b9] == 0x6fu8 && code[0x2ba] == 0xacu8 && code[0x2bb] == 0x24u8 && code[0x2bc] == 0x40u8 && code[0x2bd] == 0x02u8 && code[0x2be] == 0u8 && code[0x2bf] == 0u8); }
            else if r == 14 { assert(code[0x2c0] == 0xc5u8 && code[0x2c1] == 0x7eu8 && code[0x2c2] == 0x6fu8 && code[0x2c3] == 0xb4u8 && code[0x2c4] == 0x24u8 && code[0x2c5] == 0x60u8 && code[0x2c6] == 0x02u8 && code[0x2c7] == 0u8 && code[0x2c8] == 0u8); }
            else { assert(code[0x2c9] == 0xc5u8 && code[0x2ca] == 0x7eu8 && code[0x2cb] == 0x6fu8 && code[0x2cc] == 0xbcu8 && code[0x2cd] == 0x24u8 && code[0x2ce] == 0x80u8 && code[0x2cf] == 0x02u8 && code[0x2d0] == 0u8 && code[0x2d1] == 0u8); }
        };
        assert(frame.wrapping_add(disp as u64) == ea);
        lemma_decode_vex2_vmovdqu_load_rsp(code, 0x242int + (r as int) * 9, cur.rip, true, ru, 2u8, disp);
        let nxt = lemma_step_vmovdqu_load(code, code_base, exts[(idx + r) as int], cur, 9usize, true, ru, REG_RSP, disp as i64, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, r);
        let ld_v = Seq::new(32, |i: int| if i < 32 { cur.mem[(ea as int + i) as u64] } else { 0u8 });
        assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, ru, ld_v)) by {
            assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { cur.mem[(ea as int + i) as u64] } else { 0u8 }) =~= ld_v);
        };
        assert(ld_v =~= spec_words8_to_ymm(st[r as int]));
        lemma_read_write_ymm_same(cur.ymm, ru, spec_words8_to_ymm(st[r as int]));
        assert forall|k: u8| 0 <= k < (r + 1) as u8 implies spec_ymm(nxt, k) == spec_words8_to_ymm(st[k as int]) by {
            if k < r as u8 {
                lemma_read_write_ymm_diff(cur.ymm, ru, k, spec_words8_to_ymm(st[r as int]));
                assert(spec_ymm(cur, k) == spec_words8_to_ymm(st[k as int]));
            } else {
                assert(spec_ymm(nxt, ru) == spec_words8_to_ymm(st[r as int]));
            }
        };
        lemma_cc_loop8_load(code, code_base, exts, idx, s0, nxt, frame, st, r + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_ff(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    st_init: Seq<Seq<u32>>,
    st_fin: Seq<Seq<u32>>,
    r: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= r <= 16,
        st_init.len() == 16 && st_fin.len() == 16,
        forall|k: int| 0 <= k < 16 ==> (#[trigger] st_init[k]).len() == 8,
        forall|k: int| 0 <= k < 16 ==> (#[trigger] st_fin[k]).len() == 8,
        exts.len() >= idx + 32,
        cur.regs == s0.regs && cur.regs.len() == 128 && cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        forall|k: int| 0 <= k < 16 ==>
            spec_mem_bytes(s0.mem, (frame + 0xa0 + k * 0x20) as u64, 32) == spec_words8_to_ymm(#[trigger] st_init[k]),
        forall|k: u8| r as u8 <= k < 16u8 ==> spec_ymm(cur, k) == spec_words8_to_ymm(st_fin[k as int]),
        cur.rip == code_base.wrapping_add((0x5b7int + (r as int) * 18) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (r * 2) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, (frame + 0x360) as u64, 0x200),
        forall|k: int| 0 <= k < r as int ==>
            #[trigger] spec_mem_bytes(cur.mem, (frame + 0x360 + k * 0x20) as u64, 32)
                == spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(st_fin[k][l], st_init[k][l]))),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 32) == Some(sf),
        sf.regs == s0.regs && sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x6d7u64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, (frame + 0x360) as u64, 0x200),
        forall|k: int| 0 <= k < 16 ==>
            #[trigger] spec_mem_bytes(sf.mem, (frame + 0x360 + k * 0x20) as u64, 32)
                == spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(st_fin[k][l], st_init[k][l]))),
    decreases 16 - r,
{
    if r == 16 {
        cur
    } else {
        let ru = r as u8;
        let off = 0x5b7int + (r as int) * 18;
        let sd = (0xa0 + r * 0x20) as u32;
        let dd = (0x360 + r * 0x20) as u32;
        let src_ea = (frame as int + sd as int) as u64;
        let dst_ea = (frame as int + dd as int) as u64;
        lemma_mem_bytes_eq_of_outside(s0.mem, cur.mem, (frame + 0x360) as u64, 0x200, src_ea, 32);
        lemma_mem_range_readable_subrange(cur, frame, 1392nat, src_ea, 32);
        lemma_mem_range_writable_subrange(cur, frame, 1384nat, dst_ea, 32);
        lemma_mem_range_no_sink_subrange(cur, frame, 1384nat, dst_ea, 32);
        lemma_sext_u32_small_eq(sd);
        lemma_sext_u32_small_eq(dd);
        lemma_cc_vex_bits();
        assert(code[off] == 0xc5u8
            && code[off + 1] == ((if ru >= 8u8 { 0x05u8 } else { 0x85u8 }) | ((ru ^ 0x0fu8) << 3u8))
            && code[off + 2] == 0xfeu8
            && code[off + 3] == spec_modrm_byte(2u8, ru, 4u8)
            && code[off + 4] == 0x24u8
            && code[off + 5] == (sd & 0xffu32) as u8
            && code[off + 6] == ((sd >> 8u32) & 0xffu32) as u8
            && code[off + 7] == ((sd >> 16u32) & 0xffu32) as u8
            && code[off + 8] == ((sd >> 24u32) & 0xffu32) as u8
            && code[off + 9] == 0xc5u8
            && code[off + 10] == (if ru >= 8u8 { 0x7eu8 } else { 0xfeu8 })
            && code[off + 11] == 0x7fu8
            && code[off + 12] == spec_modrm_byte(2u8, ru, 4u8)
            && code[off + 13] == 0x24u8
            && code[off + 14] == (dd & 0xffu32) as u8
            && code[off + 15] == ((dd >> 8u32) & 0xffu32) as u8
            && code[off + 16] == ((dd >> 16u32) & 0xffu32) as u8
            && code[off + 17] == ((dd >> 24u32) & 0xffu32) as u8) by {
            assert(((sd >> 16u32) & 0xffu32) as u8 == 0u8 && ((sd >> 24u32) & 0xffu32) as u8 == 0u8
                && ((dd >> 16u32) & 0xffu32) as u8 == 0u8 && ((dd >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
                requires sd < 0x1000u32, dd < 0x1000u32;
            if ru < 8u8 {
                assert((0x85u8 | ((ru ^ 0x0fu8) << 3u8)) == (0xfdu8 - (ru * 8u8))) by (bit_vector) requires ru < 8u8;
            } else {
                assert((0x05u8 | ((ru ^ 0x0fu8) << 3u8)) == (0x3du8 - ((ru - 8u8) * 8u8))) by (bit_vector) requires 8u8 <= ru < 16u8;
            }
            assert((sd & 0xffu32) as u8 == (sd % 256u32) as u8
                && ((sd >> 8u32) & 0xffu32) as u8 == (sd / 256u32) as u8
                && (dd & 0xffu32) as u8 == (dd % 256u32) as u8
                && ((dd >> 8u32) & 0xffu32) as u8 == (dd / 256u32) as u8) by (bit_vector)
                requires sd < 0x1000u32, dd < 0x1000u32;
            if r == 0 { assert(code[0x5b7] == 0xc5u8 && code[0x5b8] == 0xfdu8 && code[0x5b9] == 0xfeu8 && code[0x5ba] == 0x84u8 && code[0x5bb] == 0x24u8 && code[0x5bc] == 0xa0u8 && code[0x5bd] == 0x00u8 && code[0x5be] == 0u8 && code[0x5bf] == 0u8 && code[0x5c0] == 0xc5u8 && code[0x5c1] == 0xfeu8 && code[0x5c2] == 0x7fu8 && code[0x5c3] == 0x84u8 && code[0x5c4] == 0x24u8 && code[0x5c5] == 0x60u8 && code[0x5c6] == 0x03u8 && code[0x5c7] == 0u8 && code[0x5c8] == 0u8); }
            else if r == 1 { assert(code[0x5c9] == 0xc5u8 && code[0x5ca] == 0xf5u8 && code[0x5cb] == 0xfeu8 && code[0x5cc] == 0x8cu8 && code[0x5cd] == 0x24u8 && code[0x5ce] == 0xc0u8 && code[0x5cf] == 0x00u8 && code[0x5d0] == 0u8 && code[0x5d1] == 0u8 && code[0x5d2] == 0xc5u8 && code[0x5d3] == 0xfeu8 && code[0x5d4] == 0x7fu8 && code[0x5d5] == 0x8cu8 && code[0x5d6] == 0x24u8 && code[0x5d7] == 0x80u8 && code[0x5d8] == 0x03u8 && code[0x5d9] == 0u8 && code[0x5da] == 0u8); }
            else if r == 2 { assert(code[0x5db] == 0xc5u8 && code[0x5dc] == 0xedu8 && code[0x5dd] == 0xfeu8 && code[0x5de] == 0x94u8 && code[0x5df] == 0x24u8 && code[0x5e0] == 0xe0u8 && code[0x5e1] == 0x00u8 && code[0x5e2] == 0u8 && code[0x5e3] == 0u8 && code[0x5e4] == 0xc5u8 && code[0x5e5] == 0xfeu8 && code[0x5e6] == 0x7fu8 && code[0x5e7] == 0x94u8 && code[0x5e8] == 0x24u8 && code[0x5e9] == 0xa0u8 && code[0x5ea] == 0x03u8 && code[0x5eb] == 0u8 && code[0x5ec] == 0u8); }
            else if r == 3 { assert(code[0x5ed] == 0xc5u8 && code[0x5ee] == 0xe5u8 && code[0x5ef] == 0xfeu8 && code[0x5f0] == 0x9cu8 && code[0x5f1] == 0x24u8 && code[0x5f2] == 0x00u8 && code[0x5f3] == 0x01u8 && code[0x5f4] == 0u8 && code[0x5f5] == 0u8 && code[0x5f6] == 0xc5u8 && code[0x5f7] == 0xfeu8 && code[0x5f8] == 0x7fu8 && code[0x5f9] == 0x9cu8 && code[0x5fa] == 0x24u8 && code[0x5fb] == 0xc0u8 && code[0x5fc] == 0x03u8 && code[0x5fd] == 0u8 && code[0x5fe] == 0u8); }
            else if r == 4 { assert(code[0x5ff] == 0xc5u8 && code[0x600] == 0xddu8 && code[0x601] == 0xfeu8 && code[0x602] == 0xa4u8 && code[0x603] == 0x24u8 && code[0x604] == 0x20u8 && code[0x605] == 0x01u8 && code[0x606] == 0u8 && code[0x607] == 0u8 && code[0x608] == 0xc5u8 && code[0x609] == 0xfeu8 && code[0x60a] == 0x7fu8 && code[0x60b] == 0xa4u8 && code[0x60c] == 0x24u8 && code[0x60d] == 0xe0u8 && code[0x60e] == 0x03u8 && code[0x60f] == 0u8 && code[0x610] == 0u8); }
            else if r == 5 { assert(code[0x611] == 0xc5u8 && code[0x612] == 0xd5u8 && code[0x613] == 0xfeu8 && code[0x614] == 0xacu8 && code[0x615] == 0x24u8 && code[0x616] == 0x40u8 && code[0x617] == 0x01u8 && code[0x618] == 0u8 && code[0x619] == 0u8 && code[0x61a] == 0xc5u8 && code[0x61b] == 0xfeu8 && code[0x61c] == 0x7fu8 && code[0x61d] == 0xacu8 && code[0x61e] == 0x24u8 && code[0x61f] == 0x00u8 && code[0x620] == 0x04u8 && code[0x621] == 0u8 && code[0x622] == 0u8); }
            else if r == 6 { assert(code[0x623] == 0xc5u8 && code[0x624] == 0xcdu8 && code[0x625] == 0xfeu8 && code[0x626] == 0xb4u8 && code[0x627] == 0x24u8 && code[0x628] == 0x60u8 && code[0x629] == 0x01u8 && code[0x62a] == 0u8 && code[0x62b] == 0u8 && code[0x62c] == 0xc5u8 && code[0x62d] == 0xfeu8 && code[0x62e] == 0x7fu8 && code[0x62f] == 0xb4u8 && code[0x630] == 0x24u8 && code[0x631] == 0x20u8 && code[0x632] == 0x04u8 && code[0x633] == 0u8 && code[0x634] == 0u8); }
            else if r == 7 { assert(code[0x635] == 0xc5u8 && code[0x636] == 0xc5u8 && code[0x637] == 0xfeu8 && code[0x638] == 0xbcu8 && code[0x639] == 0x24u8 && code[0x63a] == 0x80u8 && code[0x63b] == 0x01u8 && code[0x63c] == 0u8 && code[0x63d] == 0u8 && code[0x63e] == 0xc5u8 && code[0x63f] == 0xfeu8 && code[0x640] == 0x7fu8 && code[0x641] == 0xbcu8 && code[0x642] == 0x24u8 && code[0x643] == 0x40u8 && code[0x644] == 0x04u8 && code[0x645] == 0u8 && code[0x646] == 0u8); }
            else if r == 8 { assert(code[0x647] == 0xc5u8 && code[0x648] == 0x3du8 && code[0x649] == 0xfeu8 && code[0x64a] == 0x84u8 && code[0x64b] == 0x24u8 && code[0x64c] == 0xa0u8 && code[0x64d] == 0x01u8 && code[0x64e] == 0u8 && code[0x64f] == 0u8 && code[0x650] == 0xc5u8 && code[0x651] == 0x7eu8 && code[0x652] == 0x7fu8 && code[0x653] == 0x84u8 && code[0x654] == 0x24u8 && code[0x655] == 0x60u8 && code[0x656] == 0x04u8 && code[0x657] == 0u8 && code[0x658] == 0u8); }
            else if r == 9 { assert(code[0x659] == 0xc5u8 && code[0x65a] == 0x35u8 && code[0x65b] == 0xfeu8 && code[0x65c] == 0x8cu8 && code[0x65d] == 0x24u8 && code[0x65e] == 0xc0u8 && code[0x65f] == 0x01u8 && code[0x660] == 0u8 && code[0x661] == 0u8 && code[0x662] == 0xc5u8 && code[0x663] == 0x7eu8 && code[0x664] == 0x7fu8 && code[0x665] == 0x8cu8 && code[0x666] == 0x24u8 && code[0x667] == 0x80u8 && code[0x668] == 0x04u8 && code[0x669] == 0u8 && code[0x66a] == 0u8); }
            else if r == 10 { assert(code[0x66b] == 0xc5u8 && code[0x66c] == 0x2du8 && code[0x66d] == 0xfeu8 && code[0x66e] == 0x94u8 && code[0x66f] == 0x24u8 && code[0x670] == 0xe0u8 && code[0x671] == 0x01u8 && code[0x672] == 0u8 && code[0x673] == 0u8 && code[0x674] == 0xc5u8 && code[0x675] == 0x7eu8 && code[0x676] == 0x7fu8 && code[0x677] == 0x94u8 && code[0x678] == 0x24u8 && code[0x679] == 0xa0u8 && code[0x67a] == 0x04u8 && code[0x67b] == 0u8 && code[0x67c] == 0u8); }
            else if r == 11 { assert(code[0x67d] == 0xc5u8 && code[0x67e] == 0x25u8 && code[0x67f] == 0xfeu8 && code[0x680] == 0x9cu8 && code[0x681] == 0x24u8 && code[0x682] == 0x00u8 && code[0x683] == 0x02u8 && code[0x684] == 0u8 && code[0x685] == 0u8 && code[0x686] == 0xc5u8 && code[0x687] == 0x7eu8 && code[0x688] == 0x7fu8 && code[0x689] == 0x9cu8 && code[0x68a] == 0x24u8 && code[0x68b] == 0xc0u8 && code[0x68c] == 0x04u8 && code[0x68d] == 0u8 && code[0x68e] == 0u8); }
            else if r == 12 { assert(code[0x68f] == 0xc5u8 && code[0x690] == 0x1du8 && code[0x691] == 0xfeu8 && code[0x692] == 0xa4u8 && code[0x693] == 0x24u8 && code[0x694] == 0x20u8 && code[0x695] == 0x02u8 && code[0x696] == 0u8 && code[0x697] == 0u8 && code[0x698] == 0xc5u8 && code[0x699] == 0x7eu8 && code[0x69a] == 0x7fu8 && code[0x69b] == 0xa4u8 && code[0x69c] == 0x24u8 && code[0x69d] == 0xe0u8 && code[0x69e] == 0x04u8 && code[0x69f] == 0u8 && code[0x6a0] == 0u8); }
            else if r == 13 { assert(code[0x6a1] == 0xc5u8 && code[0x6a2] == 0x15u8 && code[0x6a3] == 0xfeu8 && code[0x6a4] == 0xacu8 && code[0x6a5] == 0x24u8 && code[0x6a6] == 0x40u8 && code[0x6a7] == 0x02u8 && code[0x6a8] == 0u8 && code[0x6a9] == 0u8 && code[0x6aa] == 0xc5u8 && code[0x6ab] == 0x7eu8 && code[0x6ac] == 0x7fu8 && code[0x6ad] == 0xacu8 && code[0x6ae] == 0x24u8 && code[0x6af] == 0x00u8 && code[0x6b0] == 0x05u8 && code[0x6b1] == 0u8 && code[0x6b2] == 0u8); }
            else if r == 14 { assert(code[0x6b3] == 0xc5u8 && code[0x6b4] == 0x0du8 && code[0x6b5] == 0xfeu8 && code[0x6b6] == 0xb4u8 && code[0x6b7] == 0x24u8 && code[0x6b8] == 0x60u8 && code[0x6b9] == 0x02u8 && code[0x6ba] == 0u8 && code[0x6bb] == 0u8 && code[0x6bc] == 0xc5u8 && code[0x6bd] == 0x7eu8 && code[0x6be] == 0x7fu8 && code[0x6bf] == 0xb4u8 && code[0x6c0] == 0x24u8 && code[0x6c1] == 0x20u8 && code[0x6c2] == 0x05u8 && code[0x6c3] == 0u8 && code[0x6c4] == 0u8); }
            else { assert(code[0x6c5] == 0xc5u8 && code[0x6c6] == 0x05u8 && code[0x6c7] == 0xfeu8 && code[0x6c8] == 0xbcu8 && code[0x6c9] == 0x24u8 && code[0x6ca] == 0x80u8 && code[0x6cb] == 0x02u8 && code[0x6cc] == 0u8 && code[0x6cd] == 0u8 && code[0x6ce] == 0xc5u8 && code[0x6cf] == 0x7eu8 && code[0x6d0] == 0x7fu8 && code[0x6d1] == 0xbcu8 && code[0x6d2] == 0x24u8 && code[0x6d3] == 0x40u8 && code[0x6d4] == 0x05u8 && code[0x6d5] == 0u8 && code[0x6d6] == 0u8); }
        };
        assert(frame.wrapping_add(sd as u64) == src_ea && frame.wrapping_add(dd as u64) == dst_ea);
        lemma_decode_vex2_bin_rm_rsp_any(code, off, cur.rip, 0xfeu8, SimdAluOp::Vpaddd, true, ru, ru, 2u8, sd);
        let n1 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + r * 2) as int], cur, 9usize, SimdAluOp::Vpaddd, true, ru, ru, REG_RSP, sd as i64, src_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, n1, (r * 2) as nat);
        let src_v = Seq::new(32, |i: int| if i < 32 { cur.mem[(src_ea as int + i) as u64] } else { 0u8 });
        assert(src_v =~= spec_mem_bytes(cur.mem, src_ea, 32));
        assert(spec_mem_bytes(cur.mem, src_ea, 32) == spec_words8_to_ymm(st_init[r as int]));
        assert(spec_ymm(cur, ru) == spec_words8_to_ymm(st_fin[r as int]));
        lemma_vpaddd_8(st_fin[r as int], st_init[r as int]);
        let n1_v = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(cur, ru), src_v), true);
        assert(n1.ymm == spec_write_ymm_concrete(cur.ymm, ru, n1_v)) by {
            assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { cur.mem[(src_ea as int + i) as u64] } else { 0u8 }) =~= src_v);
        };
        lemma_read_write_ymm_same(cur.ymm, ru, n1_v);
        assert(spec_ymm(n1, ru) =~= spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(st_fin[r as int][l], st_init[r as int][l]))));
        lemma_decode_vex2_vmovdqu_store_rsp(code, off + 9, n1.rip, true, ru, 2u8, dd);
        let n2 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + r * 2 + 1) as int], n1, 9usize, true, REG_RSP, dd as i64, ru, dst_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, n1, n2, (r * 2 + 1) as nat);
        lemma_mem_eq_outside_mono(n1.mem, n2.mem, dst_ea, 32, (frame + 0x360) as u64, 0x200);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, n2.mem, (frame + 0x360) as u64, 0x200);
        assert forall|k: int| 0 <= k < (r + 1) as int implies
            #[trigger] spec_mem_bytes(n2.mem, (frame + 0x360 + k * 0x20) as u64, 32)
                == spec_words8_to_ymm(Seq::new(8, |l: int| spec_u32_add(st_fin[k][l], st_init[k][l]))) by {
            if k < r as int {
                lemma_mem_bytes_eq_of_outside(cur.mem, n2.mem, dst_ea, 32, (frame + 0x360 + k * 0x20) as u64, 32);
            } else {
                assert(spec_mem_bytes(n2.mem, dst_ea, 32) =~= spec_ymm(n1, ru));
            }
        };
        assert forall|k: u8| (r + 1) as u8 <= k < 16u8 implies spec_ymm(n2, k) == spec_words8_to_ymm(st_fin[k as int]) by {
            assert(spec_ymm(n2, k) == spec_ymm(n1, k));
            lemma_read_write_ymm_diff(cur.ymm, ru, k, n1_v);
            assert(spec_ymm(cur, k) == spec_words8_to_ymm(st_fin[k as int]));
        };
        lemma_cc_loop8_ff(code, code_base, exts, idx, s0, n2, frame, st_init, st_fin, r + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_vpunpck_stage1(
    y0: Seq<u8>,
    y1: Seq<u8>,
    w0: Seq<u32>,
    w1: Seq<u32>,
)
    requires
        w0.len() == 8 && w1.len() == 8,
        y0 == spec_words8_to_ymm(w0),
        y1 == spec_words8_to_ymm(w1),
    ensures
        spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y0, y1) == spec_words8_to_ymm(seq![w0[0], w1[0], w0[1], w1[1], w0[4], w1[4], w0[5], w1[5]]),
        spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y0, y1) == spec_words8_to_ymm(seq![w0[2], w1[2], w0[3], w1[3], w0[6], w1[6], w0[7], w1[7]]),
{
    let t0 = spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y0, y1);
    let t1 = spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y0, y1);
    assert(t0 =~= spec_words8_to_ymm(seq![w0[0], w1[0], w0[1], w1[1], w0[4], w1[4], w0[5], w1[5]])) by {
        assert forall|i: int| 0 <= i < 32 implies t0[i] == spec_words8_to_ymm(seq![w0[0], w1[0], w0[1], w1[1], w0[4], w1[4], w0[5], w1[5]])[i] by {
            let lane = (i / 16) * 16; let lo = i % 16; let bi = i % 4;
            if lo < 4 { assert(t0[i] == y0[lane + bi]); }
            else if lo < 8 { assert(t0[i] == y1[lane + bi]); }
            else if lo < 12 { assert(t0[i] == y0[lane + 4 + bi]); }
            else { assert(t0[i] == y1[lane + 4 + bi]); }
        };
    };
    assert(t1 =~= spec_words8_to_ymm(seq![w0[2], w1[2], w0[3], w1[3], w0[6], w1[6], w0[7], w1[7]])) by {
        assert forall|i: int| 0 <= i < 32 implies t1[i] == spec_words8_to_ymm(seq![w0[2], w1[2], w0[3], w1[3], w0[6], w1[6], w0[7], w1[7]])[i] by {
            let lane = (i / 16) * 16; let lo = i % 16; let bi = i % 4;
            if lo < 4 { assert(t1[i] == y0[lane + 8 + bi]); }
            else if lo < 8 { assert(t1[i] == y1[lane + 8 + bi]); }
            else if lo < 12 { assert(t1[i] == y0[lane + 12 + bi]); }
            else { assert(t1[i] == y1[lane + 12 + bi]); }
        };
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_vpunpck_stage2(
    a: Seq<u8>,
    b: Seq<u8>,
    va: Seq<u32>,
    vb: Seq<u32>,
)
    requires
        va.len() == 8 && vb.len() == 8,
        a == spec_words8_to_ymm(va),
        b == spec_words8_to_ymm(vb),
    ensures
        spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, a, b) == spec_words8_to_ymm(seq![va[0], va[1], vb[0], vb[1], va[4], va[5], vb[4], vb[5]]),
        spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, a, b) == spec_words8_to_ymm(seq![va[2], va[3], vb[2], vb[3], va[6], va[7], vb[6], vb[7]]),
{
    let lo_r = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, a, b);
    let hi_r = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, a, b);
    assert(lo_r =~= spec_words8_to_ymm(seq![va[0], va[1], vb[0], vb[1], va[4], va[5], vb[4], vb[5]])) by {
        assert forall|i: int| 0 <= i < 32 implies lo_r[i] == spec_words8_to_ymm(seq![va[0], va[1], vb[0], vb[1], va[4], va[5], vb[4], vb[5]])[i] by {
            let lane = (i / 16) * 16; let lo = i % 16;
            if lo < 8 { assert(lo_r[i] == a[lane + lo]); } else { assert(lo_r[i] == b[lane + lo - 8]); }
        };
    };
    assert(hi_r =~= spec_words8_to_ymm(seq![va[2], va[3], vb[2], vb[3], va[6], va[7], vb[6], vb[7]])) by {
        assert forall|i: int| 0 <= i < 32 implies hi_r[i] == spec_words8_to_ymm(seq![va[2], va[3], vb[2], vb[3], va[6], va[7], vb[6], vb[7]])[i] by {
            let lane = (i / 16) * 16; let lo = i % 16;
            if lo < 8 { assert(hi_r[i] == a[lane + 8 + lo]); } else { assert(hi_r[i] == b[lane + lo]); }
        };
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_vpunpck_transpose_4(
    y0: Seq<u8>,
    y1: Seq<u8>,
    y2: Seq<u8>,
    y3: Seq<u8>,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
)
    requires
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        y0 == spec_words8_to_ymm(w0),
        y1 == spec_words8_to_ymm(w1),
        y2 == spec_words8_to_ymm(w2),
        y3 == spec_words8_to_ymm(w3),
    ensures
        ({
            let t0 = spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y0, y1);
            let t1 = spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y0, y1);
            let t2 = spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y2, y3);
            let t3 = spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y2, y3);
            let c0 = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, t0, t2);
            let c1 = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, t0, t2);
            let c2 = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, t1, t3);
            let c3 = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, t1, t3);
            c0 == spec_words8_to_ymm(seq![w0[0], w1[0], w2[0], w3[0], w0[4], w1[4], w2[4], w3[4]])
                && c1 == spec_words8_to_ymm(seq![w0[1], w1[1], w2[1], w3[1], w0[5], w1[5], w2[5], w3[5]])
                && c2 == spec_words8_to_ymm(seq![w0[2], w1[2], w2[2], w3[2], w0[6], w1[6], w2[6], w3[6]])
                && c3 == spec_words8_to_ymm(seq![w0[3], w1[3], w2[3], w3[3], w0[7], w1[7], w2[7], w3[7]])
        }),
{
    lemma_cc_vpunpck_stage1(y0, y1, w0, w1);
    lemma_cc_vpunpck_stage1(y2, y3, w2, w3);
    lemma_cc_vpunpck_stage2(
        spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y0, y1),
        spec_eval_simd_bin(SimdAluOp::Vpunpckldq, y2, y3),
        seq![w0[0], w1[0], w0[1], w1[1], w0[4], w1[4], w0[5], w1[5]],
        seq![w2[0], w3[0], w2[1], w3[1], w2[4], w3[4], w2[5], w3[5]],
    );
    lemma_cc_vpunpck_stage2(
        spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y0, y1),
        spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, y2, y3),
        seq![w0[2], w1[2], w0[3], w1[3], w0[6], w1[6], w0[7], w1[7]],
        seq![w2[2], w3[2], w2[3], w3[3], w2[6], w3[6], w2[7], w3[7]],
    );
}

proof fn lemma_cc_transpose_col_hd_bytes(row: int, col: int)
    requires
        0 <= row < 4 && 0 <= col < 4,
    ensures
        ({
            let ld = (row * 0x10 + col * 0x40) as u32;
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            (ld & 0xffu32) as u8 == (ld % 256u32) as u8
                && ((ld >> 8u32) & 0xffu32) as u8 == 0u8
                && ((ld >> 16u32) & 0xffu32) as u8 == 0u8
                && ((ld >> 24u32) & 0xffu32) as u8 == 0u8
                && (hd & 0xffu32) as u8 == (hd % 256u32) as u8
                && ((hd >> 8u32) & 0xffu32) as u8 == 1u8
                && ((hd >> 16u32) & 0xffu32) as u8 == 0u8
                && ((hd >> 24u32) & 0xffu32) as u8 == 0u8
        }),
{
    let ld = (row * 0x10 + col * 0x40) as u32;
    let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
    assert((ld & 0xffu32) as u8 == (ld % 256u32) as u8
        && ((ld >> 8u32) & 0xffu32) as u8 == 0u8
        && ((ld >> 16u32) & 0xffu32) as u8 == 0u8
        && ((ld >> 24u32) & 0xffu32) as u8 == 0u8
        && (hd & 0xffu32) as u8 == (hd % 256u32) as u8
        && ((hd >> 8u32) & 0xffu32) as u8 == 1u8
        && ((hd >> 16u32) & 0xffu32) as u8 == 0u8
        && ((hd >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
        requires ld < 0x100u32, 0x100u32 <= hd < 0x200u32;
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_load4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    row: int,
    frame: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (l3: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4,
        off == (if row == 0 { 0x6d7int } else if row == 1 { 0x7b5int } else if row == 2 { 0x895int } else { 0x975int }),
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 4,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_bytes(s0.mem, (frame + 0x360 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w0),
        spec_mem_bytes(s0.mem, (frame + 0x380 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w1),
        spec_mem_bytes(s0.mem, (frame + 0x3a0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w2),
        spec_mem_bytes(s0.mem, (frame + 0x3c0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w3),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(l3),
        l3.regs == s0.regs && l3.mem == s0.mem && l3.ymm.len() == 512,
        l3.rip == code_base.wrapping_add((off + 36) as u64),
        spec_perms_eq(s0, l3),
        spec_ymm(l3, 0u8) == spec_words8_to_ymm(w0),
        spec_ymm(l3, 1u8) == spec_words8_to_ymm(w1),
        spec_ymm(l3, 2u8) == spec_words8_to_ymm(w2),
        spec_ymm(l3, 3u8) == spec_words8_to_ymm(w3),
{
    lemma_cc_vex_bits();
    if row == 0 {
        assert(
            code[0x6d7] == 0xc5u8 && code[0x6d8] == 0xfeu8 && code[0x6d9] == 0x6fu8 && code[0x6da] == 0x84u8 && code[0x6db] == 0x24u8 && code[0x6dc] == 0x60u8 && code[0x6dd] == 0x03u8 && code[0x6de] == 0x00u8 && code[0x6df] == 0x00u8 && code[0x6e0] == 0xc5u8 && code[0x6e1] == 0xfeu8 && code[0x6e2] == 0x6fu8
            && code[0x6e3] == 0x8cu8 && code[0x6e4] == 0x24u8 && code[0x6e5] == 0x80u8 && code[0x6e6] == 0x03u8 && code[0x6e7] == 0x00u8 && code[0x6e8] == 0x00u8 && code[0x6e9] == 0xc5u8 && code[0x6ea] == 0xfeu8 && code[0x6eb] == 0x6fu8 && code[0x6ec] == 0x94u8 && code[0x6ed] == 0x24u8 && code[0x6ee] == 0xa0u8
            && code[0x6ef] == 0x03u8 && code[0x6f0] == 0x00u8 && code[0x6f1] == 0x00u8 && code[0x6f2] == 0xc5u8 && code[0x6f3] == 0xfeu8 && code[0x6f4] == 0x6fu8 && code[0x6f5] == 0x9cu8 && code[0x6f6] == 0x24u8 && code[0x6f7] == 0xc0u8 && code[0x6f8] == 0x03u8 && code[0x6f9] == 0x00u8 && code[0x6fa] == 0x00u8
        );
    } else if row == 1 {
        assert(
            code[0x7b5] == 0xc5u8 && code[0x7b6] == 0xfeu8 && code[0x7b7] == 0x6fu8 && code[0x7b8] == 0x84u8 && code[0x7b9] == 0x24u8 && code[0x7ba] == 0xe0u8 && code[0x7bb] == 0x03u8 && code[0x7bc] == 0x00u8 && code[0x7bd] == 0x00u8 && code[0x7be] == 0xc5u8 && code[0x7bf] == 0xfeu8 && code[0x7c0] == 0x6fu8
            && code[0x7c1] == 0x8cu8 && code[0x7c2] == 0x24u8 && code[0x7c3] == 0x00u8 && code[0x7c4] == 0x04u8 && code[0x7c5] == 0x00u8 && code[0x7c6] == 0x00u8 && code[0x7c7] == 0xc5u8 && code[0x7c8] == 0xfeu8 && code[0x7c9] == 0x6fu8 && code[0x7ca] == 0x94u8 && code[0x7cb] == 0x24u8 && code[0x7cc] == 0x20u8
            && code[0x7cd] == 0x04u8 && code[0x7ce] == 0x00u8 && code[0x7cf] == 0x00u8 && code[0x7d0] == 0xc5u8 && code[0x7d1] == 0xfeu8 && code[0x7d2] == 0x6fu8 && code[0x7d3] == 0x9cu8 && code[0x7d4] == 0x24u8 && code[0x7d5] == 0x40u8 && code[0x7d6] == 0x04u8 && code[0x7d7] == 0x00u8 && code[0x7d8] == 0x00u8
        );
    } else if row == 2 {
        assert(
            code[0x895] == 0xc5u8 && code[0x896] == 0xfeu8 && code[0x897] == 0x6fu8 && code[0x898] == 0x84u8 && code[0x899] == 0x24u8 && code[0x89a] == 0x60u8 && code[0x89b] == 0x04u8 && code[0x89c] == 0x00u8 && code[0x89d] == 0x00u8 && code[0x89e] == 0xc5u8 && code[0x89f] == 0xfeu8 && code[0x8a0] == 0x6fu8
            && code[0x8a1] == 0x8cu8 && code[0x8a2] == 0x24u8 && code[0x8a3] == 0x80u8 && code[0x8a4] == 0x04u8 && code[0x8a5] == 0x00u8 && code[0x8a6] == 0x00u8 && code[0x8a7] == 0xc5u8 && code[0x8a8] == 0xfeu8 && code[0x8a9] == 0x6fu8 && code[0x8aa] == 0x94u8 && code[0x8ab] == 0x24u8 && code[0x8ac] == 0xa0u8
            && code[0x8ad] == 0x04u8 && code[0x8ae] == 0x00u8 && code[0x8af] == 0x00u8 && code[0x8b0] == 0xc5u8 && code[0x8b1] == 0xfeu8 && code[0x8b2] == 0x6fu8 && code[0x8b3] == 0x9cu8 && code[0x8b4] == 0x24u8 && code[0x8b5] == 0xc0u8 && code[0x8b6] == 0x04u8 && code[0x8b7] == 0x00u8 && code[0x8b8] == 0x00u8
        );
    } else {
        assert(
            code[0x975] == 0xc5u8 && code[0x976] == 0xfeu8 && code[0x977] == 0x6fu8 && code[0x978] == 0x84u8 && code[0x979] == 0x24u8 && code[0x97a] == 0xe0u8 && code[0x97b] == 0x04u8 && code[0x97c] == 0x00u8 && code[0x97d] == 0x00u8 && code[0x97e] == 0xc5u8 && code[0x97f] == 0xfeu8 && code[0x980] == 0x6fu8
            && code[0x981] == 0x8cu8 && code[0x982] == 0x24u8 && code[0x983] == 0x00u8 && code[0x984] == 0x05u8 && code[0x985] == 0x00u8 && code[0x986] == 0x00u8 && code[0x987] == 0xc5u8 && code[0x988] == 0xfeu8 && code[0x989] == 0x6fu8 && code[0x98a] == 0x94u8 && code[0x98b] == 0x24u8 && code[0x98c] == 0x20u8
            && code[0x98d] == 0x05u8 && code[0x98e] == 0x00u8 && code[0x98f] == 0x00u8 && code[0x990] == 0xc5u8 && code[0x991] == 0xfeu8 && code[0x992] == 0x6fu8 && code[0x993] == 0x9cu8 && code[0x994] == 0x24u8 && code[0x995] == 0x40u8 && code[0x996] == 0x05u8 && code[0x997] == 0x00u8 && code[0x998] == 0x00u8
        );
    }
    let bd = (0x360 + row * 0x80) as u32;
    let bd1: u32 = bd.wrapping_add(0x20u32);
    let bd2: u32 = bd.wrapping_add(0x40u32);
    let bd3: u32 = bd.wrapping_add(0x60u32);
    assert((bd & 0xffu32) as u8 == (bd % 256u32) as u8
        && ((bd >> 8u32) & 0xffu32) as u8 == (bd / 256u32) as u8
        && ((bd >> 16u32) & 0xffu32) as u8 == 0u8 && ((bd >> 24u32) & 0xffu32) as u8 == 0u8
        && (bd1 & 0xffu32) as u8 == (bd1 % 256u32) as u8
        && ((bd1 >> 8u32) & 0xffu32) as u8 == (bd1 / 256u32) as u8
        && ((bd1 >> 16u32) & 0xffu32) as u8 == 0u8 && ((bd1 >> 24u32) & 0xffu32) as u8 == 0u8
        && (bd2 & 0xffu32) as u8 == (bd2 % 256u32) as u8
        && ((bd2 >> 8u32) & 0xffu32) as u8 == (bd2 / 256u32) as u8
        && ((bd2 >> 16u32) & 0xffu32) as u8 == 0u8 && ((bd2 >> 24u32) & 0xffu32) as u8 == 0u8
        && (bd3 & 0xffu32) as u8 == (bd3 % 256u32) as u8
        && ((bd3 >> 8u32) & 0xffu32) as u8 == (bd3 / 256u32) as u8
        && ((bd3 >> 16u32) & 0xffu32) as u8 == 0u8 && ((bd3 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
        requires bd <= 0x500u32, bd1 <= 0x520u32, bd2 <= 0x540u32, bd3 <= 0x560u32;
    lemma_sext_u32_small_eq(bd);
    lemma_sext_u32_small_eq((bd + 0x20) as u32);
    lemma_sext_u32_small_eq((bd + 0x40) as u32);
    lemma_sext_u32_small_eq((bd + 0x60) as u32);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, (frame + bd as int) as u64, 32);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, (frame + bd as int + 0x20) as u64, 32);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, (frame + bd as int + 0x40) as u64, 32);
    lemma_mem_range_readable_subrange(s0, frame, 1392nat, (frame + bd as int + 0x60) as u64, 32);
    lemma_decode_vex2_vmovdqu_load_rsp(code, off, s0.rip, true, 0u8, 2u8, bd);
    let l0 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 9usize, true, 0u8, REG_RSP, bd as i64, (frame + bd as int) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, l0, 0);
    let l0_v = Seq::new(32, |i: int| if i < 32 { s0.mem[((frame + bd as int) as u64 as int + i) as u64] } else { 0u8 });
    assert(l0.ymm == spec_write_ymm_concrete(s0.ymm, 0u8, l0_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { s0.mem[((frame + bd as int) as u64 as int + i) as u64] } else { 0u8 }) =~= l0_v);
    };
    lemma_decode_vex2_vmovdqu_load_rsp(code, off + 9, l0.rip, true, 1u8, 2u8, (bd + 0x20) as u32);
    let l1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], l0, 9usize, true, 1u8, REG_RSP, (bd + 0x20) as i64, (frame + bd as int + 0x20) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l0, l1, 1);
    let l1_v = Seq::new(32, |i: int| if i < 32 { l0.mem[((frame + bd as int + 0x20) as u64 as int + i) as u64] } else { 0u8 });
    assert(l1.ymm == spec_write_ymm_concrete(l0.ymm, 1u8, l1_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { l0.mem[((frame + bd as int + 0x20) as u64 as int + i) as u64] } else { 0u8 }) =~= l1_v);
    };
    lemma_decode_vex2_vmovdqu_load_rsp(code, off + 18, l1.rip, true, 2u8, 2u8, (bd + 0x40) as u32);
    let l2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], l1, 9usize, true, 2u8, REG_RSP, (bd + 0x40) as i64, (frame + bd as int + 0x40) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l1, l2, 2);
    let l2_v = Seq::new(32, |i: int| if i < 32 { l1.mem[((frame + bd as int + 0x40) as u64 as int + i) as u64] } else { 0u8 });
    assert(l2.ymm == spec_write_ymm_concrete(l1.ymm, 2u8, l2_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { l1.mem[((frame + bd as int + 0x40) as u64 as int + i) as u64] } else { 0u8 }) =~= l2_v);
    };
    lemma_decode_vex2_vmovdqu_load_rsp(code, off + 27, l2.rip, true, 3u8, 2u8, (bd + 0x60) as u32);
    let l3 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 3) as int], l2, 9usize, true, 3u8, REG_RSP, (bd + 0x60) as i64, (frame + bd as int + 0x60) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l2, l3, 3);
    let l3_v = Seq::new(32, |i: int| if i < 32 { l2.mem[((frame + bd as int + 0x60) as u64 as int + i) as u64] } else { 0u8 });
    assert(l3.ymm == spec_write_ymm_concrete(l2.ymm, 3u8, l3_v)) by {
        assert(Seq::new(32, |i: int| if i < (if true { 32int } else { 16int }) { l2.mem[((frame + bd as int + 0x60) as u64 as int + i) as u64] } else { 0u8 }) =~= l3_v);
    };
    assert(spec_ymm(l3, 0u8) =~= spec_words8_to_ymm(w0)) by {
        lemma_read_write_ymm_same(s0.ymm, 0u8, l0_v);
        lemma_read_write_ymm_diff(l0.ymm, 1u8, 0u8, l1_v);
        lemma_read_write_ymm_diff(l1.ymm, 2u8, 0u8, l2_v);
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 0u8, l3_v);
    };
    assert(spec_ymm(l3, 1u8) =~= spec_words8_to_ymm(w1)) by {
        lemma_read_write_ymm_same(l0.ymm, 1u8, l1_v);
        lemma_read_write_ymm_diff(l1.ymm, 2u8, 1u8, l2_v);
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 1u8, l3_v);
    };
    assert(spec_ymm(l3, 2u8) =~= spec_words8_to_ymm(w2)) by {
        lemma_read_write_ymm_same(l1.ymm, 2u8, l2_v);
        lemma_read_write_ymm_diff(l2.ymm, 3u8, 2u8, l3_v);
    };
    assert(spec_ymm(l3, 3u8) =~= spec_words8_to_ymm(w3)) by {
        lemma_read_write_ymm_same(l2.ymm, 3u8, l3_v);
    };
    l3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_4x4_bytes(code: Seq<u8>, off: int, row: int)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        0 <= row < 4,
        off == (if row == 0 { 0x6d7int } else if row == 1 { 0x7b5int } else if row == 2 { 0x895int } else { 0x975int }) + 36,
    ensures
        code[off] == 0xc5u8 && code[off + 1] == 0xfdu8 && code[off + 2] == 0x62u8 && code[off + 3] == 0xe1u8
        && code[off + 4] == 0xc5u8 && code[off + 5] == 0xfdu8 && code[off + 6] == 0x6au8 && code[off + 7] == 0xe9u8
        && code[off + 8] == 0xc5u8 && code[off + 9] == 0xedu8 && code[off + 10] == 0x62u8 && code[off + 11] == 0xf3u8
        && code[off + 12] == 0xc5u8 && code[off + 13] == 0xedu8 && code[off + 14] == 0x6au8 && code[off + 15] == 0xfbu8
        && code[off + 16] == 0xc5u8 && code[off + 17] == 0xddu8 && code[off + 18] == 0x6cu8 && code[off + 19] == 0xc6u8
        && code[off + 20] == 0xc5u8 && code[off + 21] == 0xddu8 && code[off + 22] == 0x6du8 && code[off + 23] == 0xceu8
        && code[off + 24] == 0xc5u8 && code[off + 25] == 0xd5u8 && code[off + 26] == 0x6cu8 && code[off + 27] == 0xd7u8
        && code[off + 28] == 0xc5u8 && code[off + 29] == 0xd5u8 && code[off + 30] == 0x6du8 && code[off + 31] == 0xdfu8,
{
    if row == 0 {
        assert(
            code[0x6fb] == 0xc5u8 && code[0x6fc] == 0xfdu8 && code[0x6fd] == 0x62u8 && code[0x6fe] == 0xe1u8 && code[0x6ff] == 0xc5u8 && code[0x700] == 0xfdu8 && code[0x701] == 0x6au8 && code[0x702] == 0xe9u8 && code[0x703] == 0xc5u8 && code[0x704] == 0xedu8 && code[0x705] == 0x62u8 && code[0x706] == 0xf3u8
            && code[0x707] == 0xc5u8 && code[0x708] == 0xedu8 && code[0x709] == 0x6au8 && code[0x70a] == 0xfbu8 && code[0x70b] == 0xc5u8 && code[0x70c] == 0xddu8 && code[0x70d] == 0x6cu8 && code[0x70e] == 0xc6u8 && code[0x70f] == 0xc5u8 && code[0x710] == 0xddu8 && code[0x711] == 0x6du8 && code[0x712] == 0xceu8
            && code[0x713] == 0xc5u8 && code[0x714] == 0xd5u8 && code[0x715] == 0x6cu8 && code[0x716] == 0xd7u8 && code[0x717] == 0xc5u8 && code[0x718] == 0xd5u8 && code[0x719] == 0x6du8 && code[0x71a] == 0xdfu8
        );
    } else if row == 1 {
        assert(
            code[0x7d9] == 0xc5u8 && code[0x7da] == 0xfdu8 && code[0x7db] == 0x62u8 && code[0x7dc] == 0xe1u8 && code[0x7dd] == 0xc5u8 && code[0x7de] == 0xfdu8 && code[0x7df] == 0x6au8 && code[0x7e0] == 0xe9u8 && code[0x7e1] == 0xc5u8 && code[0x7e2] == 0xedu8 && code[0x7e3] == 0x62u8 && code[0x7e4] == 0xf3u8
            && code[0x7e5] == 0xc5u8 && code[0x7e6] == 0xedu8 && code[0x7e7] == 0x6au8 && code[0x7e8] == 0xfbu8 && code[0x7e9] == 0xc5u8 && code[0x7ea] == 0xddu8 && code[0x7eb] == 0x6cu8 && code[0x7ec] == 0xc6u8 && code[0x7ed] == 0xc5u8 && code[0x7ee] == 0xddu8 && code[0x7ef] == 0x6du8 && code[0x7f0] == 0xceu8
            && code[0x7f1] == 0xc5u8 && code[0x7f2] == 0xd5u8 && code[0x7f3] == 0x6cu8 && code[0x7f4] == 0xd7u8 && code[0x7f5] == 0xc5u8 && code[0x7f6] == 0xd5u8 && code[0x7f7] == 0x6du8 && code[0x7f8] == 0xdfu8
        );
    } else if row == 2 {
        assert(
            code[0x8b9] == 0xc5u8 && code[0x8ba] == 0xfdu8 && code[0x8bb] == 0x62u8 && code[0x8bc] == 0xe1u8 && code[0x8bd] == 0xc5u8 && code[0x8be] == 0xfdu8 && code[0x8bf] == 0x6au8 && code[0x8c0] == 0xe9u8 && code[0x8c1] == 0xc5u8 && code[0x8c2] == 0xedu8 && code[0x8c3] == 0x62u8 && code[0x8c4] == 0xf3u8
            && code[0x8c5] == 0xc5u8 && code[0x8c6] == 0xedu8 && code[0x8c7] == 0x6au8 && code[0x8c8] == 0xfbu8 && code[0x8c9] == 0xc5u8 && code[0x8ca] == 0xddu8 && code[0x8cb] == 0x6cu8 && code[0x8cc] == 0xc6u8 && code[0x8cd] == 0xc5u8 && code[0x8ce] == 0xddu8 && code[0x8cf] == 0x6du8 && code[0x8d0] == 0xceu8
            && code[0x8d1] == 0xc5u8 && code[0x8d2] == 0xd5u8 && code[0x8d3] == 0x6cu8 && code[0x8d4] == 0xd7u8 && code[0x8d5] == 0xc5u8 && code[0x8d6] == 0xd5u8 && code[0x8d7] == 0x6du8 && code[0x8d8] == 0xdfu8
        );
    } else {
        assert(
            code[0x999] == 0xc5u8 && code[0x99a] == 0xfdu8 && code[0x99b] == 0x62u8 && code[0x99c] == 0xe1u8 && code[0x99d] == 0xc5u8 && code[0x99e] == 0xfdu8 && code[0x99f] == 0x6au8 && code[0x9a0] == 0xe9u8 && code[0x9a1] == 0xc5u8 && code[0x9a2] == 0xedu8 && code[0x9a3] == 0x62u8 && code[0x9a4] == 0xf3u8
            && code[0x9a5] == 0xc5u8 && code[0x9a6] == 0xedu8 && code[0x9a7] == 0x6au8 && code[0x9a8] == 0xfbu8 && code[0x9a9] == 0xc5u8 && code[0x9aa] == 0xddu8 && code[0x9ab] == 0x6cu8 && code[0x9ac] == 0xc6u8 && code[0x9ad] == 0xc5u8 && code[0x9ae] == 0xddu8 && code[0x9af] == 0x6du8 && code[0x9b0] == 0xceu8
            && code[0x9b1] == 0xc5u8 && code[0x9b2] == 0xd5u8 && code[0x9b3] == 0x6cu8 && code[0x9b4] == 0xd7u8 && code[0x9b5] == 0xc5u8 && code[0x9b6] == 0xd5u8 && code[0x9b7] == 0x6du8 && code[0x9b8] == 0xdfu8
        );
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_4x4_stage1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    l3: SpecConcreteState,
    off: int,
) -> (t3: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 16 <= code.len(),
        exts.len() >= idx + 4,
        l3.regs.len() == 128 && l3.ymm.len() == 512,
        l3.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xc5u8 && code[off + 1] == 0xfdu8 && code[off + 2] == 0x62u8 && code[off + 3] == 0xe1u8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xfdu8 && code[off + 6] == 0x6au8 && code[off + 7] == 0xe9u8,
        code[off + 8] == 0xc5u8 && code[off + 9] == 0xedu8 && code[off + 10] == 0x62u8 && code[off + 11] == 0xf3u8,
        code[off + 12] == 0xc5u8 && code[off + 13] == 0xedu8 && code[off + 14] == 0x6au8 && code[off + 15] == 0xfbu8,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, l3, 4) == Some(t3),
        t3.regs == l3.regs && t3.mem == l3.mem && t3.ymm.len() == 512,
        t3.rip == code_base.wrapping_add((off + 16) as u64),
        spec_perms_eq(l3, t3),
        spec_ymm(t3, 4u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckldq, spec_ymm(l3, 0u8), spec_ymm(l3, 1u8)),
        spec_ymm(t3, 5u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, spec_ymm(l3, 0u8), spec_ymm(l3, 1u8)),
        spec_ymm(t3, 6u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckldq, spec_ymm(l3, 2u8), spec_ymm(l3, 3u8)),
        spec_ymm(t3, 7u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, spec_ymm(l3, 2u8), spec_ymm(l3, 3u8)),
{
    lemma_cc_vex_bits();
    let t0_v = spec_eval_simd_bin(SimdAluOp::Vpunpckldq, spec_ymm(l3, 0u8), spec_ymm(l3, 1u8));
    let t1_v = spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, spec_ymm(l3, 0u8), spec_ymm(l3, 1u8));
    let t2_v = spec_eval_simd_bin(SimdAluOp::Vpunpckldq, spec_ymm(l3, 2u8), spec_ymm(l3, 3u8));
    let t3_v = spec_eval_simd_bin(SimdAluOp::Vpunpckhdq, spec_ymm(l3, 2u8), spec_ymm(l3, 3u8));
    lemma_decode_vex2_bin_rr(code, off, l3.rip, 0x62u8, SimdAluOp::Vpunpckldq, true, 4u8, 0u8, 1u8);
    let t0 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], l3, 4usize, SimdAluOp::Vpunpckldq, true, 4u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, l3, l3, t0, 0);
    lemma_read_write_ymm_same(l3.ymm, 4u8, t0_v);
    lemma_read_write_ymm_diff(l3.ymm, 4u8, 0u8, t0_v);
    lemma_read_write_ymm_diff(l3.ymm, 4u8, 1u8, t0_v);
    lemma_read_write_ymm_diff(l3.ymm, 4u8, 2u8, t0_v);
    lemma_read_write_ymm_diff(l3.ymm, 4u8, 3u8, t0_v);
    lemma_decode_vex2_bin_rr(code, off + 4, t0.rip, 0x6au8, SimdAluOp::Vpunpckhdq, true, 5u8, 0u8, 1u8);
    let t1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], t0, 4usize, SimdAluOp::Vpunpckhdq, true, 5u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, l3, t0, t1, 1);
    lemma_read_write_ymm_same(t0.ymm, 5u8, t1_v);
    lemma_read_write_ymm_diff(t0.ymm, 5u8, 4u8, t1_v);
    lemma_read_write_ymm_diff(t0.ymm, 5u8, 2u8, t1_v);
    lemma_read_write_ymm_diff(t0.ymm, 5u8, 3u8, t1_v);
    lemma_decode_vex2_bin_rr(code, off + 8, t1.rip, 0x62u8, SimdAluOp::Vpunpckldq, true, 6u8, 2u8, 3u8);
    let t2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], t1, 4usize, SimdAluOp::Vpunpckldq, true, 6u8, 2u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, l3, t1, t2, 2);
    lemma_read_write_ymm_same(t1.ymm, 6u8, t2_v);
    lemma_read_write_ymm_diff(t1.ymm, 6u8, 4u8, t2_v);
    lemma_read_write_ymm_diff(t1.ymm, 6u8, 5u8, t2_v);
    lemma_read_write_ymm_diff(t1.ymm, 6u8, 2u8, t2_v);
    lemma_read_write_ymm_diff(t1.ymm, 6u8, 3u8, t2_v);
    lemma_decode_vex2_bin_rr(code, off + 12, t2.rip, 0x6au8, SimdAluOp::Vpunpckhdq, true, 7u8, 2u8, 3u8);
    let t3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], t2, 4usize, SimdAluOp::Vpunpckhdq, true, 7u8, 2u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, l3, t2, t3, 3);
    lemma_read_write_ymm_same(t2.ymm, 7u8, t3_v);
    lemma_read_write_ymm_diff(t2.ymm, 7u8, 4u8, t3_v);
    lemma_read_write_ymm_diff(t2.ymm, 7u8, 5u8, t3_v);
    lemma_read_write_ymm_diff(t2.ymm, 7u8, 6u8, t3_v);
    t3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_4x4_stage2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    t3: SpecConcreteState,
    off: int,
) -> (t7: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= off && off + 16 <= code.len(),
        exts.len() >= idx + 4,
        t3.regs.len() == 128 && t3.ymm.len() == 512,
        t3.rip == code_base.wrapping_add(off as u64),
        code[off] == 0xc5u8 && code[off + 1] == 0xddu8 && code[off + 2] == 0x6cu8 && code[off + 3] == 0xc6u8,
        code[off + 4] == 0xc5u8 && code[off + 5] == 0xddu8 && code[off + 6] == 0x6du8 && code[off + 7] == 0xceu8,
        code[off + 8] == 0xc5u8 && code[off + 9] == 0xd5u8 && code[off + 10] == 0x6cu8 && code[off + 11] == 0xd7u8,
        code[off + 12] == 0xc5u8 && code[off + 13] == 0xd5u8 && code[off + 14] == 0x6du8 && code[off + 15] == 0xdfu8,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, t3, 4) == Some(t7),
        t7.regs == t3.regs && t7.mem == t3.mem && t7.ymm.len() == 512,
        t7.rip == code_base.wrapping_add((off + 16) as u64),
        spec_perms_eq(t3, t7),
        spec_ymm(t7, 0u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(t3, 4u8), spec_ymm(t3, 6u8)),
        spec_ymm(t7, 1u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_ymm(t3, 4u8), spec_ymm(t3, 6u8)),
        spec_ymm(t7, 2u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(t3, 5u8), spec_ymm(t3, 7u8)),
        spec_ymm(t7, 3u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_ymm(t3, 5u8), spec_ymm(t3, 7u8)),
{
    lemma_cc_vex_bits();
    let c0_v = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(t3, 4u8), spec_ymm(t3, 6u8));
    let c1_v = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_ymm(t3, 4u8), spec_ymm(t3, 6u8));
    let c2_v = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(t3, 5u8), spec_ymm(t3, 7u8));
    let c3_v = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_ymm(t3, 5u8), spec_ymm(t3, 7u8));
    lemma_decode_vex2_bin_rr(code, off, t3.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, true, 0u8, 4u8, 6u8);
    let t4 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], t3, 4usize, SimdAluOp::Vpunpcklqdq, true, 0u8, 4u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, t3, t3, t4, 0);
    lemma_read_write_ymm_same(t3.ymm, 0u8, c0_v);
    lemma_read_write_ymm_diff(t3.ymm, 0u8, 4u8, c0_v);
    lemma_read_write_ymm_diff(t3.ymm, 0u8, 5u8, c0_v);
    lemma_read_write_ymm_diff(t3.ymm, 0u8, 6u8, c0_v);
    lemma_read_write_ymm_diff(t3.ymm, 0u8, 7u8, c0_v);
    lemma_decode_vex2_bin_rr(code, off + 4, t4.rip, 0x6du8, SimdAluOp::Vpunpckhqdq, true, 1u8, 4u8, 6u8);
    let t5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], t4, 4usize, SimdAluOp::Vpunpckhqdq, true, 1u8, 4u8, 6u8);
    lemma_exec_snoc(code, code_base, exts, idx, t3, t4, t5, 1);
    lemma_read_write_ymm_same(t4.ymm, 1u8, c1_v);
    lemma_read_write_ymm_diff(t4.ymm, 1u8, 0u8, c1_v);
    lemma_read_write_ymm_diff(t4.ymm, 1u8, 5u8, c1_v);
    lemma_read_write_ymm_diff(t4.ymm, 1u8, 7u8, c1_v);
    lemma_decode_vex2_bin_rr(code, off + 8, t5.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, true, 2u8, 5u8, 7u8);
    let t6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], t5, 4usize, SimdAluOp::Vpunpcklqdq, true, 2u8, 5u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, t3, t5, t6, 2);
    lemma_read_write_ymm_same(t5.ymm, 2u8, c2_v);
    lemma_read_write_ymm_diff(t5.ymm, 2u8, 0u8, c2_v);
    lemma_read_write_ymm_diff(t5.ymm, 2u8, 1u8, c2_v);
    lemma_read_write_ymm_diff(t5.ymm, 2u8, 5u8, c2_v);
    lemma_read_write_ymm_diff(t5.ymm, 2u8, 7u8, c2_v);
    lemma_decode_vex2_bin_rr(code, off + 12, t6.rip, 0x6du8, SimdAluOp::Vpunpckhqdq, true, 3u8, 5u8, 7u8);
    let t7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], t6, 4usize, SimdAluOp::Vpunpckhqdq, true, 3u8, 5u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, t3, t6, t7, 3);
    lemma_read_write_ymm_same(t6.ymm, 3u8, c3_v);
    lemma_read_write_ymm_diff(t6.ymm, 3u8, 0u8, c3_v);
    lemma_read_write_ymm_diff(t6.ymm, 3u8, 1u8, c3_v);
    lemma_read_write_ymm_diff(t6.ymm, 3u8, 2u8, c3_v);
    t7
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_4x4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    l3: SpecConcreteState,
    off: int,
    row: int,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (t7: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4,
        off == (if row == 0 { 0x6d7int } else if row == 1 { 0x7b5int } else if row == 2 { 0x895int } else { 0x975int }) + 36,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 8,
        l3.regs.len() == 128 && l3.ymm.len() == 512,
        l3.rip == code_base.wrapping_add(off as u64),
        spec_ymm(l3, 0u8) == spec_words8_to_ymm(w0),
        spec_ymm(l3, 1u8) == spec_words8_to_ymm(w1),
        spec_ymm(l3, 2u8) == spec_words8_to_ymm(w2),
        spec_ymm(l3, 3u8) == spec_words8_to_ymm(w3),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, l3, 8) == Some(t7),
        t7.regs == l3.regs && t7.mem == l3.mem && t7.ymm.len() == 512,
        t7.rip == code_base.wrapping_add((off + 32) as u64),
        spec_perms_eq(l3, t7),
        forall|col: int| 0 <= col < 4 ==>
            #[trigger] spec_ymm(t7, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
{
    lemma_cc_transpose_4x4_bytes(code, off, row);
    let t3 = lemma_cc_transpose_4x4_stage1(code, code_base, exts, idx, l3, off);
    let t7 = lemma_cc_transpose_4x4_stage2(code, code_base, exts, idx + 4, t3, off + 16);
    lemma_exec_seq(code, code_base, exts, idx, l3, t3, t7, 4, 4);
    lemma_cc_vpunpck_transpose_4(spec_ymm(l3, 0u8), spec_ymm(l3, 1u8), spec_ymm(l3, 2u8), spec_ymm(l3, 3u8), w0, w1, w2, w3);
    assert forall|col: int| 0 <= col < 4 implies
        #[trigger] spec_ymm(t7, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]) by {
        if col == 0 {} else if col == 1 {} else if col == 2 {} else {}
    };
    t7
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_load_and_4x4(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    row: int,
    frame: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (t7: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4,
        off == (if row == 0 { 0x6d7int } else if row == 1 { 0x7b5int } else if row == 2 { 0x895int } else { 0x975int }),
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 12,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_bytes(s0.mem, (frame + 0x360 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w0),
        spec_mem_bytes(s0.mem, (frame + 0x380 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w1),
        spec_mem_bytes(s0.mem, (frame + 0x3a0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w2),
        spec_mem_bytes(s0.mem, (frame + 0x3c0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w3),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(t7),
        t7.regs == s0.regs && t7.mem == s0.mem && t7.ymm.len() == 512,
        t7.rip == code_base.wrapping_add((off + 68) as u64),
        spec_perms_eq(s0, t7),
        forall|col: int| 0 <= col < 4 ==>
            #[trigger] spec_ymm(t7, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
{
    let l3 = lemma_cc_transpose_load4(code, code_base, exts, idx, s0, off, row, frame, w0, w1, w2, w3);
    let t7 = lemma_cc_transpose_4x4(code, code_base, exts, idx + 4, l3, off + 36, row, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, l3, t7, 4, 8);
    t7
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_row(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    row: int,
    in_p: u64,
    out_p: u64,
    frame: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4,
        off == (if row == 0 { 0x6d7int } else if row == 1 { 0x7b5int } else if row == 2 { 0x895int } else { 0x975int }),
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 32,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R11) == out_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_readable(s0, in_p, 512),
        spec_mem_range_writable_ns(s0, out_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_ranges_disjoint(out_p, 512, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x360 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w0),
        spec_mem_bytes(s0.mem, (frame + 0x380 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w1),
        spec_mem_bytes(s0.mem, (frame + 0x3a0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w2),
        spec_mem_bytes(s0.mem, (frame + 0x3c0 + row * 0x80) as u64, 32) == spec_words8_to_ymm(w3),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 32) == Some(s),
        s.regs == s0.regs && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(if row == 0 { 0x7b5u64 } else if row == 1 { 0x895u64 } else if row == 2 { 0x975u64 } else { 0xa55u64 }),
        spec_perms_eq(s0, s),
        spec_mem_eq_outside(s0.mem, s.mem, out_p, 512),
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != row && 0 <= bi < 16 ==>
            #[trigger] s.mem[(out_p as int + lane * 64 + r * 16 + bi) as u64]
                == s0.mem[(out_p as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] s.mem[(out_p as int + lane * 64 + row * 16 + bi) as u64]
                == (s0.mem[(in_p as int + lane * 64 + row * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(w0[lane], w1[lane], w2[lane], w3[lane])[bi]),
{
    let t7 = lemma_cc_transpose_load_and_4x4(code, code_base, exts, idx, s0, off, row, frame, w0, w1, w2, w3);
    lemma_cc_transpose_col_hd_bytes(row, 0);
    lemma_cc_transpose_col_hd_bytes(row, 1);
    lemma_cc_transpose_col_hd_bytes(row, 2);
    lemma_cc_transpose_col_hd_bytes(row, 3);
    // [12..32] 4 cols x 5 insts (lo vpxor+store, vextracti128, hi vpxor+store)
    if row == 0 {
        assert(
            code[0x71b] == 0xc4u8 && code[0x71c] == 0xc1u8 && code[0x71d] == 0x79u8 && code[0x71e] == 0xefu8 && code[0x71f] == 0x21u8 && code[0x720] == 0xc4u8 && code[0x721] == 0xc1u8 && code[0x722] == 0x7au8 && code[0x723] == 0x7fu8 && code[0x724] == 0x23u8 && code[0x725] == 0xc4u8 && code[0x726] == 0xe3u8
            && code[0x727] == 0x7du8 && code[0x728] == 0x39u8 && code[0x729] == 0xc4u8 && code[0x72a] == 0x01u8 && code[0x72b] == 0xc4u8 && code[0x72c] == 0xc1u8 && code[0x72d] == 0x59u8 && code[0x72e] == 0xefu8 && code[0x72f] == 0xa1u8 && code[0x730] == 0x00u8 && code[0x731] == 0x01u8 && code[0x732] == 0x00u8
            && code[0x733] == 0x00u8 && code[0x734] == 0xc4u8 && code[0x735] == 0xc1u8 && code[0x736] == 0x7au8 && code[0x737] == 0x7fu8 && code[0x738] == 0xa3u8 && code[0x739] == 0x00u8 && code[0x73a] == 0x01u8 && code[0x73b] == 0x00u8 && code[0x73c] == 0x00u8
        );
    }
    else if row == 1 {
        assert(
            code[0x7f9] == 0xc4u8 && code[0x7fa] == 0xc1u8 && code[0x7fb] == 0x79u8 && code[0x7fc] == 0xefu8 && code[0x7fd] == 0x61u8 && code[0x7fe] == 0x10u8 && code[0x7ff] == 0xc4u8 && code[0x800] == 0xc1u8 && code[0x801] == 0x7au8 && code[0x802] == 0x7fu8 && code[0x803] == 0x63u8 && code[0x804] == 0x10u8
            && code[0x805] == 0xc4u8 && code[0x806] == 0xe3u8 && code[0x807] == 0x7du8 && code[0x808] == 0x39u8 && code[0x809] == 0xc4u8 && code[0x80a] == 0x01u8 && code[0x80b] == 0xc4u8 && code[0x80c] == 0xc1u8 && code[0x80d] == 0x59u8 && code[0x80e] == 0xefu8 && code[0x80f] == 0xa1u8 && code[0x810] == 0x10u8
            && code[0x811] == 0x01u8 && code[0x812] == 0x00u8 && code[0x813] == 0x00u8 && code[0x814] == 0xc4u8 && code[0x815] == 0xc1u8 && code[0x816] == 0x7au8 && code[0x817] == 0x7fu8 && code[0x818] == 0xa3u8 && code[0x819] == 0x10u8 && code[0x81a] == 0x01u8 && code[0x81b] == 0x00u8 && code[0x81c] == 0x00u8
        );
    }
    else if row == 2 {
        assert(
            code[0x8d9] == 0xc4u8 && code[0x8da] == 0xc1u8 && code[0x8db] == 0x79u8 && code[0x8dc] == 0xefu8 && code[0x8dd] == 0x61u8 && code[0x8de] == 0x20u8 && code[0x8df] == 0xc4u8 && code[0x8e0] == 0xc1u8 && code[0x8e1] == 0x7au8 && code[0x8e2] == 0x7fu8 && code[0x8e3] == 0x63u8 && code[0x8e4] == 0x20u8
            && code[0x8e5] == 0xc4u8 && code[0x8e6] == 0xe3u8 && code[0x8e7] == 0x7du8 && code[0x8e8] == 0x39u8 && code[0x8e9] == 0xc4u8 && code[0x8ea] == 0x01u8 && code[0x8eb] == 0xc4u8 && code[0x8ec] == 0xc1u8 && code[0x8ed] == 0x59u8 && code[0x8ee] == 0xefu8 && code[0x8ef] == 0xa1u8 && code[0x8f0] == 0x20u8
            && code[0x8f1] == 0x01u8 && code[0x8f2] == 0x00u8 && code[0x8f3] == 0x00u8 && code[0x8f4] == 0xc4u8 && code[0x8f5] == 0xc1u8 && code[0x8f6] == 0x7au8 && code[0x8f7] == 0x7fu8 && code[0x8f8] == 0xa3u8 && code[0x8f9] == 0x20u8 && code[0x8fa] == 0x01u8 && code[0x8fb] == 0x00u8 && code[0x8fc] == 0x00u8
        );
    }
    else if row == 3 {
        assert(
            code[0x9b9] == 0xc4u8 && code[0x9ba] == 0xc1u8 && code[0x9bb] == 0x79u8 && code[0x9bc] == 0xefu8 && code[0x9bd] == 0x61u8 && code[0x9be] == 0x30u8 && code[0x9bf] == 0xc4u8 && code[0x9c0] == 0xc1u8 && code[0x9c1] == 0x7au8 && code[0x9c2] == 0x7fu8 && code[0x9c3] == 0x63u8 && code[0x9c4] == 0x30u8
            && code[0x9c5] == 0xc4u8 && code[0x9c6] == 0xe3u8 && code[0x9c7] == 0x7du8 && code[0x9c8] == 0x39u8 && code[0x9c9] == 0xc4u8 && code[0x9ca] == 0x01u8 && code[0x9cb] == 0xc4u8 && code[0x9cc] == 0xc1u8 && code[0x9cd] == 0x59u8 && code[0x9ce] == 0xefu8 && code[0x9cf] == 0xa1u8 && code[0x9d0] == 0x30u8
            && code[0x9d1] == 0x01u8 && code[0x9d2] == 0x00u8 && code[0x9d3] == 0x00u8 && code[0x9d4] == 0xc4u8 && code[0x9d5] == 0xc1u8 && code[0x9d6] == 0x7au8 && code[0x9d7] == 0x7fu8 && code[0x9d8] == 0xa3u8 && code[0x9d9] == 0x30u8 && code[0x9da] == 0x01u8 && code[0x9db] == 0x00u8 && code[0x9dc] == 0x00u8
        );
    }
    let c0 = lemma_cc_transpose_col(code, code_base, exts, idx + 12, s0, t7, off + 68, row, 0, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, t7, c0, 12, 5);
    let off1 = off + 68 + 2 * (if row == 0 { 5int } else { 6int }) + 24;
    if row == 0 {
        assert(
            code[0x73d] == 0xc4u8 && code[0x73e] == 0xc1u8 && code[0x73f] == 0x71u8 && code[0x740] == 0xefu8 && code[0x741] == 0x61u8 && code[0x742] == 0x40u8 && code[0x743] == 0xc4u8 && code[0x744] == 0xc1u8 && code[0x745] == 0x7au8 && code[0x746] == 0x7fu8 && code[0x747] == 0x63u8 && code[0x748] == 0x40u8
            && code[0x749] == 0xc4u8 && code[0x74a] == 0xe3u8 && code[0x74b] == 0x7du8 && code[0x74c] == 0x39u8 && code[0x74d] == 0xccu8 && code[0x74e] == 0x01u8 && code[0x74f] == 0xc4u8 && code[0x750] == 0xc1u8 && code[0x751] == 0x59u8 && code[0x752] == 0xefu8 && code[0x753] == 0xa1u8 && code[0x754] == 0x40u8
            && code[0x755] == 0x01u8 && code[0x756] == 0x00u8 && code[0x757] == 0x00u8 && code[0x758] == 0xc4u8 && code[0x759] == 0xc1u8 && code[0x75a] == 0x7au8 && code[0x75b] == 0x7fu8 && code[0x75c] == 0xa3u8 && code[0x75d] == 0x40u8 && code[0x75e] == 0x01u8 && code[0x75f] == 0x00u8 && code[0x760] == 0x00u8
        );
    }
    else if row == 1 {
        assert(
            code[0x81d] == 0xc4u8 && code[0x81e] == 0xc1u8 && code[0x81f] == 0x71u8 && code[0x820] == 0xefu8 && code[0x821] == 0x61u8 && code[0x822] == 0x50u8 && code[0x823] == 0xc4u8 && code[0x824] == 0xc1u8 && code[0x825] == 0x7au8 && code[0x826] == 0x7fu8 && code[0x827] == 0x63u8 && code[0x828] == 0x50u8
            && code[0x829] == 0xc4u8 && code[0x82a] == 0xe3u8 && code[0x82b] == 0x7du8 && code[0x82c] == 0x39u8 && code[0x82d] == 0xccu8 && code[0x82e] == 0x01u8 && code[0x82f] == 0xc4u8 && code[0x830] == 0xc1u8 && code[0x831] == 0x59u8 && code[0x832] == 0xefu8 && code[0x833] == 0xa1u8 && code[0x834] == 0x50u8
            && code[0x835] == 0x01u8 && code[0x836] == 0x00u8 && code[0x837] == 0x00u8 && code[0x838] == 0xc4u8 && code[0x839] == 0xc1u8 && code[0x83a] == 0x7au8 && code[0x83b] == 0x7fu8 && code[0x83c] == 0xa3u8 && code[0x83d] == 0x50u8 && code[0x83e] == 0x01u8 && code[0x83f] == 0x00u8 && code[0x840] == 0x00u8
        );
    }
    else if row == 2 {
        assert(
            code[0x8fd] == 0xc4u8 && code[0x8fe] == 0xc1u8 && code[0x8ff] == 0x71u8 && code[0x900] == 0xefu8 && code[0x901] == 0x61u8 && code[0x902] == 0x60u8 && code[0x903] == 0xc4u8 && code[0x904] == 0xc1u8 && code[0x905] == 0x7au8 && code[0x906] == 0x7fu8 && code[0x907] == 0x63u8 && code[0x908] == 0x60u8
            && code[0x909] == 0xc4u8 && code[0x90a] == 0xe3u8 && code[0x90b] == 0x7du8 && code[0x90c] == 0x39u8 && code[0x90d] == 0xccu8 && code[0x90e] == 0x01u8 && code[0x90f] == 0xc4u8 && code[0x910] == 0xc1u8 && code[0x911] == 0x59u8 && code[0x912] == 0xefu8 && code[0x913] == 0xa1u8 && code[0x914] == 0x60u8
            && code[0x915] == 0x01u8 && code[0x916] == 0x00u8 && code[0x917] == 0x00u8 && code[0x918] == 0xc4u8 && code[0x919] == 0xc1u8 && code[0x91a] == 0x7au8 && code[0x91b] == 0x7fu8 && code[0x91c] == 0xa3u8 && code[0x91d] == 0x60u8 && code[0x91e] == 0x01u8 && code[0x91f] == 0x00u8 && code[0x920] == 0x00u8
        );
    }
    else if row == 3 {
        assert(
            code[0x9dd] == 0xc4u8 && code[0x9de] == 0xc1u8 && code[0x9df] == 0x71u8 && code[0x9e0] == 0xefu8 && code[0x9e1] == 0x61u8 && code[0x9e2] == 0x70u8 && code[0x9e3] == 0xc4u8 && code[0x9e4] == 0xc1u8 && code[0x9e5] == 0x7au8 && code[0x9e6] == 0x7fu8 && code[0x9e7] == 0x63u8 && code[0x9e8] == 0x70u8
            && code[0x9e9] == 0xc4u8 && code[0x9ea] == 0xe3u8 && code[0x9eb] == 0x7du8 && code[0x9ec] == 0x39u8 && code[0x9ed] == 0xccu8 && code[0x9ee] == 0x01u8 && code[0x9ef] == 0xc4u8 && code[0x9f0] == 0xc1u8 && code[0x9f1] == 0x59u8 && code[0x9f2] == 0xefu8 && code[0x9f3] == 0xa1u8 && code[0x9f4] == 0x70u8
            && code[0x9f5] == 0x01u8 && code[0x9f6] == 0x00u8 && code[0x9f7] == 0x00u8 && code[0x9f8] == 0xc4u8 && code[0x9f9] == 0xc1u8 && code[0x9fa] == 0x7au8 && code[0x9fb] == 0x7fu8 && code[0x9fc] == 0xa3u8 && code[0x9fd] == 0x70u8 && code[0x9fe] == 0x01u8 && code[0x9ff] == 0x00u8 && code[0xa00] == 0x00u8
        );
    }
    let c1 = lemma_cc_transpose_col(code, code_base, exts, idx + 17, s0, c0, off1, row, 1, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, c0, c1, 17, 5);
    let off2 = off1 + 2 * 6 + 24;
    if row == 0 {
        assert(
            code[0x761] == 0xc4u8 && code[0x762] == 0xc1u8 && code[0x763] == 0x69u8 && code[0x764] == 0xefu8 && code[0x765] == 0xa1u8 && code[0x766] == 0x80u8 && code[0x767] == 0x00u8 && code[0x768] == 0x00u8 && code[0x769] == 0x00u8 && code[0x76a] == 0xc4u8 && code[0x76b] == 0xc1u8 && code[0x76c] == 0x7au8
            && code[0x76d] == 0x7fu8 && code[0x76e] == 0xa3u8 && code[0x76f] == 0x80u8 && code[0x770] == 0x00u8 && code[0x771] == 0x00u8 && code[0x772] == 0x00u8 && code[0x773] == 0xc4u8 && code[0x774] == 0xe3u8 && code[0x775] == 0x7du8 && code[0x776] == 0x39u8 && code[0x777] == 0xd4u8 && code[0x778] == 0x01u8
            && code[0x779] == 0xc4u8 && code[0x77a] == 0xc1u8 && code[0x77b] == 0x59u8 && code[0x77c] == 0xefu8 && code[0x77d] == 0xa1u8 && code[0x77e] == 0x80u8 && code[0x77f] == 0x01u8 && code[0x780] == 0x00u8 && code[0x781] == 0x00u8 && code[0x782] == 0xc4u8 && code[0x783] == 0xc1u8 && code[0x784] == 0x7au8
            && code[0x785] == 0x7fu8 && code[0x786] == 0xa3u8 && code[0x787] == 0x80u8 && code[0x788] == 0x01u8 && code[0x789] == 0x00u8 && code[0x78a] == 0x00u8
        );
    }
    else if row == 1 {
        assert(
            code[0x841] == 0xc4u8 && code[0x842] == 0xc1u8 && code[0x843] == 0x69u8 && code[0x844] == 0xefu8 && code[0x845] == 0xa1u8 && code[0x846] == 0x90u8 && code[0x847] == 0x00u8 && code[0x848] == 0x00u8 && code[0x849] == 0x00u8 && code[0x84a] == 0xc4u8 && code[0x84b] == 0xc1u8 && code[0x84c] == 0x7au8
            && code[0x84d] == 0x7fu8 && code[0x84e] == 0xa3u8 && code[0x84f] == 0x90u8 && code[0x850] == 0x00u8 && code[0x851] == 0x00u8 && code[0x852] == 0x00u8 && code[0x853] == 0xc4u8 && code[0x854] == 0xe3u8 && code[0x855] == 0x7du8 && code[0x856] == 0x39u8 && code[0x857] == 0xd4u8 && code[0x858] == 0x01u8
            && code[0x859] == 0xc4u8 && code[0x85a] == 0xc1u8 && code[0x85b] == 0x59u8 && code[0x85c] == 0xefu8 && code[0x85d] == 0xa1u8 && code[0x85e] == 0x90u8 && code[0x85f] == 0x01u8 && code[0x860] == 0x00u8 && code[0x861] == 0x00u8 && code[0x862] == 0xc4u8 && code[0x863] == 0xc1u8 && code[0x864] == 0x7au8
            && code[0x865] == 0x7fu8 && code[0x866] == 0xa3u8 && code[0x867] == 0x90u8 && code[0x868] == 0x01u8 && code[0x869] == 0x00u8 && code[0x86a] == 0x00u8
        );
    }
    else if row == 2 {
        assert(
            code[0x921] == 0xc4u8 && code[0x922] == 0xc1u8 && code[0x923] == 0x69u8 && code[0x924] == 0xefu8 && code[0x925] == 0xa1u8 && code[0x926] == 0xa0u8 && code[0x927] == 0x00u8 && code[0x928] == 0x00u8 && code[0x929] == 0x00u8 && code[0x92a] == 0xc4u8 && code[0x92b] == 0xc1u8 && code[0x92c] == 0x7au8
            && code[0x92d] == 0x7fu8 && code[0x92e] == 0xa3u8 && code[0x92f] == 0xa0u8 && code[0x930] == 0x00u8 && code[0x931] == 0x00u8 && code[0x932] == 0x00u8 && code[0x933] == 0xc4u8 && code[0x934] == 0xe3u8 && code[0x935] == 0x7du8 && code[0x936] == 0x39u8 && code[0x937] == 0xd4u8 && code[0x938] == 0x01u8
            && code[0x939] == 0xc4u8 && code[0x93a] == 0xc1u8 && code[0x93b] == 0x59u8 && code[0x93c] == 0xefu8 && code[0x93d] == 0xa1u8 && code[0x93e] == 0xa0u8 && code[0x93f] == 0x01u8 && code[0x940] == 0x00u8 && code[0x941] == 0x00u8 && code[0x942] == 0xc4u8 && code[0x943] == 0xc1u8 && code[0x944] == 0x7au8
            && code[0x945] == 0x7fu8 && code[0x946] == 0xa3u8 && code[0x947] == 0xa0u8 && code[0x948] == 0x01u8 && code[0x949] == 0x00u8 && code[0x94a] == 0x00u8
        );
    }
    else if row == 3 {
        assert(
            code[0xa01] == 0xc4u8 && code[0xa02] == 0xc1u8 && code[0xa03] == 0x69u8 && code[0xa04] == 0xefu8 && code[0xa05] == 0xa1u8 && code[0xa06] == 0xb0u8 && code[0xa07] == 0x00u8 && code[0xa08] == 0x00u8 && code[0xa09] == 0x00u8 && code[0xa0a] == 0xc4u8 && code[0xa0b] == 0xc1u8 && code[0xa0c] == 0x7au8
            && code[0xa0d] == 0x7fu8 && code[0xa0e] == 0xa3u8 && code[0xa0f] == 0xb0u8 && code[0xa10] == 0x00u8 && code[0xa11] == 0x00u8 && code[0xa12] == 0x00u8 && code[0xa13] == 0xc4u8 && code[0xa14] == 0xe3u8 && code[0xa15] == 0x7du8 && code[0xa16] == 0x39u8 && code[0xa17] == 0xd4u8 && code[0xa18] == 0x01u8
            && code[0xa19] == 0xc4u8 && code[0xa1a] == 0xc1u8 && code[0xa1b] == 0x59u8 && code[0xa1c] == 0xefu8 && code[0xa1d] == 0xa1u8 && code[0xa1e] == 0xb0u8 && code[0xa1f] == 0x01u8 && code[0xa20] == 0x00u8 && code[0xa21] == 0x00u8 && code[0xa22] == 0xc4u8 && code[0xa23] == 0xc1u8 && code[0xa24] == 0x7au8
            && code[0xa25] == 0x7fu8 && code[0xa26] == 0xa3u8 && code[0xa27] == 0xb0u8 && code[0xa28] == 0x01u8 && code[0xa29] == 0x00u8 && code[0xa2a] == 0x00u8
        );
    }
    let c2 = lemma_cc_transpose_col(code, code_base, exts, idx + 22, s0, c1, off2, row, 2, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, c1, c2, 22, 5);
    let off3 = off2 + 2 * 9 + 24;
    if row == 0 {
        assert(
            code[0x78b] == 0xc4u8 && code[0x78c] == 0xc1u8 && code[0x78d] == 0x61u8 && code[0x78e] == 0xefu8 && code[0x78f] == 0xa1u8 && code[0x790] == 0xc0u8 && code[0x791] == 0x00u8 && code[0x792] == 0x00u8 && code[0x793] == 0x00u8 && code[0x794] == 0xc4u8 && code[0x795] == 0xc1u8 && code[0x796] == 0x7au8
            && code[0x797] == 0x7fu8 && code[0x798] == 0xa3u8 && code[0x799] == 0xc0u8 && code[0x79a] == 0x00u8 && code[0x79b] == 0x00u8 && code[0x79c] == 0x00u8 && code[0x79d] == 0xc4u8 && code[0x79e] == 0xe3u8 && code[0x79f] == 0x7du8 && code[0x7a0] == 0x39u8 && code[0x7a1] == 0xdcu8 && code[0x7a2] == 0x01u8
            && code[0x7a3] == 0xc4u8 && code[0x7a4] == 0xc1u8 && code[0x7a5] == 0x59u8 && code[0x7a6] == 0xefu8 && code[0x7a7] == 0xa1u8 && code[0x7a8] == 0xc0u8 && code[0x7a9] == 0x01u8 && code[0x7aa] == 0x00u8 && code[0x7ab] == 0x00u8 && code[0x7ac] == 0xc4u8 && code[0x7ad] == 0xc1u8 && code[0x7ae] == 0x7au8
            && code[0x7af] == 0x7fu8 && code[0x7b0] == 0xa3u8 && code[0x7b1] == 0xc0u8 && code[0x7b2] == 0x01u8 && code[0x7b3] == 0x00u8 && code[0x7b4] == 0x00u8
        );
    }
    else if row == 1 {
        assert(
            code[0x86b] == 0xc4u8 && code[0x86c] == 0xc1u8 && code[0x86d] == 0x61u8 && code[0x86e] == 0xefu8 && code[0x86f] == 0xa1u8 && code[0x870] == 0xd0u8 && code[0x871] == 0x00u8 && code[0x872] == 0x00u8 && code[0x873] == 0x00u8 && code[0x874] == 0xc4u8 && code[0x875] == 0xc1u8 && code[0x876] == 0x7au8
            && code[0x877] == 0x7fu8 && code[0x878] == 0xa3u8 && code[0x879] == 0xd0u8 && code[0x87a] == 0x00u8 && code[0x87b] == 0x00u8 && code[0x87c] == 0x00u8 && code[0x87d] == 0xc4u8 && code[0x87e] == 0xe3u8 && code[0x87f] == 0x7du8 && code[0x880] == 0x39u8 && code[0x881] == 0xdcu8 && code[0x882] == 0x01u8
            && code[0x883] == 0xc4u8 && code[0x884] == 0xc1u8 && code[0x885] == 0x59u8 && code[0x886] == 0xefu8 && code[0x887] == 0xa1u8 && code[0x888] == 0xd0u8 && code[0x889] == 0x01u8 && code[0x88a] == 0x00u8 && code[0x88b] == 0x00u8 && code[0x88c] == 0xc4u8 && code[0x88d] == 0xc1u8 && code[0x88e] == 0x7au8
            && code[0x88f] == 0x7fu8 && code[0x890] == 0xa3u8 && code[0x891] == 0xd0u8 && code[0x892] == 0x01u8 && code[0x893] == 0x00u8 && code[0x894] == 0x00u8
        );
    }
    else if row == 2 {
        assert(
            code[0x94b] == 0xc4u8 && code[0x94c] == 0xc1u8 && code[0x94d] == 0x61u8 && code[0x94e] == 0xefu8 && code[0x94f] == 0xa1u8 && code[0x950] == 0xe0u8 && code[0x951] == 0x00u8 && code[0x952] == 0x00u8 && code[0x953] == 0x00u8 && code[0x954] == 0xc4u8 && code[0x955] == 0xc1u8 && code[0x956] == 0x7au8
            && code[0x957] == 0x7fu8 && code[0x958] == 0xa3u8 && code[0x959] == 0xe0u8 && code[0x95a] == 0x00u8 && code[0x95b] == 0x00u8 && code[0x95c] == 0x00u8 && code[0x95d] == 0xc4u8 && code[0x95e] == 0xe3u8 && code[0x95f] == 0x7du8 && code[0x960] == 0x39u8 && code[0x961] == 0xdcu8 && code[0x962] == 0x01u8
            && code[0x963] == 0xc4u8 && code[0x964] == 0xc1u8 && code[0x965] == 0x59u8 && code[0x966] == 0xefu8 && code[0x967] == 0xa1u8 && code[0x968] == 0xe0u8 && code[0x969] == 0x01u8 && code[0x96a] == 0x00u8 && code[0x96b] == 0x00u8 && code[0x96c] == 0xc4u8 && code[0x96d] == 0xc1u8 && code[0x96e] == 0x7au8
            && code[0x96f] == 0x7fu8 && code[0x970] == 0xa3u8 && code[0x971] == 0xe0u8 && code[0x972] == 0x01u8 && code[0x973] == 0x00u8 && code[0x974] == 0x00u8
        );
    }
    else if row == 3 {
        assert(
            code[0xa2b] == 0xc4u8 && code[0xa2c] == 0xc1u8 && code[0xa2d] == 0x61u8 && code[0xa2e] == 0xefu8 && code[0xa2f] == 0xa1u8 && code[0xa30] == 0xf0u8 && code[0xa31] == 0x00u8 && code[0xa32] == 0x00u8 && code[0xa33] == 0x00u8 && code[0xa34] == 0xc4u8 && code[0xa35] == 0xc1u8 && code[0xa36] == 0x7au8
            && code[0xa37] == 0x7fu8 && code[0xa38] == 0xa3u8 && code[0xa39] == 0xf0u8 && code[0xa3a] == 0x00u8 && code[0xa3b] == 0x00u8 && code[0xa3c] == 0x00u8 && code[0xa3d] == 0xc4u8 && code[0xa3e] == 0xe3u8 && code[0xa3f] == 0x7du8 && code[0xa40] == 0x39u8 && code[0xa41] == 0xdcu8 && code[0xa42] == 0x01u8
            && code[0xa43] == 0xc4u8 && code[0xa44] == 0xc1u8 && code[0xa45] == 0x59u8 && code[0xa46] == 0xefu8 && code[0xa47] == 0xa1u8 && code[0xa48] == 0xf0u8 && code[0xa49] == 0x01u8 && code[0xa4a] == 0x00u8 && code[0xa4b] == 0x00u8 && code[0xa4c] == 0xc4u8 && code[0xa4d] == 0xc1u8 && code[0xa4e] == 0x7au8
            && code[0xa4f] == 0x7fu8 && code[0xa50] == 0xa3u8 && code[0xa51] == 0xf0u8 && code[0xa52] == 0x01u8 && code[0xa53] == 0x00u8 && code[0xa54] == 0x00u8
        );
    }
    let c3 = lemma_cc_transpose_col(code, code_base, exts, idx + 27, s0, c2, off3, row, 3, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, c2, c3, 27, 5);
    assert forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 implies
        #[trigger] c3.mem[(out_p as int + lane * 64 + row * 16 + bi) as u64]
            == (s0.mem[(in_p as int + lane * 64 + row * 16 + bi) as u64]
                ^ spec_words4_to_xmm(w0[lane], w1[lane], w2[lane], w3[lane])[bi]) by {
        let col = lane % 4;
        let a = (out_p as int + lane * 64 + row * 16 + bi) as u64;
        if col == 0 {
            assert(c3.mem[a] == c2.mem[a]);
            assert(c2.mem[a] == c1.mem[a]);
            assert(c1.mem[a] == c0.mem[a]);
        } else if col == 1 {
            assert(c3.mem[a] == c2.mem[a]);
            assert(c2.mem[a] == c1.mem[a]);
        } else if col == 2 {
            assert(c3.mem[a] == c2.mem[a]);
        }
    };
    assert forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != row && 0 <= bi < 16 implies
        #[trigger] c3.mem[(out_p as int + lane * 64 + r * 16 + bi) as u64]
            == s0.mem[(out_p as int + lane * 64 + r * 16 + bi) as u64] by {
        let a = (out_p as int + lane * 64 + r * 16 + bi) as u64;
        assert(c3.mem[a] == c2.mem[a]);
        assert(c2.mem[a] == c1.mem[a]);
        assert(c1.mem[a] == c0.mem[a]);
        assert(c0.mem[a] == t7.mem[a]);
        assert(t7.mem == s0.mem);
    };
    c3
}

proof fn lemma_cc_vpxor_mem_xmm(
    a: Seq<u8>,
    b: Seq<u8>,
    w0: u32,
    w1: u32,
    w2: u32,
    w3: u32,
)
    requires
        a.len() == 32 && b.len() == 32,
        forall|bi: int| 0 <= bi < 16 ==> a[bi] == spec_words4_to_xmm(w0, w1, w2, w3)[bi],
    ensures
        forall|bi: int| 0 <= bi < 16 ==>
            spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, a, b), false)[bi]
                == (b[bi] ^ spec_words4_to_xmm(w0, w1, w2, w3)[bi]),
{
    assert forall|bi: int| 0 <= bi < 16 implies
        spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, a, b), false)[bi]
            == (b[bi] ^ spec_words4_to_xmm(w0, w1, w2, w3)[bi]) by {
        let av = a[bi];
        let bv = b[bi];
        assert((av ^ bv) == (bv ^ av)) by (bit_vector);
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_store16(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s_base: SpecConcreteState,
    s1: SpecConcreteState,
    off: int,
    out_p: u64,
    in_ea: u64,
    out_ea: u64,
    dk: u8,
    disp: u32,
    w0: u32, w1: u32, w2: u32, w3: u32,
) -> (s2: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        dk <= 2u8,
        0 <= off && off + (if dk == 0u8 { 5int } else if dk == 1u8 { 6int } else { 9int }) <= code.len(),
        s1.regs.len() == 128 && s1.ymm.len() == 512,
        s1.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s1, REG_R11) == out_p,
        out_ea == out_p.wrapping_add(disp as u64),
        out_p as nat + 512 <= u64::MAX as nat + 1,
        out_ea as nat + 16 <= out_p as nat + 512,
        out_ea >= out_p,
        spec_mem_range_writable_ns(s_base, out_p, 512),
        spec_perms_eq(s_base, s1),
        spec_mem_eq_outside(s_base.mem, s1.mem, out_p, 512),
        dk != 0u8 || disp == 0u32,
        dk != 1u8 || disp < 128u32,
        dk != 2u8 || disp < 0x8000_0000u32,
        forall|bi: int| 0 <= bi < 16 ==>
            spec_read_ymm_concrete(s1.ymm, 4u8)[bi]
                == (s_base.mem[(in_ea as int + bi) as u64] ^ spec_words4_to_xmm(w0, w1, w2, w3)[bi]),
        code[off] == 0xc4u8 && code[off + 1] == 0xc1u8 && code[off + 2] == 0x7au8 && code[off + 3] == 0x7fu8
            && code[off + 4] == spec_modrm_byte(dk, 4u8, REG_R11)
            && (dk != 1u8 || code[off + 5] == disp as u8)
            && (dk != 2u8 || (code[off + 5] == (disp & 0xffu32) as u8 && code[off + 6] == ((disp >> 8u32) & 0xffu32) as u8 && code[off + 7] == ((disp >> 16u32) & 0xffu32) as u8 && code[off + 8] == ((disp >> 24u32) & 0xffu32) as u8)),
    ensures
        ({
            let ml: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
            spec_step_bytes(code, code_base, ext, s1) == Some(s2)
                && s2.regs == s1.regs && s2.ymm == s1.ymm
                && s2.rip == code_base.wrapping_add((off + ml as int) as u64)
                && spec_perms_eq(s1, s2)
                && spec_mem_eq_outside(s_base.mem, s2.mem, out_p, 512)
                && spec_mem_eq_outside(s1.mem, s2.mem, out_ea, 16)
                && (forall|bi: int| 0 <= bi < 16 ==>
                    #[trigger] s2.mem[(out_ea as int + bi) as u64]
                        == (s_base.mem[(in_ea as int + bi) as u64] ^ spec_words4_to_xmm(w0, w1, w2, w3)[bi]))
        }),
{
    let ml: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
    if dk == 0u8 {
        assert(disp == 0u32 && disp as i64 == 0i64);
    } else if dk == 1u8 {
        lemma_cc_sext_u8_small_eq(disp as u8);
        assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(disp as u8) == disp as i64);
    } else {
        lemma_sext_u32_small_eq(disp);
        assert(uws_x86_ct::isa::decoder::spec_sext_u32_to_i64(disp) == disp as i64);
    }
    assert((0xc1u8 & 0x1fu8) == 1u8 && (0x7au8 & 0x03u8) == 2u8 && (0x7au8 & 0x04u8) == 0u8
        && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8) by (bit_vector);
    lemma_cc_vex_bits();
    lemma_mem_range_writable_subrange(s1, out_p, 512, out_ea, 16);
    lemma_mem_range_no_sink_subrange(s1, out_p, 512, out_ea, 16);
    lemma_decode_vex3_vmovdqu_base(code, off, s1.rip, true, 0xc1u8, 0x7au8, false, 4u8, REG_R11, dk, disp);
    let s2 = lemma_step_vmovdqu_store(code, code_base, ext, s1, ml, false, REG_R11, disp as i64, 4u8, out_ea);
    lemma_mem_eq_outside_mono(s1.mem, s2.mem, out_ea, 16, out_p, 512);
    lemma_mem_eq_outside_trans(s_base.mem, s1.mem, s2.mem, out_p, 512);
    assert forall|bi: int| 0 <= bi < 16 implies
        #[trigger] s2.mem[(out_ea as int + bi) as u64]
            == (s_base.mem[(in_ea as int + bi) as u64] ^ spec_words4_to_xmm(w0, w1, w2, w3)[bi]) by {
        assert(spec_mem_bytes(s2.mem, out_ea, 16)[bi] == spec_read_ymm_concrete(s1.ymm, 4u8)[bi]);
    };
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_lo_xor(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s_base: SpecConcreteState,
    s0: SpecConcreteState,
    off: int,
    row: int,
    col: int,
    in_p: u64,
    out_p: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s1: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4 && 0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + (if col == 0 && row == 0 { 5int } else if col < 2 { 6int } else { 9int }) <= code.len(),
        spec_reg64(s0, REG_R9) == in_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s_base, in_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_mem_eq_outside(s_base.mem, s0.mem, out_p, 512),
        spec_perms_eq(s_base, s0),
        spec_ymm(s0, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
        ({
            let ld = (row * 0x10 + col * 0x40) as u32;
            let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
            let b2 = (0x79u8 - (col * 8) as u8);
            code[off] == 0xc4u8 && code[off + 1] == 0xc1u8 && code[off + 2] == b2 && code[off + 3] == 0xefu8
                && code[off + 4] == spec_modrm_byte(dk, 4u8, REG_R9)
                && (dk != 1u8 || code[off + 5] == ld as u8)
                && (dk != 2u8 || (code[off + 5] == (ld & 0xffu32) as u8 && code[off + 6] == ((ld >> 8u32) & 0xffu32) as u8 && code[off + 7] == ((ld >> 16u32) & 0xffu32) as u8 && code[off + 8] == ((ld >> 24u32) & 0xffu32) as u8))
        }),
    ensures
        ({
            let ld = (row * 0x10 + col * 0x40) as u32;
            let ml: int = if col == 0 && row == 0 { 5 } else if col < 2 { 6 } else { 9 };
            let in_lo = (in_p as int + ld as int) as u64;
            spec_step_bytes(code, code_base, ext, s0) == Some(s1)
                && s1.regs == s0.regs && s1.mem == s0.mem && s1.ymm.len() == 512
                && s1.rip == code_base.wrapping_add((off + ml) as u64)
                && spec_perms_eq(s0, s1)
                && (forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s1, k) == spec_ymm(s0, k))
                && (forall|bi: int| 0 <= bi < 16 ==>
                    spec_read_ymm_concrete(s1.ymm, 4u8)[bi]
                        == (s_base.mem[(in_lo as int + bi) as u64]
                            ^ spec_words4_to_xmm(w0[col], w1[col], w2[col], w3[col])[bi]))
        }),
{
    let ld = (row * 0x10 + col * 0x40) as u32;
    let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
    let ml: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
    let cu = col as u8;
    let b2: u8 = (0x79 - col * 8) as u8;
    let in_lo = (in_p as int + ld as int) as u64;
    lemma_mem_bytes_eq_of_outside(s_base.mem, s0.mem, out_p, 512, in_lo, 16);
    lemma_mem_range_readable_subrange(s0, in_p, 512, in_lo, 16);
    if dk == 0u8 {
        assert(ld == 0u32 && ld as i64 == 0i64);
    } else if dk == 1u8 {
        lemma_cc_sext_u8_small_eq(ld as u8);
        assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(ld as u8) == ld as i64);
    } else {
        lemma_sext_u32_small_eq(ld);
        assert(uws_x86_ct::isa::decoder::spec_sext_u32_to_i64(ld) == ld as i64);
    }
    assert((((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == cu) by (bit_vector)
        requires cu < 4u8, b2 == (0x79u8 - (cu * 8u8) as u8);
    assert((0xc1u8 & 0x1fu8) == 1u8 && (b2 & 0x03u8) == 1u8 && (b2 & 0x04u8) == 0u8
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == cu
        && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8) by (bit_vector)
        requires cu < 4u8, b2 == (0x79u8 - (cu * 8u8) as u8);
    lemma_cc_vex_bits();
    assert(in_p.wrapping_add(ld as u64) == in_lo);
    lemma_decode_vex3_bin_rm_base(code, off, s0.rip, 0xc1u8, b2, 0xefu8, SimdAluOp::Vpxor, false, 4u8, cu, REG_R9, dk, ld);
    let s1 = lemma_step_simd_bin_rm(code, code_base, ext, s0, ml, SimdAluOp::Vpxor, false, 4u8, cu, REG_R9, ld as i64, in_lo);
    let mv_lo = Seq::new(32, |i: int| if i < 16 { s0.mem[(in_lo as int + i) as u64] } else { 0u8 });
    let xor_lo = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(s0.ymm, cu), mv_lo), false);
    assert(mv_lo =~= Seq::new(32, |i: int| if i < (if false { 32int } else { 16int }) { s0.mem[(in_lo as int + i) as u64] } else { 0u8 }));
    lemma_read_write_ymm_same(s0.ymm, 4u8, xor_lo);
    lemma_cc_vpxor_mem_xmm(spec_read_ymm_concrete(s0.ymm, cu), mv_lo, w0[col], w1[col], w2[col], w3[col]);
    assert forall|k: u8| 0 <= k < 4u8 implies spec_ymm(s1, k) == spec_ymm(s0, k) by {
        lemma_read_write_ymm_diff(s0.ymm, 4u8, k, xor_lo);
    };
    s1
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_lo(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_base: SpecConcreteState,
    s0: SpecConcreteState,
    off: int,
    row: int,
    col: int,
    in_p: u64,
    out_p: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4 && 0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 2,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + 2 * (if col == 0 && row == 0 { 5int } else if col < 2 { 6int } else { 9int }) <= code.len(),
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R11) == out_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s_base, in_p, 512),
        spec_mem_range_writable_ns(s_base, out_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_mem_eq_outside(s_base.mem, s0.mem, out_p, 512),
        spec_perms_eq(s_base, s0),
        spec_ymm(s0, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
        ({
            let ld = (row * 0x10 + col * 0x40) as u32;
            let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
            let ml: int = if dk == 0u8 { 5 } else if dk == 1u8 { 6 } else { 9 };
            let b2 = (0x79u8 - (col * 8) as u8);
            code[off] == 0xc4u8 && code[off + 1] == 0xc1u8 && code[off + 2] == b2 && code[off + 3] == 0xefu8
                && code[off + 4] == spec_modrm_byte(dk, 4u8, REG_R9)
                && (dk != 1u8 || code[off + 5] == ld as u8)
                && (dk != 2u8 || (code[off + 5] == (ld & 0xffu32) as u8 && code[off + 6] == ((ld >> 8u32) & 0xffu32) as u8 && code[off + 7] == ((ld >> 16u32) & 0xffu32) as u8 && code[off + 8] == ((ld >> 24u32) & 0xffu32) as u8))
                && code[off + ml] == 0xc4u8 && code[off + ml + 1] == 0xc1u8 && code[off + ml + 2] == 0x7au8 && code[off + ml + 3] == 0x7fu8
                && code[off + ml + 4] == spec_modrm_byte(dk, 4u8, REG_R11)
                && (dk != 1u8 || code[off + ml + 5] == ld as u8)
                && (dk != 2u8 || (code[off + ml + 5] == (ld & 0xffu32) as u8 && code[off + ml + 6] == ((ld >> 8u32) & 0xffu32) as u8 && code[off + ml + 7] == ((ld >> 16u32) & 0xffu32) as u8 && code[off + ml + 8] == ((ld >> 24u32) & 0xffu32) as u8))
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add((off + 2 * (if col == 0 && row == 0 { 5int } else if col < 2 { 6int } else { 9int })) as u64),
        spec_perms_eq(s0, s2),
        spec_mem_eq_outside(s_base.mem, s2.mem, out_p, 512),
        spec_mem_eq_outside(s0.mem, s2.mem, (out_p as int + col * 64 + row * 16) as u64, 16),
        forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s2, k) == spec_ymm(s0, k),
        forall|bi: int| 0 <= bi < 16 ==>
            #[trigger] s2.mem[(out_p as int + col * 64 + row * 16 + bi) as u64]
                == (s_base.mem[(in_p as int + col * 64 + row * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(w0[col], w1[col], w2[col], w3[col])[bi]),
{
    let ld = (row * 0x10 + col * 0x40) as u32;
    let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
    let ml: int = if dk == 0u8 { 5 } else if dk == 1u8 { 6 } else { 9 };
    let in_lo = (in_p as int + ld as int) as u64;
    let out_lo = (out_p as int + ld as int) as u64;
    let s1 = lemma_cc_transpose_col_lo_xor(code, code_base, exts[idx as int], s_base, s0, off, row, col, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let s2 = lemma_cc_transpose_col_store16(code, code_base, exts[(idx + 1) as int], s_base, s1, off + ml, out_p, in_lo, out_lo, dk, ld, w0[col], w1[col], w2[col], w3[col]);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_hi_ext(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s2: SpecConcreteState,
    off: int,
    col: int,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s3: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + 6 <= code.len(),
        spec_ymm(s2, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
        code[off] == 0xc4u8 && code[off + 1] == 0xe3u8 && code[off + 2] == 0x7du8 && code[off + 3] == 0x39u8
            && code[off + 4] == spec_modrm_byte(3u8, col as u8, 4u8) && code[off + 5] == 0x01u8,
    ensures
        spec_step_bytes(code, code_base, ext, s2) == Some(s3),
        s3.regs == s2.regs && s3.mem == s2.mem && s3.ymm.len() == 512,
        s3.rip == code_base.wrapping_add((off + 6) as u64),
        spec_perms_eq(s2, s3),
        forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s3, k) == spec_ymm(s2, k),
        forall|bi: int| 0 <= bi < 16 ==>
            spec_read_ymm_concrete(s3.ymm, 4u8)[bi]
                == spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi],
{
    let cu = col as u8;
    lemma_cc_vex_bits();
    lemma_decode_vex3_vextracti128_rr(code, off, s2.rip, 4u8, cu, 1u8);
    let s3 = lemma_step_vextracti128_rr(code, code_base, ext, s2, 6usize, 4u8, cu, 1u8);
    let ext_v = Seq::new(32, |i: int| if i < 16 { spec_read_ymm_concrete(s2.ymm, cu)[(if (1u8 & 1u8) != 0u8 { 16int } else { 0int }) + i] } else { 0u8 });
    assert((1u8 & 1u8) == 1u8) by (bit_vector);
    lemma_read_write_ymm_same(s2.ymm, 4u8, ext_v);
    assert forall|k: u8| 0 <= k < 4u8 implies spec_ymm(s3, k) == spec_ymm(s2, k) by {
        lemma_read_write_ymm_diff(s2.ymm, 4u8, k, ext_v);
    };
    assert forall|bi: int| 0 <= bi < 16 implies
        spec_read_ymm_concrete(s3.ymm, 4u8)[bi]
            == spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi] by {
        assert(spec_read_ymm_concrete(s2.ymm, cu) == spec_ymm(s2, cu));
        assert(spec_read_ymm_concrete(s3.ymm, 4u8)[bi] == ext_v[bi]);
        assert(ext_v[bi] == spec_read_ymm_concrete(s2.ymm, cu)[16 + bi]);
        let wi = bi / 4;
        let bj = bi % 4;
        let full = seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]];
        assert(spec_words8_to_ymm(full)[16 + bi] == spec_u32_byte(full[4 + wi], bj));
        if wi == 0 {
            assert(spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi] == spec_u32_byte(w0[4 + col], bj));
        } else if wi == 1 {
            assert(spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi] == spec_u32_byte(w1[4 + col], bj));
        } else if wi == 2 {
            assert(spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi] == spec_u32_byte(w2[4 + col], bj));
        } else {
            assert(spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi] == spec_u32_byte(w3[4 + col], bj));
        }
    };
    s3
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_hi_vpxor(
    code: Seq<u8>,
    code_base: u64,
    ext: ExtStepInput,
    s_base: SpecConcreteState,
    s3: SpecConcreteState,
    off: int,
    row: int,
    col: int,
    in_p: u64,
    out_p: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s4: SpecConcreteState)
    requires
        code.len() == CHACHA20_LEN,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4 && 0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        s3.regs.len() == 128 && s3.ymm.len() == 512,
        s3.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + 9 <= code.len(),
        spec_reg64(s3, REG_R9) == in_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s_base, in_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_mem_eq_outside(s_base.mem, s3.mem, out_p, 512),
        spec_perms_eq(s_base, s3),
        forall|bi: int| 0 <= bi < 16 ==>
            spec_read_ymm_concrete(s3.ymm, 4u8)[bi]
                == spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi],
        ({
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            code[off] == 0xc4u8 && code[off + 1] == 0xc1u8 && code[off + 2] == 0x59u8 && code[off + 3] == 0xefu8
                && code[off + 4] == spec_modrm_byte(2u8, 4u8, REG_R9)
                && code[off + 5] == (hd & 0xffu32) as u8 && code[off + 6] == ((hd >> 8u32) & 0xffu32) as u8
                && code[off + 7] == ((hd >> 16u32) & 0xffu32) as u8 && code[off + 8] == ((hd >> 24u32) & 0xffu32) as u8
        }),
    ensures
        ({
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            let in_hi = (in_p as int + hd as int) as u64;
            spec_step_bytes(code, code_base, ext, s3) == Some(s4)
                && s4.regs == s3.regs && s4.mem == s3.mem && s4.ymm.len() == 512
                && s4.rip == code_base.wrapping_add((off + 9) as u64)
                && spec_perms_eq(s3, s4)
                && (forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s4, k) == spec_ymm(s3, k))
                && (forall|bi: int| 0 <= bi < 16 ==>
                    spec_read_ymm_concrete(s4.ymm, 4u8)[bi]
                        == (s_base.mem[(in_hi as int + bi) as u64]
                            ^ spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi]))
        }),
{
    let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
    let in_hi = (in_p as int + hd as int) as u64;
    lemma_sext_u32_small_eq(hd);
    assert((0xc1u8 & 0x1fu8) == 1u8 && (0x59u8 & 0x03u8) == 1u8 && (0x59u8 & 0x04u8) == 0u8
        && (((0x59u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 4u8
        && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8) by (bit_vector);
    lemma_cc_vex_bits();
    assert(in_p.wrapping_add(hd as u64) == in_hi);
    lemma_mem_bytes_eq_of_outside(s_base.mem, s3.mem, out_p, 512, in_hi, 16);
    lemma_mem_range_readable_subrange(s3, in_p, 512, in_hi, 16);
    lemma_decode_vex3_bin_rm_base(code, off, s3.rip, 0xc1u8, 0x59u8, 0xefu8, SimdAluOp::Vpxor, false, 4u8, 4u8, REG_R9, 2u8, hd);
    let s4 = lemma_step_simd_bin_rm(code, code_base, ext, s3, 9usize, SimdAluOp::Vpxor, false, 4u8, 4u8, REG_R9, hd as i64, in_hi);
    let mv_hi = Seq::new(32, |i: int| if i < 16 { s3.mem[(in_hi as int + i) as u64] } else { 0u8 });
    let xor_hi = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 4u8), mv_hi), false);
    assert(mv_hi =~= Seq::new(32, |i: int| if i < (if false { 32int } else { 16int }) { s3.mem[(in_hi as int + i) as u64] } else { 0u8 }));
    lemma_read_write_ymm_same(s3.ymm, 4u8, xor_hi);
    lemma_cc_vpxor_mem_xmm(spec_read_ymm_concrete(s3.ymm, 4u8), mv_hi, w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]);
    assert forall|k: u8| 0 <= k < 4u8 implies spec_ymm(s4, k) == spec_ymm(s3, k) by {
        lemma_read_write_ymm_diff(s3.ymm, 4u8, k, xor_hi);
    };
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col_hi_xor(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_base: SpecConcreteState,
    s2: SpecConcreteState,
    off: int,
    row: int,
    col: int,
    in_p: u64,
    out_p: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s4: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4 && 0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 2,
        s2.regs.len() == 128 && s2.ymm.len() == 512,
        s2.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + 15 <= code.len(),
        spec_reg64(s2, REG_R9) == in_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s_base, in_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_mem_eq_outside(s_base.mem, s2.mem, out_p, 512),
        spec_perms_eq(s_base, s2),
        spec_ymm(s2, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
        ({
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            code[off] == 0xc4u8 && code[off + 1] == 0xe3u8 && code[off + 2] == 0x7du8 && code[off + 3] == 0x39u8
                && code[off + 4] == spec_modrm_byte(3u8, col as u8, 4u8) && code[off + 5] == 0x01u8
                && code[off + 6] == 0xc4u8 && code[off + 7] == 0xc1u8 && code[off + 8] == 0x59u8 && code[off + 9] == 0xefu8
                && code[off + 10] == spec_modrm_byte(2u8, 4u8, REG_R9)
                && code[off + 11] == (hd & 0xffu32) as u8 && code[off + 12] == ((hd >> 8u32) & 0xffu32) as u8
                && code[off + 13] == ((hd >> 16u32) & 0xffu32) as u8 && code[off + 14] == ((hd >> 24u32) & 0xffu32) as u8
        }),
    ensures
        ({
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            let in_hi = (in_p as int + hd as int) as u64;
            spec_exec_n_from(code, code_base, exts, idx, s2, 2) == Some(s4)
                && s4.regs == s2.regs && s4.mem == s2.mem && s4.ymm.len() == 512
                && s4.rip == code_base.wrapping_add((off + 15) as u64)
                && spec_perms_eq(s2, s4)
                && (forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s4, k) == spec_ymm(s2, k))
                && (forall|bi: int| 0 <= bi < 16 ==>
                    spec_read_ymm_concrete(s4.ymm, 4u8)[bi]
                        == (s_base.mem[(in_hi as int + bi) as u64]
                            ^ spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi]))
        }),
{
    let s3 = lemma_cc_transpose_col_hi_ext(code, code_base, exts[idx as int], s2, off, col, w0, w1, w2, w3);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s2, s3, 0);
    let s4 = lemma_cc_transpose_col_hi_vpxor(code, code_base, exts[(idx + 1) as int], s_base, s3, off + 6, row, col, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_snoc(code, code_base, exts, idx, s2, s3, s4, 1);
    s4
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_transpose_col(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_base: SpecConcreteState,
    s0: SpecConcreteState,
    off: int,
    row: int,
    col: int,
    in_p: u64,
    out_p: u64,
    w0: Seq<u32>,
    w1: Seq<u32>,
    w2: Seq<u32>,
    w3: Seq<u32>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        0 <= row < 4 && 0 <= col < 4,
        w0.len() == 8 && w1.len() == 8 && w2.len() == 8 && w3.len() == 8,
        exts.len() >= idx + 5,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        off >= 0 && off + 2 * (if col == 0 && row == 0 { 5int } else if col < 2 { 6int } else { 9int }) + 24 <= code.len(),
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R11) == out_p,
        in_p as nat + 512 <= u64::MAX as nat + 1,
        out_p as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s_base, in_p, 512),
        spec_mem_range_writable_ns(s_base, out_p, 512),
        spec_ranges_disjoint(out_p, 512, in_p, 512),
        spec_mem_eq_outside(s_base.mem, s0.mem, out_p, 512),
        spec_perms_eq(s_base, s0),
        spec_ymm(s0, col as u8) == spec_words8_to_ymm(seq![w0[col], w1[col], w2[col], w3[col], w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]]),
        ({
            let ld = (row * 0x10 + col * 0x40) as u32;
            let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
            let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
            let ml: int = if dk == 0u8 { 5 } else if dk == 1u8 { 6 } else { 9 };
            let b2 = (0x79u8 - (col * 8) as u8);
            code[off] == 0xc4u8 && code[off + 1] == 0xc1u8 && code[off + 2] == b2 && code[off + 3] == 0xefu8
                && code[off + 4] == spec_modrm_byte(dk, 4u8, REG_R9)
                && (dk != 1u8 || code[off + 5] == ld as u8)
                && (dk != 2u8 || (code[off + 5] == (ld & 0xffu32) as u8 && code[off + 6] == ((ld >> 8u32) & 0xffu32) as u8 && code[off + 7] == ((ld >> 16u32) & 0xffu32) as u8 && code[off + 8] == ((ld >> 24u32) & 0xffu32) as u8))
                && code[off + ml] == 0xc4u8 && code[off + ml + 1] == 0xc1u8 && code[off + ml + 2] == 0x7au8 && code[off + ml + 3] == 0x7fu8
                && code[off + ml + 4] == spec_modrm_byte(dk, 4u8, REG_R11)
                && (dk != 1u8 || code[off + ml + 5] == ld as u8)
                && (dk != 2u8 || (code[off + ml + 5] == (ld & 0xffu32) as u8 && code[off + ml + 6] == ((ld >> 8u32) & 0xffu32) as u8 && code[off + ml + 7] == ((ld >> 16u32) & 0xffu32) as u8 && code[off + ml + 8] == ((ld >> 24u32) & 0xffu32) as u8))
                && code[off + 2 * ml] == 0xc4u8 && code[off + 2 * ml + 1] == 0xe3u8 && code[off + 2 * ml + 2] == 0x7du8 && code[off + 2 * ml + 3] == 0x39u8
                && code[off + 2 * ml + 4] == spec_modrm_byte(3u8, col as u8, 4u8) && code[off + 2 * ml + 5] == 0x01u8
                && code[off + 2 * ml + 6] == 0xc4u8 && code[off + 2 * ml + 7] == 0xc1u8 && code[off + 2 * ml + 8] == 0x59u8 && code[off + 2 * ml + 9] == 0xefu8
                && code[off + 2 * ml + 10] == spec_modrm_byte(2u8, 4u8, REG_R9)
                && code[off + 2 * ml + 11] == (hd & 0xffu32) as u8 && code[off + 2 * ml + 12] == ((hd >> 8u32) & 0xffu32) as u8
                && code[off + 2 * ml + 13] == ((hd >> 16u32) & 0xffu32) as u8 && code[off + 2 * ml + 14] == ((hd >> 24u32) & 0xffu32) as u8
                && code[off + 2 * ml + 15] == 0xc4u8 && code[off + 2 * ml + 16] == 0xc1u8 && code[off + 2 * ml + 17] == 0x7au8 && code[off + 2 * ml + 18] == 0x7fu8
                && code[off + 2 * ml + 19] == spec_modrm_byte(2u8, 4u8, REG_R11)
                && code[off + 2 * ml + 20] == (hd & 0xffu32) as u8 && code[off + 2 * ml + 21] == ((hd >> 8u32) & 0xffu32) as u8
                && code[off + 2 * ml + 22] == ((hd >> 16u32) & 0xffu32) as u8 && code[off + 2 * ml + 23] == ((hd >> 24u32) & 0xffu32) as u8
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs == s0.regs && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 2 * (if col == 0 && row == 0 { 5int } else if col < 2 { 6int } else { 9int }) + 24) as u64),
        spec_perms_eq(s0, s),
        spec_mem_eq_outside(s_base.mem, s.mem, out_p, 512),
        forall|a: u64|
            !((out_p as int + col * 64 + row * 16) <= (a as int) && (a as int) < (out_p as int + col * 64 + row * 16 + 16))
                && !((out_p as int + (4 + col) * 64 + row * 16) <= (a as int) && (a as int) < (out_p as int + (4 + col) * 64 + row * 16 + 16))
                ==> s.mem[a] == s0.mem[a],
        forall|k: u8| 0 <= k < 4u8 ==> spec_ymm(s, k) == spec_ymm(s0, k),
        forall|bi: int| 0 <= bi < 16 ==>
            #[trigger] s.mem[(out_p as int + col * 64 + row * 16 + bi) as u64]
                == (s_base.mem[(in_p as int + col * 64 + row * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(w0[col], w1[col], w2[col], w3[col])[bi]),
        forall|bi: int| 0 <= bi < 16 ==>
            #[trigger] s.mem[(out_p as int + (4 + col) * 64 + row * 16 + bi) as u64]
                == (s_base.mem[(in_p as int + (4 + col) * 64 + row * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col])[bi]),
{
    let hd = (0x100 + row * 0x10 + col * 0x40) as u32;
    let dk: u8 = if col == 0 && row == 0 { 0u8 } else if col < 2 { 1u8 } else { 2u8 };
    let ml: int = if dk == 0u8 { 5 } else if dk == 1u8 { 6 } else { 9 };
    let in_hi = (in_p as int + hd as int) as u64;
    let out_hi = (out_p as int + hd as int) as u64;
    let s2 = lemma_cc_transpose_col_lo(code, code_base, exts, idx, s_base, s0, off, row, col, in_p, out_p, w0, w1, w2, w3);
    let s4 = lemma_cc_transpose_col_hi_xor(code, code_base, exts, idx + 2, s_base, s2, off + 2 * ml, row, col, in_p, out_p, w0, w1, w2, w3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    let s5 = lemma_cc_transpose_col_store16(code, code_base, exts[(idx + 4) as int], s_base, s4, off + 2 * ml + 15, out_p, in_hi, out_hi, 2u8, hd, w0[4 + col], w1[4 + col], w2[4 + col], w3[4 + col]);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    s5
}

/// Advance pointers, edx += 8, ctr_vec += 8, cmp r10, 0x200; jae 0x242 (`0xa55..0xa95`, `9` insts).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_advance(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    tr3: SpecConcreteState,
    in_b: u64,
    out_b: u64,
    left: nat,
    ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (a9: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        512 <= left <= 0x1000_0000,
        exts.len() >= idx + 9,
        tr3.regs.len() == 128 && tr3.ymm.len() == 512,
        tr3.rip == code_base.wrapping_add(0xa55u64),
        spec_reg64(tr3, REG_RSP) == frame,
        (spec_reg64(tr3, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_reg64(tr3, REG_R9) == in_b,
        spec_reg64(tr3, REG_R10) == left as u64,
        spec_reg64(tr3, REG_R11) == out_b,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        in_b as nat + 512 <= u64::MAX as nat + 1,
        out_b as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(tr3, frame, 1392nat),
        spec_mem_range_writable_ns(tr3, frame, 1384nat),
        key.len() == 32 && nonce.len() == 12,
        spec_mem_bytes(tr3.mem, (frame + 0x220) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, ctr, nonce)[12]),
        spec_mem_bytes(tr3.mem, (frame + 0x2e0) as u64, 32) == spec_words8_to_ymm(spec_u32_broadcast8(8u32)),
    ensures
        ({
            let cont = left >= 1024;
            spec_exec_n_from(code, code_base, exts, idx, tr3, 9) == Some(a9)
                && a9.regs.len() == 128 && a9.ymm.len() == 512
                && a9.rip == code_base.wrapping_add(if cont { 0x242u64 } else { 0xa95u64 })
                && spec_perms_eq(tr3, a9)
                && spec_reg64(a9, REG_RSP) == frame
                && (spec_reg64(a9, REG_RDX) & 0xffff_ffffu64) == ctr.wrapping_add(8u32) as u64
                && spec_reg64(a9, REG_R9) == in_b.wrapping_add(512u64)
                && spec_reg64(a9, REG_R10) == (left - 512) as u64
                && spec_reg64(a9, REG_R11) == out_b.wrapping_add(512u64)
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
                    spec_reg64(a9, r) == spec_reg64(tr3, r))
                && spec_mem_eq_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32)
                && spec_mem_bytes(a9.mem, (frame + 0x220) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, ctr.wrapping_add(8u32), nonce)[12])
        }),
{
    let st_init = spec_cc_init8_state(key, ctr, nonce);
    let cont = left >= 1024;
    lemma_cc_vex_bits();
    assert(
        code[0xa55] == 0x49u8 && code[0xa56] == 0x81u8 && code[0xa57] == 0xc1u8 && code[0xa58] == 0x00u8 && code[0xa59] == 0x02u8 && code[0xa5a] == 0x00u8 && code[0xa5b] == 0x00u8 && code[0xa5c] == 0x49u8 && code[0xa5d] == 0x81u8 && code[0xa5e] == 0xc3u8 && code[0xa5f] == 0x00u8 && code[0xa60] == 0x02u8
        && code[0xa61] == 0x00u8 && code[0xa62] == 0x00u8 && code[0xa63] == 0x49u8 && code[0xa64] == 0x81u8 && code[0xa65] == 0xeau8 && code[0xa66] == 0x00u8 && code[0xa67] == 0x02u8 && code[0xa68] == 0x00u8 && code[0xa69] == 0x00u8 && code[0xa6a] == 0x83u8 && code[0xa6b] == 0xc2u8 && code[0xa6c] == 0x08u8
        && code[0xa6d] == 0xc5u8 && code[0xa6e] == 0xfeu8 && code[0xa6f] == 0x6fu8 && code[0xa70] == 0x84u8 && code[0xa71] == 0x24u8 && code[0xa72] == 0x20u8 && code[0xa73] == 0x02u8 && code[0xa74] == 0x00u8 && code[0xa75] == 0x00u8 && code[0xa76] == 0xc5u8 && code[0xa77] == 0xfdu8 && code[0xa78] == 0xfeu8
        && code[0xa79] == 0x84u8 && code[0xa7a] == 0x24u8 && code[0xa7b] == 0xe0u8 && code[0xa7c] == 0x02u8 && code[0xa7d] == 0x00u8 && code[0xa7e] == 0x00u8 && code[0xa7f] == 0xc5u8 && code[0xa80] == 0xfeu8 && code[0xa81] == 0x7fu8 && code[0xa82] == 0x84u8 && code[0xa83] == 0x24u8 && code[0xa84] == 0x20u8
        && code[0xa85] == 0x02u8 && code[0xa86] == 0x00u8 && code[0xa87] == 0x00u8 && code[0xa88] == 0x49u8 && code[0xa89] == 0x81u8 && code[0xa8a] == 0xfau8 && code[0xa8b] == 0x00u8 && code[0xa8c] == 0x02u8 && code[0xa8d] == 0x00u8 && code[0xa8e] == 0x00u8 && code[0xa8f] == 0x0fu8 && code[0xa90] == 0x83u8
        && code[0xa91] == 0xadu8 && code[0xa92] == 0xf7u8 && code[0xa93] == 0xffu8 && code[0xa94] == 0xffu8
    );
    assert((0x200u32 & 0xffu32) as u8 == 0x00u8 && ((0x200u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x200u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x200u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x220u32 & 0xffu32) as u8 == 0x20u8 && ((0x220u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x220u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x220u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0x2e0u32 & 0xffu32) as u8 == 0xe0u8 && ((0x2e0u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2e0u32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((0x2e0u32 >> 24u32) & 0xffu32) as u8 == 0u8
        && (0xffff_f7adu32 & 0xffu32) as u8 == 0xadu8 && ((0xffff_f7adu32 >> 8u32) & 0xffu32) as u8 == 0xf7u8
        && ((0xffff_f7adu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xffff_f7adu32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_cc_sext_u32_neg_eq(0xffff_f7adu32, -0x853i64);
    assert((-0x853i64) as u64 == 0xffff_ffff_ffff_f7adu64) by (bit_vector);
    assert(code_base.wrapping_add(0xa8fu64).wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_f7adu64) == code_base.wrapping_add(0x242u64)) by (bit_vector);
    assert((0x80u8 | 3u8) == 0x83u8 && (3u8 & 0xfu8) == 3u8) by (bit_vector);
    let a1 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0xa55int, exts[idx as int], tr3, REG_R9, false, 0x200u32);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, tr3, a1, 0);
    let a2 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0xa5cint, exts[(idx + 1) as int], a1, REG_R11, false, 0x200u32);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a1, a2, 1);
    let a3 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0xa63int, exts[(idx + 2) as int], a2, REG_R10, true, 0x200u32);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a2, a3, 2);
    let a4 = lemma_decode_step_add_r32_imm8(code, code_base, 0xa6aint, exts[(idx + 3) as int], a3, REG_RDX, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a3, a4, 3);
    lemma_sext_u32_small_eq(0x220u32);
    lemma_sext_u32_small_eq(0x2e0u32);
    assert(spec_reg64(a4, REG_RSP) == frame);
    assert(frame.wrapping_add(0x220u64) == (frame + 0x220) as u64 && frame.wrapping_add(0x2e0u64) == (frame + 0x2e0) as u64);
    lemma_mem_range_readable_subrange(a4, frame, 1392nat, (frame + 0x220) as u64, 32);
    lemma_mem_range_readable_subrange(a4, frame, 1392nat, (frame + 0x2e0) as u64, 32);
    lemma_mem_range_writable_subrange(a4, frame, 1384nat, (frame + 0x220) as u64, 32);
    lemma_mem_range_no_sink_subrange(a4, frame, 1384nat, (frame + 0x220) as u64, 32);
    lemma_decode_vex2_vmovdqu_load_rsp(code, 0xa6dint, a4.rip, true, 0u8, 2u8, 0x220u32);
    let a5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], a4, 9usize, true, 0u8, REG_RSP, 0x220i64, (frame + 0x220) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a4, a5, 4);
    lemma_decode_vex2_bin_rm_rsp(code, 0xa76int, a5.rip, 0xfeu8, SimdAluOp::Vpaddd, true, 0u8, 0u8, 2u8, 0x2e0u32);
    let a6 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 5) as int], a5, 9usize, SimdAluOp::Vpaddd, true, 0u8, 0u8, REG_RSP, 0x2e0i64, (frame + 0x2e0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a5, a6, 5);
    lemma_vpaddd_8(st_init[12], spec_u32_broadcast8(8u32));
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0xa7fint, a6.rip, true, 0u8, 2u8, 0x220u32);
    let a7 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 6) as int], a6, 9usize, true, REG_RSP, 0x220i64, 0u8, (frame + 0x220) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a6, a7, 6);
    let a8 = lemma_decode_step_cmp_r64_imm(code, code_base, 0xa88int, exts[(idx + 7) as int], a7, REG_R10, 0x200u32, true);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a7, a8, 7);
    assert(spec_reg64(a7, REG_R10) == (left - 512) as u64);
    assert(a8.flags.cf == ((left - 512) < 512));
    assert(uws_x86_ct::isa::model::spec_eval_cond(a8.flags, 3u8) == cont);
    let a9 = lemma_decode_step_jcc(code, code_base, 0xa8fint, exts[(idx + 8) as int], a8, 3u8, true, 0xffff_f7adu32, 0x242int, cont);
    lemma_exec_snoc(code, code_base, exts, idx, tr3, a8, a9, 8);
    assert((spec_reg64(a9, REG_RDX) & 0xffff_ffffu64) == ctr.wrapping_add(8u32) as u64) by {
        let s0_rdx = spec_reg64(tr3, REG_RDX);
        let a4_rdx = spec_reg64(a4, REG_RDX);
        assert((a4_rdx & 0xffff_ffffu64) == ctr.wrapping_add(8u32) as u64) by (bit_vector)
            requires (s0_rdx & 0xffff_ffffu64) == ctr as u64,
                     a4_rdx == (s0_rdx as u32).wrapping_add(8u32) as u64;
    };
    assert(spec_mem_bytes(a9.mem, (frame + 0x220) as u64, 32) == spec_words8_to_ymm(spec_cc_init8_state(key, ctr.wrapping_add(8u32), nonce)[12])) by {
        let sum8 = Seq::new(8, |l: int| spec_u32_add(st_init[12][l], spec_u32_broadcast8(8u32)[l]));
        assert forall|l: int| 0 <= l < 8 implies sum8[l] == spec_cc_init8_state(key, ctr.wrapping_add(8u32), nonce)[12][l] by {
            let lu = l as u32;
            assert(ctr.wrapping_add(lu).wrapping_add(8u32) == ctr.wrapping_add(8u32).wrapping_add(lu)) by (bit_vector);
        };
        assert(sum8 =~= spec_cc_init8_state(key, ctr.wrapping_add(8u32), nonce)[12]);
        assert(spec_mem_bytes(a9.mem, (frame + 0x220) as u64, 32) =~= spec_words8_to_ymm(sum8));
    };
    a9
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_stream_byte_from_add(
    key: Seq<u8>,
    ctr: u32,
    start_ctr: u32,
    nonce: Seq<u8>,
    done: nat,
    k: int,
    st_init: Seq<Seq<u32>>,
    st_add: Seq<Seq<u32>>,
)
    requires
        done <= 0x1000_0000,
        done % 512 == 0,
        0 <= k < 512,
        ctr == start_ctr.wrapping_add((done / 64) as u32),
        key.len() == 32 && nonce.len() == 12,
        st_init == spec_cc_init8_state(key, ctr, nonce),
        st_add.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st_add[r]).len() == 8,
        forall|r: int, l: int| 0 <= r < 16 && 0 <= l < 8 ==>
            st_add[r][l] == spec_u32_add(spec_dr8_iter(st_init, 10)[r][l], st_init[r][l]),
    ensures
        ({
            let lane = k / 64;
            let row = (k % 64) / 16;
            let bi = k % 16;
            spec_words4_to_xmm(st_add[row * 4][lane], st_add[row * 4 + 1][lane], st_add[row * 4 + 2][lane], st_add[row * 4 + 3][lane])[bi]
                == spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)
        }),
{
    let lane = k / 64;
    let row = (k % 64) / 16;
    let bi = k % 16;
    let blk_off = (done / 64) as u32;
    let lu = lane as u32;
    lemma_cc_init8_state_lane(key, ctr, nonce, lane);
    lemma_dr8_iter_matches_rounds(st_init, 0, lane);
    assert(ctr.wrapping_add(lu) == spec_u32_wrapping_add(start_ctr, (done / 64) as int + lane)) by {
        assert(start_ctr.wrapping_add(blk_off).wrapping_add(lu) == start_ctr.wrapping_add(blk_off.wrapping_add(lu))) by (bit_vector);
        assert((done as int + k) / 64 == (done / 64) as int + lane);
    };
    let init_l = spec_chacha20_init(key, ctr.wrapping_add(lu), nonce);
    let wf_l = spec_chacha20_rounds_from(init_l, 0);
    assert(wf_l.len() == 16 && init_l.len() == 16) by {
        reveal(spec_chacha20_rounds_from);
        reveal(spec_chacha20_double_round);
        reveal(spec_quarter_round);
    };
    let w_idx = row * 4 + bi / 4;
    let b_idx = bi % 4;
    let sum_w = spec_u32_add(wf_l[w_idx], init_l[w_idx]);
    assert(st_add[w_idx][lane] == sum_w);
    lemma_cc_u32_byte_eq_le_byte(sum_w, b_idx);
    assert((done as int + k) / 64 == (done / 64) as int + lane);
    assert((done as int + k) % 64 == row * 16 + bi);
}

proof fn lemma_cc_loop8_transpose_byte(
    m_ff: Map<u64, u8>,
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    m3: Map<u64, u8>,
    in_b: u64,
    out_b: u64,
    k: int,
    st_add: Seq<Seq<u32>>,
)
    requires
        0 <= k < 512,
        st_add.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st_add[r]).len() == 8,
        in_b as nat + 512 <= u64::MAX as nat + 1,
        out_b as nat + 512 <= u64::MAX as nat + 1,
        spec_ranges_disjoint(out_b, 512, in_b, 512),
        spec_mem_eq_outside(m_ff, m0, out_b, 512),
        spec_mem_eq_outside(m_ff, m1, out_b, 512),
        spec_mem_eq_outside(m_ff, m2, out_b, 512),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m0[(out_b as int + lane * 64 + 0 * 16 + bi) as u64]
                == (m_ff[(in_b as int + lane * 64 + 0 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[0][lane], st_add[1][lane], st_add[2][lane], st_add[3][lane])[bi]),
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 1 && 0 <= bi < 16 ==>
            #[trigger] m1[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m0[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 2 && 0 <= bi < 16 ==>
            #[trigger] m2[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m1[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 3 && 0 <= bi < 16 ==>
            #[trigger] m3[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m2[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m1[(out_b as int + lane * 64 + 1 * 16 + bi) as u64]
                == (m0[(in_b as int + lane * 64 + 1 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[4][lane], st_add[5][lane], st_add[6][lane], st_add[7][lane])[bi]),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m2[(out_b as int + lane * 64 + 2 * 16 + bi) as u64]
                == (m1[(in_b as int + lane * 64 + 2 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[8][lane], st_add[9][lane], st_add[10][lane], st_add[11][lane])[bi]),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m3[(out_b as int + lane * 64 + 3 * 16 + bi) as u64]
                == (m2[(in_b as int + lane * 64 + 3 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[12][lane], st_add[13][lane], st_add[14][lane], st_add[15][lane])[bi]),
    ensures
        ({
            let lane = k / 64;
            let row = (k % 64) / 16;
            let bi = k % 16;
            m3[(out_b as int + k) as u64]
                == (m_ff[(in_b as int + k) as u64]
                    ^ spec_words4_to_xmm(st_add[row * 4][lane], st_add[row * 4 + 1][lane], st_add[row * 4 + 2][lane], st_add[row * 4 + 3][lane])[bi])
        }),
{
    let lane = k / 64;
    let row = (k % 64) / 16;
    let bi = k % 16;
    assert(k == lane * 64 + row * 16 + bi);
    if row == 0 {
        assert(m3[(out_b as int + lane * 64 + 0 * 16 + bi) as u64] == m2[(out_b as int + lane * 64 + 0 * 16 + bi) as u64]);
        assert(m2[(out_b as int + lane * 64 + 0 * 16 + bi) as u64] == m1[(out_b as int + lane * 64 + 0 * 16 + bi) as u64]);
        assert(m1[(out_b as int + lane * 64 + 0 * 16 + bi) as u64] == m0[(out_b as int + lane * 64 + 0 * 16 + bi) as u64]);
        assert(m0[(out_b as int + lane * 64 + 0 * 16 + bi) as u64] == (m_ff[(in_b as int + lane * 64 + 0 * 16 + bi) as u64] ^ spec_words4_to_xmm(st_add[0][lane], st_add[1][lane], st_add[2][lane], st_add[3][lane])[bi]));
    } else if row == 1 {
        assert(m3[(out_b as int + lane * 64 + 1 * 16 + bi) as u64] == m2[(out_b as int + lane * 64 + 1 * 16 + bi) as u64]);
        assert(m2[(out_b as int + lane * 64 + 1 * 16 + bi) as u64] == m1[(out_b as int + lane * 64 + 1 * 16 + bi) as u64]);
        assert(m1[(out_b as int + lane * 64 + 1 * 16 + bi) as u64] == (m0[(in_b as int + lane * 64 + 1 * 16 + bi) as u64] ^ spec_words4_to_xmm(st_add[4][lane], st_add[5][lane], st_add[6][lane], st_add[7][lane])[bi]));
        lemma_mem_bytes_eq_of_outside(m_ff, m0, out_b, 512, (in_b as int + k) as u64, 1);
    } else if row == 2 {
        assert(m3[(out_b as int + lane * 64 + 2 * 16 + bi) as u64] == m2[(out_b as int + lane * 64 + 2 * 16 + bi) as u64]);
        assert(m2[(out_b as int + lane * 64 + 2 * 16 + bi) as u64] == (m1[(in_b as int + lane * 64 + 2 * 16 + bi) as u64] ^ spec_words4_to_xmm(st_add[8][lane], st_add[9][lane], st_add[10][lane], st_add[11][lane])[bi]));
        lemma_mem_bytes_eq_of_outside(m_ff, m1, out_b, 512, (in_b as int + k) as u64, 1);
    } else {
        assert(m3[(out_b as int + lane * 64 + 3 * 16 + bi) as u64] == (m2[(in_b as int + lane * 64 + 3 * 16 + bi) as u64] ^ spec_words4_to_xmm(st_add[12][lane], st_add[13][lane], st_add[14][lane], st_add[15][lane])[bi]));
        lemma_mem_bytes_eq_of_outside(m_ff, m2, out_b, 512, (in_b as int + k) as u64, 1);
    }
}

/// All 4 transpose rows (`0x6d7..0xa55`, `128` insts) + 512-byte XOR proof.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_transpose_bytes(
    m_ff: Map<u64, u8>,
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    m3: Map<u64, u8>,
    in_b: u64,
    out_b: u64,
    ctr: u32,
    start_ctr: u32,
    done: nat,
    key: Seq<u8>,
    nonce: Seq<u8>,
    st_init: Seq<Seq<u32>>,
    st_add: Seq<Seq<u32>>,
)
    requires
        done <= 0x1000_0000,
        done % 512 == 0,
        ctr == start_ctr.wrapping_add((done / 64) as u32),
        key.len() == 32 && nonce.len() == 12,
        st_init == spec_cc_init8_state(key, ctr, nonce),
        st_add.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st_add[r]).len() == 8,
        forall|r: int, l: int| 0 <= r < 16 && 0 <= l < 8 ==>
            st_add[r][l] == spec_u32_add(spec_dr8_iter(st_init, 10)[r][l], st_init[r][l]),
        in_b as nat + 512 <= u64::MAX as nat + 1,
        out_b as nat + 512 <= u64::MAX as nat + 1,
        spec_ranges_disjoint(out_b, 512, in_b, 512),
        spec_mem_eq_outside(m_ff, m0, out_b, 512),
        spec_mem_eq_outside(m_ff, m1, out_b, 512),
        spec_mem_eq_outside(m_ff, m2, out_b, 512),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m0[(out_b as int + lane * 64 + 0 * 16 + bi) as u64]
                == (m_ff[(in_b as int + lane * 64 + 0 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[0][lane], st_add[1][lane], st_add[2][lane], st_add[3][lane])[bi]),
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 1 && 0 <= bi < 16 ==>
            #[trigger] m1[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m0[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 2 && 0 <= bi < 16 ==>
            #[trigger] m2[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m1[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, r: int, bi: int| 0 <= lane < 8 && 0 <= r < 4 && r != 3 && 0 <= bi < 16 ==>
            #[trigger] m3[(out_b as int + lane * 64 + r * 16 + bi) as u64]
                == m2[(out_b as int + lane * 64 + r * 16 + bi) as u64],
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m1[(out_b as int + lane * 64 + 1 * 16 + bi) as u64]
                == (m0[(in_b as int + lane * 64 + 1 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[4][lane], st_add[5][lane], st_add[6][lane], st_add[7][lane])[bi]),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m2[(out_b as int + lane * 64 + 2 * 16 + bi) as u64]
                == (m1[(in_b as int + lane * 64 + 2 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[8][lane], st_add[9][lane], st_add[10][lane], st_add[11][lane])[bi]),
        forall|lane: int, bi: int| 0 <= lane < 8 && 0 <= bi < 16 ==>
            #[trigger] m3[(out_b as int + lane * 64 + 3 * 16 + bi) as u64]
                == (m2[(in_b as int + lane * 64 + 3 * 16 + bi) as u64]
                    ^ spec_words4_to_xmm(st_add[12][lane], st_add[13][lane], st_add[14][lane], st_add[15][lane])[bi]),
    ensures
        forall|k: int| 0 <= k < 512 ==>
            #[trigger] m3[(out_b as int + k) as u64]
                == (m_ff[(in_b as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)),
{
    assert forall|k: int| 0 <= k < 512 implies
        #[trigger] m3[(out_b as int + k) as u64]
            == (m_ff[(in_b as int + k) as u64]
                ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
        lemma_cc_loop8_transpose_byte(m_ff, m0, m1, m2, m3, in_b, out_b, k, st_add);
        lemma_cc_stream_byte_from_add(key, ctr, start_ctr, nonce, done, k, st_init, st_add);
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_transpose(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    ff: SpecConcreteState,
    in_b: u64,
    out_b: u64,
    frame: u64,
    ctr: u32,
    start_ctr: u32,
    done: nat,
    key: Seq<u8>,
    nonce: Seq<u8>,
    st_init: Seq<Seq<u32>>,
    st_add: Seq<Seq<u32>>,
) -> (tr3: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        done <= 0x1000_0000,
        done % 512 == 0,
        ctr == start_ctr.wrapping_add((done / 64) as u32),
        key.len() == 32 && nonce.len() == 12,
        st_init == spec_cc_init8_state(key, ctr, nonce),
        st_add.len() == 16,
        forall|r: int| 0 <= r < 16 ==> (#[trigger] st_add[r]).len() == 8,
        forall|r: int, l: int| 0 <= r < 16 && 0 <= l < 8 ==>
            st_add[r][l] == spec_u32_add(spec_dr8_iter(st_init, 10)[r][l], st_init[r][l]),
        exts.len() >= idx + 128,
        ff.regs.len() == 128 && ff.ymm.len() == 512,
        ff.rip == code_base.wrapping_add(0x6d7u64),
        spec_reg64(ff, REG_RSP) == frame,
        spec_reg64(ff, REG_R9) == in_b,
        spec_reg64(ff, REG_R11) == out_b,
        frame as nat + 1392nat <= u64::MAX as nat + 1,
        in_b as nat + 512 <= u64::MAX as nat + 1,
        out_b as nat + 512 <= u64::MAX as nat + 1,
        spec_mem_range_readable(ff, frame, 1392nat),
        spec_mem_range_readable(ff, in_b, 512),
        spec_mem_range_writable_ns(ff, out_b, 512),
        spec_ranges_disjoint(out_b, 512, in_b, 512),
        spec_ranges_disjoint(out_b, 512, frame, 1384nat),
        forall|k: int| 0 <= k < 16 ==>
            #[trigger] spec_mem_bytes(ff.mem, (frame + 0x360 + k * 0x20) as u64, 32) == spec_words8_to_ymm(st_add[k]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, ff, 128) == Some(tr3),
        tr3.regs == ff.regs && tr3.ymm.len() == 512,
        tr3.rip == code_base.wrapping_add(0xa55u64),
        spec_perms_eq(ff, tr3),
        spec_mem_eq_outside(ff.mem, tr3.mem, out_b, 512),
        forall|k: int| 0 <= k < 512 ==>
            #[trigger] tr3.mem[(out_b as int + k) as u64]
                == (ff.mem[(in_b as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)),
{
    assert(spec_mem_bytes(ff.mem, (frame + 0x360 + 0 * 0x80) as u64, 32) == spec_mem_bytes(ff.mem, (frame + 0x360 + 0 * 0x20) as u64, 32));
    assert(spec_mem_bytes(ff.mem, (frame + 0x380 + 0 * 0x80) as u64, 32) == spec_mem_bytes(ff.mem, (frame + 0x360 + 1 * 0x20) as u64, 32));
    assert(spec_mem_bytes(ff.mem, (frame + 0x3a0 + 0 * 0x80) as u64, 32) == spec_mem_bytes(ff.mem, (frame + 0x360 + 2 * 0x20) as u64, 32));
    assert(spec_mem_bytes(ff.mem, (frame + 0x3c0 + 0 * 0x80) as u64, 32) == spec_mem_bytes(ff.mem, (frame + 0x360 + 3 * 0x20) as u64, 32));
    let tr0 = lemma_cc_transpose_row(code, code_base, exts, idx, ff, 0x6d7int, 0, in_b, out_b, frame, st_add[0], st_add[1], st_add[2], st_add[3]);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_mem_bytes(tr0.mem, (frame + 0x360 + k * 0x20) as u64, 32) == spec_words8_to_ymm(st_add[k]) by {
        lemma_mem_bytes_eq_of_outside(ff.mem, tr0.mem, out_b, 512, (frame + 0x360 + k * 0x20) as u64, 32);
    };
    assert(spec_mem_bytes(tr0.mem, (frame + 0x360 + 1 * 0x80) as u64, 32) == spec_mem_bytes(tr0.mem, (frame + 0x360 + 4 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr0.mem, (frame + 0x380 + 1 * 0x80) as u64, 32) == spec_mem_bytes(tr0.mem, (frame + 0x360 + 5 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr0.mem, (frame + 0x3a0 + 1 * 0x80) as u64, 32) == spec_mem_bytes(tr0.mem, (frame + 0x360 + 6 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr0.mem, (frame + 0x3c0 + 1 * 0x80) as u64, 32) == spec_mem_bytes(tr0.mem, (frame + 0x360 + 7 * 0x20) as u64, 32));
    let tr1 = lemma_cc_transpose_row(code, code_base, exts, idx + 32, tr0, 0x7b5int, 1, in_b, out_b, frame, st_add[4], st_add[5], st_add[6], st_add[7]);
    lemma_exec_seq(code, code_base, exts, idx, ff, tr0, tr1, 32, 32);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_mem_bytes(tr1.mem, (frame + 0x360 + k * 0x20) as u64, 32) == spec_words8_to_ymm(st_add[k]) by {
        lemma_mem_bytes_eq_of_outside(tr0.mem, tr1.mem, out_b, 512, (frame + 0x360 + k * 0x20) as u64, 32);
    };
    assert(spec_mem_bytes(tr1.mem, (frame + 0x360 + 2 * 0x80) as u64, 32) == spec_mem_bytes(tr1.mem, (frame + 0x360 + 8 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr1.mem, (frame + 0x380 + 2 * 0x80) as u64, 32) == spec_mem_bytes(tr1.mem, (frame + 0x360 + 9 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr1.mem, (frame + 0x3a0 + 2 * 0x80) as u64, 32) == spec_mem_bytes(tr1.mem, (frame + 0x360 + 10 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr1.mem, (frame + 0x3c0 + 2 * 0x80) as u64, 32) == spec_mem_bytes(tr1.mem, (frame + 0x360 + 11 * 0x20) as u64, 32));
    let tr2 = lemma_cc_transpose_row(code, code_base, exts, idx + 64, tr1, 0x895int, 2, in_b, out_b, frame, st_add[8], st_add[9], st_add[10], st_add[11]);
    lemma_exec_seq(code, code_base, exts, idx, ff, tr1, tr2, 64, 32);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_mem_bytes(tr2.mem, (frame + 0x360 + k * 0x20) as u64, 32) == spec_words8_to_ymm(st_add[k]) by {
        lemma_mem_bytes_eq_of_outside(tr1.mem, tr2.mem, out_b, 512, (frame + 0x360 + k * 0x20) as u64, 32);
    };
    assert(spec_mem_bytes(tr2.mem, (frame + 0x360 + 3 * 0x80) as u64, 32) == spec_mem_bytes(tr2.mem, (frame + 0x360 + 12 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr2.mem, (frame + 0x380 + 3 * 0x80) as u64, 32) == spec_mem_bytes(tr2.mem, (frame + 0x360 + 13 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr2.mem, (frame + 0x3a0 + 3 * 0x80) as u64, 32) == spec_mem_bytes(tr2.mem, (frame + 0x360 + 14 * 0x20) as u64, 32));
    assert(spec_mem_bytes(tr2.mem, (frame + 0x3c0 + 3 * 0x80) as u64, 32) == spec_mem_bytes(tr2.mem, (frame + 0x360 + 15 * 0x20) as u64, 32));
    let tr3 = lemma_cc_transpose_row(code, code_base, exts, idx + 96, tr2, 0x975int, 3, in_b, out_b, frame, st_add[12], st_add[13], st_add[14], st_add[15]);
    lemma_exec_seq(code, code_base, exts, idx, ff, tr2, tr3, 96, 32);
    lemma_mem_eq_outside_trans(ff.mem, tr0.mem, tr1.mem, out_b, 512);
    lemma_mem_eq_outside_trans(ff.mem, tr1.mem, tr2.mem, out_b, 512);
    lemma_mem_eq_outside_trans(ff.mem, tr2.mem, tr3.mem, out_b, 512);
    lemma_cc_loop8_transpose_bytes(ff.mem, tr0.mem, tr1.mem, tr2.mem, tr3.mem, in_b, out_b, ctr, start_ctr, done, key, nonce, st_init, st_add);
    tr3
}

/// Complete 8-block AVX2 loop (`0x242..0xa95`, `1,566` insts/iter) by induction on `orig_len - done`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_loop8_iter(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    in_ptr: u64,
    out_ptr: u64,
    done: nat,
    orig_len: nat,
    ctr: u32,
    start_ctr: u32,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        done + 512 <= orig_len,
        done <= 0x1000_0000,
        done % 512 == 0,
        orig_len <= 0x1000_0000,
        ctr == start_ctr.wrapping_add((done / 64) as u32),
        exts.len() >= idx + ((orig_len - done) / 512) * 1566,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x242u64),
        spec_reg64(s0, REG_RSP) == frame,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == ctr as u64,
        spec_reg64(s0, REG_R9) == in_ptr.wrapping_add(done as u64),
        spec_reg64(s0, REG_R10) == (orig_len - done) as u64,
        spec_reg64(s0, REG_R11) == out_ptr.wrapping_add(done as u64),
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        in_ptr as nat + orig_len <= u64::MAX as nat + 1,
        out_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_range_readable(s0, in_ptr, orig_len),
        spec_mem_range_writable_ns(s0, out_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, in_ptr, orig_len),
        spec_ranges_disjoint(out_ptr, orig_len, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, in_ptr, orig_len),
        key.len() == 32 && nonce.len() == 12,
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2e0) as u64, 32) == spec_words8_to_ymm(spec_u32_broadcast8(8u32)),
        forall|r: int| 0 <= r < 16 ==>
            spec_mem_bytes(s0.mem, (frame + 0xa0 + r * 0x20) as u64, 32)
                == spec_words8_to_ymm(#[trigger] spec_cc_init8_state(key, ctr, nonce)[r]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (((orig_len - done) / 512) * 1566) as nat) == Some(s),
        s.regs.len() == 128 && s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0xa95u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == frame,
        (spec_reg64(s, REG_RDX) & 0xffff_ffffu64) == start_ctr.wrapping_add(((done + ((orig_len - done) / 512) * 512) / 64) as u32) as u64,
        spec_reg64(s, REG_R9) == in_ptr.wrapping_add((done + ((orig_len - done) / 512) * 512) as u64),
        spec_reg64(s, REG_R10) == ((orig_len - done) % 512) as u64,
        spec_reg64(s, REG_R11) == out_ptr.wrapping_add((done + ((orig_len - done) / 512) * 512) as u64),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_mem_bytes(s.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        spec_mem_eq_outside2(s0.mem, s.mem, (out_ptr as int + done as int) as u64, (((orig_len - done) / 512) * 512) as nat, (frame + 0x220) as u64, 0x340),
        forall|k: int| 0 <= k < (((orig_len - done) / 512) * 512) as int ==>
            #[trigger] s.mem[(out_ptr as int + done as int + k) as u64]
                == (s0.mem[(in_ptr as int + done as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)),
    decreases orig_len - done,
{
    let st_init = spec_cc_init8_state(key, ctr, nonce);
    let in_b = (in_ptr as int + done as int) as u64;
    let out_b = (out_ptr as int + done as int) as u64;
    let left: nat = (orig_len - done) as nat;
    assert(code[0x2d2] == 0xb8u8 && code[0x2d3] == 0x0au8 && code[0x2d4] == 0x00u8 && code[0x2d5] == 0x00u8 && code[0x2d6] == 0x00u8);
    let l16 = lemma_cc_loop8_load(code, code_base, exts, idx, s0, s0, frame, st_init, 0);
    assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, 0x2d3int) == Some((10u32, 0x2d7usize))) by {
        assert((0x0au32 | (0u32 << 8u32) | (0u32 << 16u32) | (0u32 << 24u32)) == 10u32) by (bit_vector);
    };
    lemma_decode_mov_ri32(code, 0x2d2int, l16.rip, REG_RAX, 10u32);
    let l17 = lemma_step_mov_ri(code, code_base, exts[(idx + 16) as int], l16, 5usize, Width::W32, true, REG_RAX, 10u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, l16, l17, 16);
    assert(l17.ymm == l16.ymm);
    assert forall|r: u8| 0 <= r < 16u8 implies spec_ymm(l17, r) == spec_words8_to_ymm(st_init[r as int]) by {
        assert(spec_ymm(l16, r) == spec_words8_to_ymm(st_init[r as int]));
    };
    let d_end = lemma_cc_dr8_loop(code, code_base, exts, idx + 17, l17, st_init, 0, frame);
    lemma_exec_seq(code, code_base, exts, idx, s0, l17, d_end, 17, 1380);
    let st_fin = spec_dr8_iter(st_init, 10);
    lemma_dr8_iter_wf(st_init, 10);
    assert forall|k: int| 0 <= k < 16 implies
        spec_mem_bytes(d_end.mem, (frame + 0xa0 + k * 0x20) as u64, 32) == spec_words8_to_ymm(#[trigger] st_init[k]) by {
        lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0xa0 + k * 0x20) as u64, 32);
    };
    let ff = lemma_cc_loop8_ff(code, code_base, exts, idx + 1397, d_end, d_end, frame, st_init, st_fin, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, d_end, ff, 1397, 32);
    let st_add = Seq::new(16, |r: int| Seq::new(8, |l: int| spec_u32_add(st_fin[r][l], st_init[r][l])));
    lemma_mem_range_readable_subrange(ff, in_ptr, orig_len, in_b, 512);
    lemma_mem_range_writable_subrange(ff, out_ptr, orig_len, out_b, 512);
    lemma_mem_range_no_sink_subrange(ff, out_ptr, orig_len, out_b, 512);
    assert(ff.regs == d_end.regs);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(ff, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(d_end, r) == spec_reg64(l17, r));
        assert(spec_reg64(l17, r) == spec_reg64(l16, r));
        assert(l16.regs == s0.regs);
    };
    let tr3 = lemma_cc_loop8_transpose(code, code_base, exts, idx + 1429, ff, in_b, out_b, frame, ctr, start_ctr, done, key, nonce, st_init, st_add);
    lemma_exec_seq(code, code_base, exts, idx, s0, ff, tr3, 1429, 128);
    lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0x220) as u64, 32);
    lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (frame + 0x220) as u64, 32);
    lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (frame + 0x220) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0x2e0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (frame + 0x2e0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (frame + 0x2e0) as u64, 32);
    let a9 = lemma_cc_loop8_advance(code, code_base, exts, idx + 1557, tr3, in_b, out_b, left, ctr, frame, key, nonce);
    lemma_exec_seq(code, code_base, exts, idx, s0, tr3, a9, 1557, 9);
    assert forall|k: int| 0 <= k < 512 implies
        #[trigger] a9.mem[(out_b as int + k) as u64]
            == (s0.mem[(in_b as int + k) as u64]
                ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
        lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (out_b as int + k) as u64, 1);
        lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 0x20, (in_b as int + k) as u64, 1);
        lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (in_b as int + k) as u64, 1);
    };
    lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0x2c0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (frame + 0x2c0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (frame + 0x2c0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (frame + 0x2a0) as u64, 32);
    lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (frame + 0x2c0) as u64, 32);
    assert(spec_mem_eq_outside2(s0.mem, a9.mem, out_b, 512, (frame + 0x220) as u64, 0x340)) by {
        assert forall|a: u64|
            !((out_b as int) <= (a as int) && (a as int) < (out_b as int) + 512)
                && !((frame as int + 0x220) <= (a as int) && (a as int) < (frame as int + 0x560))
            implies a9.mem[a] == s0.mem[a] by {
            assert(d_end.mem[a] == l17.mem[a]);
            assert(ff.mem[a] == d_end.mem[a]);
            assert(tr3.mem[a] == ff.mem[a]);
            assert(a9.mem[a] == tr3.mem[a]);
        };
    };
    let cont = left >= 1024;
    assert(in_b.wrapping_add(512u64) == in_ptr.wrapping_add((done + 512) as u64)) by {
        let d64 = done as u64;
        assert(in_ptr.wrapping_add(d64).wrapping_add(512u64) == in_ptr.wrapping_add(d64.wrapping_add(512u64))) by (bit_vector);
    };
    assert(out_b.wrapping_add(512u64) == out_ptr.wrapping_add((done + 512) as u64)) by {
        let d64 = done as u64;
        assert(out_ptr.wrapping_add(d64).wrapping_add(512u64) == out_ptr.wrapping_add(d64.wrapping_add(512u64))) by (bit_vector);
    };
    if cont {
        lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (frame + 0x2e0) as u64, 32);
        assert forall|r: int| 0 <= r < 16 && r != 12 implies
            spec_mem_bytes(a9.mem, (frame + 0xa0 + r * 0x20) as u64, 32)
                == spec_words8_to_ymm(#[trigger] spec_cc_init8_state(key, ctr.wrapping_add(8u32), nonce)[r]) by {
            lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (frame + 0xa0 + r * 0x20) as u64, 32);
            lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (frame + 0xa0 + r * 0x20) as u64, 32);
        };
        let q8 = left / 512;
        assert((left - 512) / 512 == q8 - 1);
        assert((left - 512) % 512 == left % 512);
        assert(ctr.wrapping_add(8u32) == start_ctr.wrapping_add(((done + 512) / 64) as u32)) by {
            let blk = (done / 64) as u32;
            assert(((done + 512) / 64) as u32 == blk.wrapping_add(8u32));
            assert(start_ctr.wrapping_add(blk).wrapping_add(8u32) == start_ctr.wrapping_add(blk.wrapping_add(8u32))) by (bit_vector);
        };
        let s_end = lemma_cc_loop8_iter(code, code_base, exts, idx + 1566, a9, in_ptr, out_ptr, done + 512, orig_len, ctr.wrapping_add(8u32), start_ctr, frame, key, nonce);
        lemma_exec_seq(code, code_base, exts, idx, s0, a9, s_end, 1566, ((q8 - 1) * 1566) as nat);
        assert(spec_mem_eq_outside2(s0.mem, s_end.mem, out_b, (q8 * 512) as nat, (frame + 0x220) as u64, 0x340)) by {
            assert forall|a: u64|
                !((out_b as int) <= (a as int) && (a as int) < (out_b as int) + (q8 * 512) as int)
                    && !((frame as int + 0x220) <= (a as int) && (a as int) < (frame as int + 0x560))
                implies s_end.mem[a] == s0.mem[a] by {
                assert(a9.mem[a] == s0.mem[a]);
                assert(s_end.mem[a] == a9.mem[a]);
            };
        };
        assert forall|k: int| 0 <= k < (q8 * 512) as int implies
            #[trigger] s_end.mem[(out_b as int + k) as u64]
                == (s0.mem[(in_b as int + k) as u64]
                    ^ spec_chacha20_stream_byte(key, start_ctr, nonce, done as int + k)) by {
            if k < 512 {
                assert(s_end.mem[(out_b as int + k) as u64] == a9.mem[(out_b as int + k) as u64]);
            } else {
                let k2 = k - 512;
                assert(s_end.mem[(out_ptr as int + (done + 512) as int + k2) as u64]
                    == (a9.mem[(in_ptr as int + (done + 512) as int + k2) as u64]
                        ^ spec_chacha20_stream_byte(key, start_ctr, nonce, (done + 512) as int + k2)));
                lemma_mem_bytes_eq_of_outside(s0.mem, d_end.mem, (frame + 0x300) as u64, 32, (in_b as int + k) as u64, 1);
                lemma_mem_bytes_eq_of_outside(d_end.mem, ff.mem, (frame + 0x360) as u64, 0x200, (in_b as int + k) as u64, 1);
                lemma_mem_bytes_eq_of_outside(ff.mem, tr3.mem, out_b, 512, (in_b as int + k) as u64, 1);
                lemma_mem_bytes_eq_of_outside(tr3.mem, a9.mem, (frame + 0x220) as u64, 32, (in_b as int + k) as u64, 1);
            }
        };
        s_end
    } else {
        assert(left / 512 == 1);
        assert(left % 512 == left - 512);
        assert(ctr.wrapping_add(8u32) == start_ctr.wrapping_add(((done + 512) / 64) as u32)) by {
            let blk = (done / 64) as u32;
            assert(((done + 512) / 64) as u32 == blk.wrapping_add(8u32));
            assert(start_ctr.wrapping_add(blk).wrapping_add(8u32) == start_ctr.wrapping_add(blk.wrapping_add(8u32))) by (bit_vector);
        };
        a9
    }
}

pub open spec fn spec_dr8_iter(st: Seq<Seq<u32>>, n: nat) -> Seq<Seq<u32>>
    decreases n,
{
    if n == 0 { st } else { spec_dr8_iter(spec_dr8_step(st), (n - 1) as nat) }
}

/// Complete AVX2 8-block init + loop (`0xca..0xa95`).
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_cc_init_and_loop8(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    key_ptr: u64,
    start_ctr: u32,
    nonce_ptr: u64,
    in_ptr: u64,
    len: nat,
    out_ptr: u64,
    frame: u64,
    key: Seq<u8>,
    nonce: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_CHACHA20_XOR_AVX2_BYTES@,
        code_base as nat + CHACHA20_LEN <= u64::MAX as nat + 1,
        512 <= len <= 0x1000_0000,
        exts.len() >= idx + 58 + (len / 512) * 1566,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xcau64),
        spec_reg64(s0, REG_RSP) == frame,
        spec_reg64(s0, REG_RCX) == key_ptr,
        (spec_reg64(s0, REG_RDX) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R8) == nonce_ptr,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_reg64(s0, REG_R10) == len as u64,
        spec_reg64(s0, REG_R11) == out_ptr,
        frame as nat + 1440nat <= u64::MAX as nat + 1,
        key_ptr as nat + 32 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        in_ptr as nat + len <= u64::MAX as nat + 1,
        out_ptr as nat + len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 1392nat),
        spec_mem_range_writable_ns(s0, frame, 1384nat),
        spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32(),
        spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32(),
        spec_mem_range_readable(s0, key_ptr, 32),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, in_ptr, len),
        spec_mem_range_writable_ns(s0, out_ptr, len),
        spec_ranges_disjoint(out_ptr, len, key_ptr, 32),
        spec_ranges_disjoint(out_ptr, len, nonce_ptr, 12),
        spec_ranges_disjoint(out_ptr, len, in_ptr, len),
        spec_ranges_disjoint(out_ptr, len, frame, 1440nat),
        spec_ranges_disjoint(frame, 1384nat, key_ptr, 32),
        spec_ranges_disjoint(frame, 1384nat, nonce_ptr, 12),
        spec_ranges_disjoint(frame, 1384nat, in_ptr, len),
        key == spec_mem_bytes(s0.mem, key_ptr, 32),
        nonce == spec_mem_bytes(s0.mem, nonce_ptr, 12),
    ensures
        ({
            let q8 = len / 512;
            let r8 = len % 512;
            let end_done = q8 * 512;
            spec_exec_n_from(code, code_base, exts, idx, s0, 58 + q8 * 1566) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0xa95u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_RSP) == frame
                && spec_reg64(s, REG_RCX) == key_ptr
                && (spec_reg64(s, REG_RDX) & 0xffff_ffffu64) == start_ctr.wrapping_add((q8 * 8) as u32) as u64
                && spec_reg64(s, REG_R8) == nonce_ptr
                && spec_reg64(s, REG_R9) == in_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_R10) == r8 as u64
                && spec_reg64(s, REG_R11) == out_ptr.wrapping_add(end_done as u64)
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
                    spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_mem_bytes(s.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32()
                && spec_mem_bytes(s.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32()
                && spec_mem_eq_outside2(s0.mem, s.mem, out_ptr, end_done, (frame + 0xa0) as u64, 0x4c0)
                && (forall|k: int| 0 <= k < end_done as int ==>
                    #[trigger] s.mem[(out_ptr as int + k) as u64]
                        == (s0.mem[(in_ptr as int + k) as u64]
                            ^ spec_chacha20_stream_byte(key, start_ctr, nonce, k)))
        }),
{
    let s_init = lemma_cc_init8(code, code_base, exts, idx, s0, key_ptr, start_ctr, nonce_ptr, frame, key, nonce);
    assert(spec_mem_bytes(s_init.mem, (frame + 0x2a0) as u64, 32) == spec_rot16_mask32()) by {
        assert(spec_mem_bytes(s_init.mem, (frame + 0x2a0) as u64, 32) =~= spec_mem_bytes(s0.mem, (frame + 0x2a0) as u64, 32));
    };
    assert(spec_mem_bytes(s_init.mem, (frame + 0x2c0) as u64, 32) == spec_rot8_mask32()) by {
        assert(spec_mem_bytes(s_init.mem, (frame + 0x2c0) as u64, 32) =~= spec_mem_bytes(s0.mem, (frame + 0x2c0) as u64, 32));
    };
    let q8 = len / 512;
    let s_end = lemma_cc_loop8_iter(code, code_base, exts, idx + 58, s_init, in_ptr, out_ptr, 0, len, start_ctr, start_ctr, frame, key, nonce);
    lemma_exec_seq(code, code_base, exts, idx, s0, s_init, s_end, 58, (q8 * 1566) as nat);
    s_end
}

} // verus!
