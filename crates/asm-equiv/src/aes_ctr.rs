//! Verus machine-code functional-equivalence proof for `uws_aes128_ctr_xor_aesni`
//! (`1,293` bytes, 8-block pipelined `VAESENC`/`VAESENCLAST` + 1-block loop + tail byte loop)
//! directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_aead::aes128_ctr_xor_aesni`:
//! - Requires valid win64 ABI entry (`rcx = rk`, `rdx = nonce`, `r8d = start_ctr`, `r9 = input`,
//!   `[entry_rsp+40] = len`, `[entry_rsp+48] = out`), `len <= 0x1000_0000`, non-aliasing regions.
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= spec_aes128_ctr_steps(len)`).
//! - Proves for all `0 <= k < len`:
//!   `sf.mem[out_ptr + k] == s0.mem[in_ptr + k] ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, k)`.
//! - Proves win64 ABI postconditions: `rsp == entry_rsp + 8`, `rip == ret_addr`,
//!   callee-saved GPRs preserved, `XMM6..XMM15[127:0]` preserved,
//!   `YMM0..YMM5[255:0]` and `YMM6..YMM15[255:128]` zeroed (`ymm_volatile_zeroed`),
//!   16-byte keystream scratch at `[entry_rsp - 24, entry_rsp - 8)` zeroed,
//!   and memory framing outside `[out_ptr, out_ptr + len) ∪ [entry_rsp - 136, entry_rsp)`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::{
    lemma_decode_mov_abs_ri64, lemma_decode_mov_ri32, lemma_decode_mov_rm64_rsp_disp,
    lemma_decode_ret, lemma_decode_xor_rr32, spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R10, REG_R11, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX, REG_RSP, lemma_exec_seq,
    lemma_exec_snoc, lemma_exec_zero, lemma_mem_eq_outside_mono, lemma_mem_eq_outside_trans,
    lemma_mem_range_readable_subrange, lemma_mem_range_writable_subrange,
    lemma_read_write_reg64_diff, lemma_read_write_reg64_same, lemma_read_write_reg64_w32_same,
    lemma_step_alu_reg_dst, lemma_step_mov_ri, lemma_step_mov_rm64, lemma_step_ret,
    spec_exec_n, spec_exec_n_from, spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable,
    spec_mem_range_writable, spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64,
    spec_win64_entry, win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq, ymm_upper_zeroed,
    ymm_volatile_zeroed,
};
use crate::kernel_bytes::UWS_AES128_CTR_XOR_AESNI_BYTES;
use crate::simd_exec_aead::{
    lemma_aesenc_eq_round, lemma_aesenclast_eq_round10, lemma_decode_step_addsub_r64_imm32,
    lemma_decode_step_addsub_rsp_imm32, lemma_decode_step_cmp_r64_imm,
    lemma_decode_step_cmp_rax_r64, lemma_decode_step_inc_r64, lemma_decode_step_jcc,
    lemma_decode_step_jmp, lemma_decode_step_mov_byte_r11_rax_dl,
    lemma_decode_step_movzx_byte_base_rax, lemma_decode_step_test_r64_self,
    lemma_decode_step_xor_dl_rsp_rax_disp, lemma_decode_vex2_bin_rr, lemma_decode_vex2_shift_imm,
    lemma_decode_vex2_vmovdqu_load_base, lemma_decode_vex2_vmovdqu_load_rsp,
    lemma_decode_vex2_vmovdqu_store_base, lemma_decode_vex2_vmovdqu_store_rsp,
    lemma_decode_vex3_bin_rr, lemma_decode_vex3_shift_imm, lemma_decode_vex3_vmovdqu_base,
    lemma_decode_vex_mov_gpr_to_xmm, lemma_decode_vex_mov_mem_to_xmm, lemma_decode_vzeroupper,
    lemma_mem_bytes_eq_of_outside, lemma_mem_eq_outside_write_vec,
    lemma_mem_range_no_sink_subrange, lemma_read_vec_after_write_same_16,
    lemma_read_write_xmm_same_128, lemma_read_write_ymm_diff, lemma_read_write_ymm_same,
    lemma_sext_u32_small_eq, lemma_step_simd_bin_rr, lemma_step_simd_shift_imm,
    lemma_step_vmovd_to_xmm_mem, lemma_step_vmovd_to_xmm_reg, lemma_step_vmovdqu_load,
    lemma_step_vmovdqu_store, lemma_step_vmovq_to_xmm_mem, lemma_step_vmovq_to_xmm_reg,
    lemma_step_vzeroupper, lemma_write_ymm_preserves_other_xmm, lemma_xmm_eq_from_ymm_eq,
    spec_mem_range_no_sink, spec_mem_range_writable_ns, spec_pad_zero_32, spec_xmm, spec_ymm,
};
use uws_tls::aead::aes128_gcm::{
    spec_aes128_ctr_block, spec_aes128_ctr_stream_byte, spec_aes128_encrypt_block,
    spec_aes128_round, spec_aes128_rounds_from,
};
use uws_tls::aead::spec_u32_wrapping_add;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdShiftImmOp, spec_eval_simd_bin, spec_eval_simd_shift_imm,
    spec_get_u32_le, spec_u32_byte, spec_write_ymm_concrete, spec_zero_upper_32,
};

pub const AES128_CTR_LEN: usize = 1293;

/// Exact instruction count executed by `uws_aes128_ctr_xor_aesni` for input length `len`.
pub open spec fn spec_aes128_ctr_steps(len: nat) -> nat {
    if len == 0 {
        28
    } else {
        let q8 = len / 128;
        let r8 = len % 128;
        let q1 = r8 / 16;
        let rem = r8 % 16;
        let tail = if rem == 0 { 2nat } else { 29nat + 6nat * rem };
        28 + q8 * 144 + 2 + q1 * 32 + 2 + tail + 16
    }
}

/// 16-byte LE counter block stored in `xmm8`: `nonce[0..12] || le_u32(ctr)`.
pub open spec fn spec_ctr_state_xmm(nonce: Seq<u8>, ctr: u32) -> Seq<u8> {
    Seq::new(16, |k: int| if k < 12 { nonce[k] } else { spec_u32_byte(ctr, k - 12) })
}

/// `xmm9` byte-swap mask for the trailing 32-bit counter word: `[0..11, 15, 14, 13, 12]`.
pub open spec fn spec_ctr_bswap_mask() -> Seq<u8> {
    Seq::new(16, |k: int| if k < 12 { k as u8 } else { (27 - k) as u8 })
}

/// `xmm10` counter increment vector: `[0; 12] || le_u32(1)`.
pub open spec fn spec_ctr_inc_xmm() -> Seq<u8> {
    Seq::new(16, |k: int| if k == 12 { 1u8 } else { 0u8 })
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

proof fn lemma_mem_eq_outside_to2(m0: Map<u64, u8>, m1: Map<u64, u8>, a1: u64, n1: nat, a2: u64, n2: nat)
    requires
        spec_mem_eq_outside(m0, m1, a1, n1) || spec_mem_eq_outside(m0, m1, a2, n2),
    ensures
        spec_mem_eq_outside2(m0, m1, a1, n1, a2, n2),
{
}

proof fn lemma_mem_eq_outside2_trans(
    m0: Map<u64, u8>,
    m1: Map<u64, u8>,
    m2: Map<u64, u8>,
    a1: u64,
    n1: nat,
    a2: u64,
    n2: nat,
)
    requires
        spec_mem_eq_outside2(m0, m1, a1, n1, a2, n2),
        spec_mem_eq_outside2(m1, m2, a1, n1, a2, n2),
    ensures
        spec_mem_eq_outside2(m0, m2, a1, n1, a2, n2),
{
}

proof fn lemma_u32_byte_eq_be(ctr: u32)
    ensures
        spec_u32_byte(ctr, 3) == ((ctr >> 24u32) & 0xffu32) as u8,
        spec_u32_byte(ctr, 2) == ((ctr >> 16u32) & 0xffu32) as u8,
        spec_u32_byte(ctr, 1) == ((ctr >> 8u32) & 0xffu32) as u8,
        spec_u32_byte(ctr, 0) == (ctr & 0xffu32) as u8,
{
    assert((ctr & 0xffu32) as u8 == ((ctr >> 0u32) & 0xffu32) as u8) by (bit_vector);
}

proof fn lemma_vpshufb_ctr_block(nonce: Seq<u8>, ctr: u32)
    requires
        nonce.len() == 12,
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpshufb,
                spec_pad_zero_32(spec_ctr_state_xmm(nonce, ctr)),
                spec_pad_zero_32(spec_ctr_bswap_mask()),
            )[i],
        ) == spec_aes128_ctr_block(nonce, ctr),
{
    let st = spec_pad_zero_32(spec_ctr_state_xmm(nonce, ctr));
    let msk = spec_pad_zero_32(spec_ctr_bswap_mask());
    let out = Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, st, msk)[i]);
    lemma_u32_byte_eq_be(ctr);
    assert forall|i: int| 0 <= i < 16 implies out[i] == spec_aes128_ctr_block(nonce, ctr)[i] by {
        if i < 12 {
            let c = i as u8;
            assert((c & 0x80u8) == 0u8 && (c & 0x0fu8) == c) by (bit_vector)
                requires c < 16u8;
        } else {
            let c = (27 - i) as u8;
            assert((c & 0x80u8) == 0u8 && (c & 0x0fu8) == c) by (bit_vector)
                requires c < 16u8;
        }
    };
    assert(out =~= spec_aes128_ctr_block(nonce, ctr));
}

proof fn lemma_vpshufb_128_low(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 32,
        b.len() == 32,
    ensures
        Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, a, b)[i])
            == Seq::new(
                16,
                |i: int| spec_eval_simd_bin(
                    SimdAluOp::Vpshufb,
                    spec_pad_zero_32(a.subrange(0, 16)),
                    spec_pad_zero_32(b.subrange(0, 16)),
                )[i],
            ),
{
    let a1 = spec_pad_zero_32(a.subrange(0, 16));
    let b1 = spec_pad_zero_32(b.subrange(0, 16));
    assert forall|i: int| 0 <= i < 16 implies
        spec_eval_simd_bin(SimdAluOp::Vpshufb, a, b)[i]
            == spec_eval_simd_bin(SimdAluOp::Vpshufb, a1, b1)[i] by {
        assert(a[i] == a1[i]);
        assert(b[i] == b1[i]);
        let bi = b[i];
        let iu = bi & 0x0fu8;
        assert(iu < 16u8) by (bit_vector)
            requires iu == (bi & 0x0fu8);
        let idx = iu as int;
        assert(a[idx] == a1[idx]);
    };
}

proof fn lemma_vpaddd_128_low(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 32,
        b.len() == 32,
    ensures
        Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpaddd, a, b)[i])
            == Seq::new(
                16,
                |i: int| spec_eval_simd_bin(
                    SimdAluOp::Vpaddd,
                    spec_pad_zero_32(a.subrange(0, 16)),
                    spec_pad_zero_32(b.subrange(0, 16)),
                )[i],
            ),
{
    let a1 = spec_pad_zero_32(a.subrange(0, 16));
    let b1 = spec_pad_zero_32(b.subrange(0, 16));
    assert forall|i: int| 0 <= i < 16 implies
        spec_eval_simd_bin(SimdAluOp::Vpaddd, a, b)[i]
            == spec_eval_simd_bin(SimdAluOp::Vpaddd, a1, b1)[i] by {
        let off = (i / 4) * 4;
        assert(a[off] == a1[off] && a[off + 1] == a1[off + 1] && a[off + 2] == a1[off + 2] && a[off + 3] == a1[off + 3]);
        assert(b[off] == b1[off] && b[off + 1] == b1[off + 1] && b[off + 2] == b1[off + 2] && b[off + 3] == b1[off + 3]);
    };
}

proof fn lemma_vpxor_128_low(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        a.len() == 32,
        b.len() == 32,
        0 <= i < 16,
    ensures
        spec_eval_simd_bin(SimdAluOp::Vpxor, a, b)[i] == (a[i] ^ b[i]),
{
}

proof fn lemma_vpaddd_ctr_inc(nonce: Seq<u8>, ctr: u32)
    requires
        nonce.len() == 12,
    ensures
        Seq::new(
            16,
            |i: int| spec_eval_simd_bin(
                SimdAluOp::Vpaddd,
                spec_pad_zero_32(spec_ctr_state_xmm(nonce, ctr)),
                spec_pad_zero_32(spec_ctr_inc_xmm()),
            )[i],
        ) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32)),
{
    let a = spec_pad_zero_32(spec_ctr_state_xmm(nonce, ctr));
    let b = spec_pad_zero_32(spec_ctr_inc_xmm());
    let out = Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpaddd, a, b)[i]);
    let w0 = spec_get_u32_le(a, 0);
    let w1 = spec_get_u32_le(a, 4);
    let w2 = spec_get_u32_le(a, 8);
    let w3 = spec_get_u32_le(a, 12);
    assert(spec_get_u32_le(b, 0) == 0u32 && spec_get_u32_le(b, 4) == 0u32 && spec_get_u32_le(b, 8) == 0u32) by {
        assert((0u32 | (0u32 << 8u32) | (0u32 << 16u32) | (0u32 << 24u32)) == 0u32) by (bit_vector);
    };
    assert(spec_get_u32_le(b, 12) == 1u32) by {
        assert((1u32 | (0u32 << 8u32) | (0u32 << 16u32) | (0u32 << 24u32)) == 1u32) by (bit_vector);
    };
    assert(w3 == ctr) by {
        assert(a[12] == spec_u32_byte(ctr, 0) && a[13] == spec_u32_byte(ctr, 1)
            && a[14] == spec_u32_byte(ctr, 2) && a[15] == spec_u32_byte(ctr, 3));
        assert(w3 == ((a[12] as u32) | ((a[13] as u32) << 8u32) | ((a[14] as u32) << 16u32) | ((a[15] as u32) << 24u32)));
        assert(((((ctr >> 0u32) & 0xffu32) as u8 as u32)
            | ((((ctr >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
            | ((((ctr >> 16u32) & 0xffu32) as u8 as u32) << 16u32)
            | ((((ctr >> 24u32) & 0xffu32) as u8 as u32) << 24u32)) == ctr) by (bit_vector);
    };
    assert forall|i: int| 0 <= i < 16 implies out[i] == spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32))[i] by {
        if i < 12 {
            let off = (i / 4) * 4;
            let k = i % 4;
            let a0 = a[off] as u32;
            let a1 = a[off + 1] as u32;
            let a2 = a[off + 2] as u32;
            let a3 = a[off + 3] as u32;
            assert(spec_u32_byte(a0 | (a1 << 8u32) | (a2 << 16u32) | (a3 << 24u32), 0) == a0 as u8
                && spec_u32_byte(a0 | (a1 << 8u32) | (a2 << 16u32) | (a3 << 24u32), 1) == a1 as u8
                && spec_u32_byte(a0 | (a1 << 8u32) | (a2 << 16u32) | (a3 << 24u32), 2) == a2 as u8
                && spec_u32_byte(a0 | (a1 << 8u32) | (a2 << 16u32) | (a3 << 24u32), 3) == a3 as u8) by (bit_vector)
                requires a0 < 256u32, a1 < 256u32, a2 < 256u32, a3 < 256u32;
            let w = if off == 0 { w0 } else if off == 4 { w1 } else { w2 };
            assert(w.wrapping_add(0u32) == w);
            assert(spec_u32_byte(w, k) == a[off + k]);
        }
    };
    assert(out =~= spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32)));
}

proof fn lemma_sext_u8_small_eq(d: u8)
    requires
        d < 128u8,
    ensures
        uws_x86_ct::isa::decoder::spec_sext_u8_to_i64(d) == d as i64,
{
    let b64: u64 = d as u64;
    assert(((b64 & 0xffu64) & 0x80u64) == 0u64 && (b64 & 0xffu64) == b64 && (b64 & 0xffff_ffff_ffff_ffffu64) as i64 == d as i64)
        by (bit_vector)
        requires d < 128u8, b64 == d as u64;
}

proof fn lemma_u32_bytes_small(d: u32)
    requires
        d < 256u32,
    ensures
        (d & 0xffu32) as u8 == d as u8,
        ((d >> 8u32) & 0xffu32) as u8 == 0u8,
        ((d >> 16u32) & 0xffu32) as u8 == 0u8,
        ((d >> 24u32) & 0xffu32) as u8 == 0u8,
{
    assert((d & 0xffu32) as u8 == d as u8 && ((d >> 8u32) & 0xffu32) as u8 == 0u8
        && ((d >> 16u32) & 0xffu32) as u8 == 0u8 && ((d >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
        requires d < 256u32;
}

proof fn lemma_vex_common_bits(dst: u8)
    requires
        dst < 16u8,
    ensures
        ((if dst >= 8u8 { 0x7au8 } else { 0xfau8 }) | 0u8) == (if dst >= 8u8 { 0x7au8 } else { 0xfau8 }),
        ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((dst ^ 0x0fu8) << 3u8) | 0u8)
            == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((dst ^ 0x0fu8) << 3u8)),
        (0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x80u8) != 0u8 && (0xc2u8 & 0x40u8) != 0u8 && (0xc2u8 & 0x20u8) == 0u8,
        (0x41u8 & 0x1fu8) == 1u8 && (0x41u8 & 0x80u8) == 0u8 && (0x41u8 & 0x40u8) != 0u8 && (0x41u8 & 0x20u8) == 0u8,
        (0xc1u8 & 0x1fu8) == 1u8 && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x40u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8,
        (0x79u8 & 0x03u8) == 1u8 && (0x79u8 & 0x04u8) == 0u8,
        (0x7au8 & 0x03u8) == 2u8 && (0x7au8 & 0x04u8) == 0u8 && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8,
        (0x39u8 & 0x03u8) == 1u8 && (0x39u8 & 0x04u8) == 0u8 && (((0x39u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 8u8,
{
    assert(
        ((if dst >= 8u8 { 0x7au8 } else { 0xfau8 }) | 0u8) == (if dst >= 8u8 { 0x7au8 } else { 0xfau8 })
        && ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((dst ^ 0x0fu8) << 3u8) | 0u8)
            == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((dst ^ 0x0fu8) << 3u8))
        && (0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x80u8) != 0u8 && (0xc2u8 & 0x40u8) != 0u8 && (0xc2u8 & 0x20u8) == 0u8
        && (0x41u8 & 0x1fu8) == 1u8 && (0x41u8 & 0x80u8) == 0u8 && (0x41u8 & 0x40u8) != 0u8 && (0x41u8 & 0x20u8) == 0u8
        && (0xc1u8 & 0x1fu8) == 1u8 && (0xc1u8 & 0x80u8) != 0u8 && (0xc1u8 & 0x40u8) != 0u8 && (0xc1u8 & 0x20u8) == 0u8
        && (0x79u8 & 0x03u8) == 1u8 && (0x79u8 & 0x04u8) == 0u8
        && (0x7au8 & 0x03u8) == 2u8 && (0x7au8 & 0x04u8) == 0u8 && (((0x7au8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && (0x39u8 & 0x03u8) == 1u8 && (0x39u8 & 0x04u8) == 0u8 && (((0x39u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 8u8
    ) by (bit_vector)
        requires dst < 16u8;
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn lemma_aes_round_post(
    s_in: SpecConcreteState,
    s_out: SpecConcreteState,
    dst: u8,
    rk_reg: u8,
    alu_op: SimdAluOp,
    round: nat,
    st_in: Seq<u8>,
    rk: Seq<u8>,
    rk_r: Seq<u8>,
)
    requires
        1 <= round <= 10,
        dst < 16u8 && rk_reg < 16u8 && dst != rk_reg,
        s_in.ymm.len() == 512 && s_out.ymm.len() == 512,
        st_in.len() == 16 && rk.len() == 176 && rk_r.len() == 16,
        rk_r == Seq::new(16, |i: int| rk[(round * 16) as int + i]),
        alu_op == (if round == 10 { SimdAluOp::Vaesenclast } else { SimdAluOp::Vaesenc }),
        spec_xmm(s_in, dst) == st_in,
        spec_xmm(s_in, rk_reg) == rk_r,
        s_out.ymm == spec_write_ymm_concrete(
            s_in.ymm,
            dst,
            spec_zero_upper_32(spec_eval_simd_bin(alu_op, spec_ymm(s_in, dst), spec_ymm(s_in, rk_reg)), false),
        ),
    ensures
        spec_xmm(s_out, dst) == spec_aes128_round(st_in, rk, round),
        forall|r: u8| 0 <= r < 16u8 && r != dst ==> spec_xmm(s_out, r) == spec_xmm(s_in, r),
{
    let yd = spec_ymm(s_in, dst);
    let yr = spec_ymm(s_in, rk_reg);
    let out_v = spec_eval_simd_bin(alu_op, yd, yr);
    let out_z = spec_zero_upper_32(out_v, false);
    let out_16 = Seq::new(16, |i: int| out_v[i]);
    assert(out_z =~= spec_pad_zero_32(out_16));
    lemma_read_write_xmm_same_128(s_in.ymm, dst, out_16);
    assert(yd.subrange(0, 16) =~= st_in);
    assert(yr.subrange(0, 16) =~= rk_r);
    if round == 10 {
        lemma_aesenclast_eq_round10(st_in, rk);
    } else {
        lemma_aesenc_eq_round(st_in, rk, round);
    }
    assert(out_16 =~= spec_aes128_round(st_in, rk, round));
    assert forall|r: u8| 0 <= r < 16u8 && r != dst implies spec_xmm(s_out, r) == spec_xmm(s_in, r) by {
        lemma_write_ymm_preserves_other_xmm(s_in, s_out, dst, out_z, r);
    };
}

proof fn lemma_aes_round_1_to_10_from_regs(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    round: nat,
    rk_ptr: u64,
    rk: Seq<u8>,
    st_in: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        code.len() == AES128_CTR_LEN,
        1 <= round <= 10,
        0 <= off,
        off + (if round >= 8 { 13int } else { 10int }) <= code.len(),
        exts.len() >= idx + 2,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        st_in.len() == 16,
        spec_xmm(s0, 0u8) == st_in,
        code[off] == 0xc5u8 && code[off + 1] == 0x7au8 && code[off + 2] == 0x6fu8,
        round < 8 ==> (code[off + 3] == 0x61u8 && code[off + 4] == (round * 16) as u8),
        round >= 8 ==> (
            code[off + 3] == 0xa1u8
            && code[off + 4] == (round * 16) as u8
            && code[off + 5] == 0u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8
        ),
        ({
            let op_off = off + (if round >= 8 { 8int } else { 5int });
            code[op_off] == 0xc4u8 && code[op_off + 1] == 0xc2u8 && code[op_off + 2] == 0x79u8
                && code[op_off + 3] == (if round == 10 { 0xddu8 } else { 0xdcu8 })
                && code[op_off + 4] == 0xc4u8
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + (if round >= 8 { 13int } else { 10int })) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, 0u8) == spec_aes128_round(st_in, rk, round),
        forall|r: u8| 1 <= r < 16u8 && r != 12u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    let d32 = (round * 16) as u32;
    let disp_kind: u8 = if round >= 8 { 2u8 } else { 1u8 };
    let disp_i64 = d32 as i64;
    let load_len: usize = if round >= 8 { 8usize } else { 5usize };
    let ea = rk_ptr.wrapping_add(disp_i64 as u64);
    assert(ea as int == rk_ptr as int + (round as int) * 16);
    lemma_mem_range_readable_subrange(s0, rk_ptr, 176, ea, 16);
    assert((0x7au8 | 0u8) == 0x7au8 && (0xc2u8 & 0x1fu8) == 2u8 && (0xc2u8 & 0x80u8) != 0u8 && (0xc2u8 & 0x40u8) != 0u8 && (0xc2u8 & 0x20u8) == 0u8
        && (0x79u8 & 0x03u8) == 1u8 && (0x79u8 & 0x04u8) == 0u8 && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8) by (bit_vector);
    assert(s0.rip == (code_base as int + off) as u64);
    assert((s0.rip as int) >= (code_base as int));
    if round < 8 {
        lemma_sext_u8_small_eq(d32 as u8);
        assert((d32 as u8) as i8 as i64 == disp_i64) by (bit_vector)
            requires d32 < 128u32, disp_i64 == d32 as i64;
    } else {
        lemma_sext_u32_small_eq(d32);
        assert((d32 & 0xffu32) as u8 == d32 as u8 && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
            && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
            requires d32 < 256u32;
    }
    lemma_decode_vex2_vmovdqu_load_base(code, off, s0.rip, false, 12u8, REG_RCX, disp_kind, d32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, load_len, false, 12u8, REG_RCX, disp_i64, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let rk_r = Seq::new(16, |i: int| rk[(round as int) * 16 + i]);
    let ld_v = Seq::new(32, |i: int| if i < 16 { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    assert(ld_v =~= spec_pad_zero_32(rk_r)) by {
        assert forall|i: int| 0 <= i < 32 implies ld_v[i] == spec_pad_zero_32(rk_r)[i] by {
            if i < 16 {
                assert(s0.mem[(ea as int + i) as u64] == spec_mem_bytes(s0.mem, rk_ptr, 176)[(round as int) * 16 + i]);
            }
        };
    };
    assert(s1.ymm == spec_write_ymm_concrete(s0.ymm, 12u8, ld_v));
    assert(spec_xmm(s1, 12u8) == rk_r) by {
        lemma_read_write_xmm_same_128(s0.ymm, 12u8, rk_r);
    };
    assert(spec_xmm(s1, 0u8) == st_in) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 12u8, ld_v, 0u8);
    };
    assert(spec_ymm(s1, 12u8) == spec_pad_zero_32(rk_r)) by {
        lemma_read_write_ymm_same(s0.ymm, 12u8, ld_v);
    };
    let alu_op = if round == 10 { SimdAluOp::Vaesenclast } else { SimdAluOp::Vaesenc };
    let op_byte: u8 = if round == 10 { 0xddu8 } else { 0xdcu8 };
    let op_off = off + (load_len as int);
    assert(s1.rip == (code_base as int + op_off) as u64);
    lemma_decode_vex3_bin_rr(code, op_off, s1.rip, 0xc2u8, 0x79u8, op_byte, alu_op, false, 0u8, 0u8, 12u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, alu_op, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_aes_round_post(s1, s2, 0u8, 12u8, alu_op, round, st_in, rk, rk_r);
    assert forall|r: u8| 1 <= r < 16u8 && r != 12u8 implies spec_xmm(s2, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 12u8, ld_v, r);
    };
    s2
}

/// Execute `vaesenc` / `vaesenclast` across `xmm0..xmm7` for one round key loaded into `xmm12`.
proof fn lemma_aes_round_8lanes(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    round: nat,
    rk_ptr: u64,
    rk: Seq<u8>,
    st_in: Seq<Seq<u8>>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        1 <= round <= 10,
        0 <= off,
        off + (if round >= 8 { 48int } else { 45int }) <= AES128_CTR_LEN,
        exts.len() >= idx + 9,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        st_in.len() == 8,
        forall|l: int| 0 <= l < 8 ==> (#[trigger] st_in[l]).len() == 16 && spec_xmm(s0, l as u8) == st_in[l],
        code[off] == 0xc5u8 && code[off + 1] == 0x7au8 && code[off + 2] == 0x6fu8,
        round < 8 ==> (code[off + 3] == 0x61u8 && code[off + 4] == (round * 16) as u8),
        round >= 8 ==> (
            code[off + 3] == 0xa1u8
            && code[off + 4] == (round * 16) as u8
            && code[off + 5] == 0u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8
        ),
        round < 8 ==> forall|l: int| 0 <= l < 8 ==> (
            #[trigger] code[off + 5 + l * 5] == 0xc4u8
            && code[off + 5 + l * 5 + 1] == 0xc2u8
            && code[off + 5 + l * 5 + 2] == (0x79u8 - (l * 8) as u8)
            && code[off + 5 + l * 5 + 3] == 0xdcu8
            && code[off + 5 + l * 5 + 4] == (0xc4u8 + (l * 8) as u8)
        ),
        round >= 8 ==> forall|l: int| 0 <= l < 8 ==> (
            #[trigger] code[off + 8 + l * 5] == 0xc4u8
            && code[off + 8 + l * 5 + 1] == 0xc2u8
            && code[off + 8 + l * 5 + 2] == (0x79u8 - (l * 8) as u8)
            && code[off + 8 + l * 5 + 3] == (if round == 10 { 0xddu8 } else { 0xdcu8 })
            && code[off + 8 + l * 5 + 4] == (0xc4u8 + (l * 8) as u8)
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 9) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + (if round >= 8 { 48int } else { 45int })) as u64),
        spec_perms_eq(s0, s),
        forall|l: int| 0 <= l < 8 ==> spec_xmm(s, l as u8) == spec_aes128_round(#[trigger] st_in[l], rk, round),
        forall|r: u8| 8 <= r < 16u8 && r != 12u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    let d32 = (round * 16) as u32;
    let disp_kind: u8 = if round >= 8 { 2u8 } else { 1u8 };
    let disp_i64 = d32 as i64;
    let load_len: usize = if round >= 8 { 8usize } else { 5usize };
    let ea = rk_ptr.wrapping_add(disp_i64 as u64);
    lemma_mem_range_readable_subrange(s0, rk_ptr, 176, ea, 16);
    if round < 8 {
        lemma_sext_u8_small_eq(d32 as u8);
        assert((d32 as u8) as i8 as i64 == disp_i64) by (bit_vector)
            requires d32 < 128u32, disp_i64 == d32 as i64;
    } else {
        lemma_sext_u32_small_eq(d32);
        assert((d32 & 0xffu32) as u8 == d32 as u8 && ((d32 >> 8u32) & 0xffu32) as u8 == 0u8
            && ((d32 >> 16u32) & 0xffu32) as u8 == 0u8 && ((d32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
            requires d32 < 256u32;
    }
    lemma_vex_common_bits(12u8);
    lemma_decode_vex2_vmovdqu_load_base(code, off, s0.rip, false, 12u8, REG_RCX, disp_kind, d32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, load_len, false, 12u8, REG_RCX, disp_i64, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    let rk_r = Seq::new(16, |i: int| rk[(round as int) * 16 + i]);
    let ld_v = Seq::new(32, |i: int| if i < 16 { s0.mem[(ea as int + i) as u64] } else { 0u8 });
    assert(ld_v =~= spec_pad_zero_32(rk_r)) by {
        assert forall|i: int| 0 <= i < 32 implies ld_v[i] == spec_pad_zero_32(rk_r)[i] by {
            if i < 16 {
                assert(s0.mem[(ea as int + i) as u64] == spec_mem_bytes(s0.mem, rk_ptr, 176)[(round as int) * 16 + i]);
            }
        };
    };
    assert(spec_xmm(s1, 12u8) == rk_r) by {
        lemma_read_write_xmm_same_128(s0.ymm, 12u8, rk_r);
    };
    assert(spec_ymm(s1, 12u8) == spec_pad_zero_32(rk_r)) by {
        lemma_read_write_ymm_same(s0.ymm, 12u8, ld_v);
    };
    let alu_op = if round == 10 { SimdAluOp::Vaesenclast } else { SimdAluOp::Vaesenc };
    let op_byte: u8 = if round == 10 { 0xddu8 } else { 0xdcu8 };
    let op_off = off + (load_len as int);
    assert forall|r: u8| 0 <= r < 16u8 && r != 12u8 implies spec_xmm(s1, r) == spec_xmm(s0, r) by {
        lemma_write_ymm_preserves_other_xmm(s0, s1, 12u8, ld_v, r);
    };
    assert(op_off == off + (if round >= 8 { 8int } else { 5int }));
    assert(op_byte == (if round == 10 { 0xddu8 } else { 0xdcu8 }));
    let cur = lemma_aes_round_8lanes_loop(
        code, code_base, exts, idx, s0, s1, op_off, op_byte, alu_op, round, rk, rk_r, st_in, 0,
    );
    cur
}

proof fn lemma_aes_round_8lanes_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    op_off: int,
    op_byte: u8,
    alu_op: SimdAluOp,
    round: nat,
    rk: Seq<u8>,
    rk_r: Seq<u8>,
    st_in: Seq<Seq<u8>>,
    l: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        1 <= round <= 10,
        0 <= l <= 8,
        op_off >= 0 && op_off + 40 <= AES128_CTR_LEN,
        exts.len() >= idx + 9,
        cur.regs == s0.regs,
        cur.flags == s0.flags,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((op_off + (l as int) * 5) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (1 + l) as nat) == Some(cur),
        spec_xmm(cur, 12u8) == rk_r,
        rk.len() == 176,
        rk_r == Seq::new(16, |i: int| rk[(round * 16) as int + i]),
        op_byte == (if round == 10 { 0xddu8 } else { 0xdcu8 }),
        alu_op == (if round == 10 { SimdAluOp::Vaesenclast } else { SimdAluOp::Vaesenc }),
        st_in.len() == 8,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] st_in[k]).len() == 16,
        forall|k: int| 0 <= k < l ==> spec_xmm(cur, k as u8) == spec_aes128_round(#[trigger] st_in[k], rk, round),
        forall|k: int| l <= k < 8 ==> spec_xmm(cur, k as u8) == #[trigger] st_in[k],
        forall|r: u8| 8 <= r < 16u8 && r != 12u8 ==> spec_xmm(cur, r) == spec_xmm(s0, r),
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] code[op_off + k * 5] == 0xc4u8
            && code[op_off + k * 5 + 1] == 0xc2u8
            && code[op_off + k * 5 + 2] == (0x79u8 - (k * 8) as u8)
            && code[op_off + k * 5 + 3] == op_byte
            && code[op_off + k * 5 + 4] == (0xc4u8 + (k * 8) as u8)
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 9) == Some(sf),
        sf.regs == s0.regs,
        sf.flags == s0.flags,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add((op_off + 40) as u64),
        spec_perms_eq(s0, sf),
        spec_xmm(sf, 12u8) == rk_r,
        forall|k: int| 0 <= k < 8 ==> spec_xmm(sf, k as u8) == spec_aes128_round(#[trigger] st_in[k], rk, round),
        forall|r: u8| 8 <= r < 16u8 && r != 12u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r),
    decreases 8 - l,
{
    if l == 8 {
        cur
    } else {
        let lu = l as u8;
        let loff = op_off + (l as int) * 5;
        let b2 = code[loff + 2];
        let b4 = code[loff + 4];
        assert(((b2 ^ 0xffu8) >> 3u8 & 0x0fu8) == lu) by (bit_vector)
            requires lu < 8u8, b2 == (0x79u8 - (lu * 8u8) as u8);
        assert(b4 == ((3u8 << 6u8) | (lu << 3u8) | 4u8)) by (bit_vector)
            requires lu < 8u8, b4 == (0xc4u8 + (lu * 8u8) as u8);
        assert(b4 == spec_modrm_byte(3u8, lu, 12u8));
        lemma_vex_common_bits(lu);
        assert((b2 & 0x03u8) == 1u8 && (b2 & 0x04u8) == 0u8) by (bit_vector)
            requires lu < 8u8, b2 == (0x79u8 - (lu * 8u8) as u8);
        lemma_decode_vex3_bin_rr(code, loff, cur.rip, 0xc2u8, b2, op_byte, alu_op, false, lu, lu, 12u8);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1 + l) as int], cur, 5usize, alu_op, false, lu, lu, 12u8);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (1 + l) as nat);
        lemma_aes_round_post(cur, nxt, lu, 12u8, alu_op, round, st_in[l as int], rk, rk_r);
        lemma_aes_round_8lanes_loop(
            code, code_base, exts, idx, s0, nxt, op_off, op_byte, alu_op, round, rk, rk_r, st_in, l + 1,
        )
    }
}

/// Execute the 10 rounds (`off..off+103`) on `xmm0` for one block (`20` instructions).
proof fn lemma_aes_10_rounds_1lane(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: int,
    rk_ptr: u64,
    rk: Seq<u8>,
    init: Seq<u8>,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        off == 0x38dint || off == 0x42bint,
        exts.len() >= idx + 20,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        rk.len() == 176,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        init.len() == 16,
        spec_xmm(s0, 0u8) == init,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 20) == Some(s),
        s.regs == s0.regs,
        s.flags == s0.flags,
        s.mem == s0.mem,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add((off + 109) as u64),
        spec_perms_eq(s0, s),
        spec_xmm(s, 0u8) == spec_aes128_rounds_from(init, rk, 1),
        forall|r: u8| 1 <= r < 16u8 && r != 12u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
{
    let r1 = spec_aes128_round(init, rk, 1);
    let r2 = spec_aes128_round(r1, rk, 2);
    let r3 = spec_aes128_round(r2, rk, 3);
    let r4 = spec_aes128_round(r3, rk, 4);
    let r5 = spec_aes128_round(r4, rk, 5);
    let r6 = spec_aes128_round(r5, rk, 6);
    let r7 = spec_aes128_round(r6, rk, 7);
    let r8 = spec_aes128_round(r7, rk, 8);
    let r9 = spec_aes128_round(r8, rk, 9);
    let s1 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx, s0, off, 1, rk_ptr, rk, init);
    let s2 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 2, s1, off + 10, 2, rk_ptr, rk, r1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 2, 2);
    let s3 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 4, s2, off + 20, 3, rk_ptr, rk, r2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 4, 2);
    let s4 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 6, s3, off + 30, 4, rk_ptr, rk, r3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 6, 2);
    let s5 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 8, s4, off + 40, 5, rk_ptr, rk, r4);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 8, 2);
    let s6 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 10, s5, off + 50, 6, rk_ptr, rk, r5);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s6, 10, 2);
    let s7 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 12, s6, off + 60, 7, rk_ptr, rk, r6);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s7, 12, 2);
    let s8 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 14, s7, off + 70, 8, rk_ptr, rk, r7);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s8, 14, 2);
    let s9 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 16, s8, off + 83, 9, rk_ptr, rk, r8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s9, 16, 2);
    let s10 = lemma_aes_round_1_to_10_from_regs(code, code_base, exts, idx + 18, s9, off + 96, 10, rk_ptr, rk, r9);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s10, 18, 2);
    assert(spec_xmm(s10, 0u8) == spec_aes128_rounds_from(init, rk, 1)) by {
        let r10 = spec_aes128_round(r9, rk, 10);
        assert(spec_aes128_rounds_from(r10, rk, 11) == r10);
        assert(spec_aes128_rounds_from(r9, rk, 10) == r10);
        assert(spec_aes128_rounds_from(r8, rk, 9) == r10);
        assert(spec_aes128_rounds_from(r7, rk, 8) == r10);
        assert(spec_aes128_rounds_from(r6, rk, 7) == r10);
        assert(spec_aes128_rounds_from(r5, rk, 6) == r10);
        assert(spec_aes128_rounds_from(r4, rk, 5) == r10);
        assert(spec_aes128_rounds_from(r3, rk, 4) == r10);
        assert(spec_aes128_rounds_from(r2, rk, 3) == r10);
        assert(spec_aes128_rounds_from(r1, rk, 2) == r10);
        assert(spec_aes128_rounds_from(init, rk, 1) == r10);
    };
    s10
}

/// Epilogue (`0x4c1..0x50d`, `16` instructions): restores `xmm6..xmm12`, zeroes `xmm0..xmm5`,
/// executes `vzeroupper`, `add rsp, 136`, `ret`.
proof fn lemma_aes_ctr_epilogue(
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
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 16,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s_entry.regs.len() == 128,
        s_entry.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x4c1u64),
        entry_rsp as nat >= 136,
        entry_rsp as nat + 8 <= u64::MAX as nat + 1,
        spec_reg64(s_entry, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RSP) == (entry_rsp - 136) as u64,
        spec_mem_range_readable(s0, (entry_rsp - 136) as u64, 144),
        spec_read_u64_mem(s0.mem, entry_rsp) == ret_addr,
        forall|r: u8| 6 <= r < 13u8 ==>
            spec_mem_bytes(s0.mem, ((entry_rsp - 136) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s0, r) == spec_xmm(s_entry, r),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R9 && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s0, r) == spec_reg64(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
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
    let frame = (entry_rsp - 136) as u64;
    let s7 = lemma_aes_ctr_restore_xmm(code, code_base, exts, idx, s0, s_entry, s0, frame, 0);
    let cur = lemma_aes_ctr_zero_ymm(code, code_base, exts, idx, s0, s_entry, s7, 0);
    // [13] vzeroupper (0x502, len 3)
    lemma_decode_vzeroupper(code, 0x502int, cur.rip);
    let s14 = lemma_step_vzeroupper(code, code_base, exts[(idx + 13) as int], cur);
    lemma_exec_snoc(code, code_base, exts, idx, s0, cur, s14, 13);
    // [14] add rsp, 0x88 (0x505, len 7)
    lemma_u32_bytes_small(0x88u32);
    let s15 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x505int, exts[(idx + 14) as int], s14, false, 0x88u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, s15, 14);
    assert(spec_reg64(s15, REG_RSP) == entry_rsp);
    // [15] ret (0x50c, len 1)
    lemma_decode_ret(code, 0x50cint, s15.rip);
    lemma_mem_range_readable_subrange(s0, frame, 144, entry_rsp, 8);
    let sf = lemma_step_ret(code, code_base, exts[(idx + 15) as int], s15, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s15, sf, 15);
    assert(ymm_upper_zeroed(sf));
    assert(ymm_volatile_zeroed(sf)) by {
        assert forall|r: int, bi: int| 0 <= r < 6 && 0 <= bi < 32 implies #[trigger] sf.ymm[r * 32 + bi] == 0u8 by {
            assert(spec_ymm(cur, r as u8)[bi] == 0u8);
            assert(spec_ymm(s14, r as u8)[bi] == 0u8);
        };
    };
    assert(win64_callee_saved_xmm_eq(s_entry, sf)) by {
        assert forall|r: int, bi: int| 6 <= r < 16 && 0 <= bi < 16 implies #[trigger] sf.ymm[r * 32 + bi] == s_entry.ymm[r * 32 + bi] by {
            assert(spec_xmm(cur, r as u8)[bi] == spec_xmm(s_entry, r as u8)[bi]);
            assert(spec_xmm(s14, r as u8)[bi] == spec_xmm(cur, r as u8)[bi]);
        };
    };
    assert(win64_callee_saved_gprs_eq(s_entry, sf)) by {
        assert forall|r: u8| r == 3u8 || r == 5u8 || r == 6u8 || r == 7u8 || (12u8 <= r && r <= 15u8)
            implies spec_reg64(sf, r) == spec_reg64(s_entry, r) by {
            assert(spec_reg64(s15, r) == spec_reg64(s14, r));
            assert(spec_reg64(s0, r) == spec_reg64(s_entry, r));
        };
    };
    sf
}

/// Complete single-block CTR encryption + XOR (`0x37f..0x419`, `30` body insts after header).
proof fn lemma_aes_ctr_loop1_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
    ctr: u32,
    in_ptr: u64,
    out_ptr: u64,
    len_left: nat,
    frame_base: u64,
    orig_out_ptr: u64,
    orig_len: nat,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 30,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x37fu64),
        16 <= len_left <= u64::MAX as nat,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_reg64(s0, REG_R10) == len_left as u64,
        spec_reg64(s0, REG_R11) == out_ptr,
        spec_reg64(s0, REG_RSP) == frame_base,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_ptr as nat + 16 <= u64::MAX as nat + 1,
        out_ptr as nat + 16 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, in_ptr, 16),
        spec_mem_range_writable_ns(s0, out_ptr, 16),
        spec_ranges_disjoint(out_ptr, 16, rk_ptr, 176),
        spec_ranges_disjoint(out_ptr, 16, in_ptr, 16),
        rk.len() == 176,
        nonce.len() == 12,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        spec_xmm(s0, 8u8) == spec_ctr_state_xmm(nonce, ctr),
        spec_xmm(s0, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s0, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s0, 11u8) == Seq::new(16, |i: int| rk[i]),
        (orig_out_ptr as int) <= (out_ptr as int),
        (out_ptr as int) + 16 <= (orig_out_ptr as int) + (orig_len as int),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 30) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x375u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RCX) == rk_ptr,
        spec_reg64(s, REG_R9) == in_ptr.wrapping_add(16u64),
        spec_reg64(s, REG_R10) == (len_left - 16) as u64,
        spec_reg64(s, REG_R11) == out_ptr.wrapping_add(16u64),
        spec_reg64(s, REG_RSP) == frame_base,
        forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32)),
        spec_xmm(s, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s, 11u8) == Seq::new(16, |i: int| rk[i]),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, out_ptr, 16),
        forall|k: int| 0 <= k < 16 ==>
            #[trigger] s.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64]
                    ^ spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr))[k]),
{
    let cb = spec_aes128_ctr_block(nonce, ctr);
    let init = Seq::new(16, |i: int| cb[i] ^ rk[i]);
    // [0] vpshufb xmm0, xmm8, xmm9 (0x37f, len 5)
    lemma_vex_common_bits(0u8);
    lemma_decode_vex3_bin_rr(code, 0x37fint, s0.rip, 0xc2u8, 0x39u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 8u8, 9u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 5usize, SimdAluOp::Vpshufb, false, 0u8, 8u8, 9u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    lemma_vpshufb_128_low(spec_ymm(s0, 8u8), spec_ymm(s0, 9u8));
    lemma_vpshufb_ctr_block(nonce, ctr);
    assert(spec_xmm(s1, 0u8) =~= cb) by {
        assert(spec_ymm(s0, 8u8).subrange(0, 16) =~= spec_ctr_state_xmm(nonce, ctr));
        assert(spec_ymm(s0, 9u8).subrange(0, 16) =~= spec_ctr_bswap_mask());
        lemma_read_write_xmm_same_128(s0.ymm, 0u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s0, 8u8), spec_ymm(s0, 9u8))[i]));
    };
    // [1] vpaddd xmm8, xmm8, xmm10 (0x384, len 5)
    lemma_decode_vex3_bin_rr(code, 0x384int, s1.rip, 0x41u8, 0x39u8, 0xfeu8, SimdAluOp::Vpaddd, false, 8u8, 8u8, 10u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdAluOp::Vpaddd, false, 8u8, 8u8, 10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_vpaddd_128_low(spec_ymm(s1, 8u8), spec_ymm(s1, 10u8));
    lemma_vpaddd_ctr_inc(nonce, ctr);
    assert(spec_xmm(s2, 8u8) =~= spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32))) by {
        let v0 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s0, 8u8), spec_ymm(s0, 9u8)), false);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, 8u8);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, 10u8);
        assert(spec_ymm(s1, 8u8).subrange(0, 16) =~= spec_ctr_state_xmm(nonce, ctr));
        assert(spec_ymm(s1, 10u8).subrange(0, 16) =~= spec_ctr_inc_xmm());
        lemma_read_write_xmm_same_128(s1.ymm, 8u8, Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s1, 8u8), spec_ymm(s1, 10u8))[i]));
    };
    // [2] vpxor xmm0, xmm11, xmm0 (0x389, len 4)
    assert((0x81u8 | ((11u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xa1u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x389int, s2.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 11u8, 0u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpxor, false, 0u8, 11u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(spec_xmm(s2, 11u8) == Seq::new(16, |i: int| rk[i])) by {
        let v0 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s0, 8u8), spec_ymm(s0, 9u8)), false);
        let v1 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s1, 8u8), spec_ymm(s1, 10u8)), false);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, 11u8);
        lemma_write_ymm_preserves_other_xmm(s1, s2, 8u8, v1, 11u8);
    };
    assert(spec_xmm(s3, 0u8) =~= init) by {
        assert(spec_xmm(s2, 0u8) == cb) by {
            lemma_write_ymm_preserves_other_xmm(s1, s2, 8u8, spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s1, 8u8), spec_ymm(s1, 10u8)), false), 0u8);
        };
        let out_v = Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 11u8), spec_ymm(s2, 0u8))[i]);
        lemma_read_write_xmm_same_128(s2.ymm, 0u8, out_v);
        assert forall|i: int| 0 <= i < 16 implies out_v[i] == init[i] by {
            assert(spec_ymm(s2, 11u8)[i] == spec_xmm(s2, 11u8)[i]);
            assert(spec_ymm(s2, 0u8)[i] == spec_xmm(s2, 0u8)[i]);
            lemma_vpxor_128_low(spec_ymm(s2, 11u8), spec_ymm(s2, 0u8), i);
            let a = rk[i];
            let b = cb[i];
            assert((a ^ b) == (b ^ a)) by (bit_vector);
        };
    };
    assert(spec_xmm(s3, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32))
        && spec_xmm(s3, 9u8) == spec_ctr_bswap_mask()
        && spec_xmm(s3, 10u8) == spec_ctr_inc_xmm()
        && spec_xmm(s3, 11u8) == Seq::new(16, |i: int| rk[i])) by {
        let v0 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s0, 8u8), spec_ymm(s0, 9u8)), false);
        let v1 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s1, 8u8), spec_ymm(s1, 10u8)), false);
        let v2 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 11u8), spec_ymm(s2, 0u8)), false);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, 9u8);
        lemma_write_ymm_preserves_other_xmm(s1, s2, 8u8, v1, 9u8);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 0u8, v2, 9u8);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, 10u8);
        lemma_write_ymm_preserves_other_xmm(s1, s2, 8u8, v1, 10u8);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 0u8, v2, 10u8);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 0u8, v2, 8u8);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 0u8, v2, 11u8);
    };
    // [3..23] 10 AES rounds (0x38d..0x3fa)
    let s23 = lemma_aes_10_rounds_1lane(code, code_base, exts, idx + 3, s3, 0x38dint, rk_ptr, rk, init);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s23, 3, 20);
    let ks = spec_aes128_encrypt_block(rk, cb);
    assert(spec_xmm(s23, 0u8) == ks);
    // [23] vmovdqu xmm12, [r9] (0x3fa, len 5)
    lemma_decode_vex3_vmovdqu_base(code, 0x3faint, s23.rip, false, 0x41u8, 0x7au8, false, 12u8, REG_R9, 0u8, 0u32);
    let s24 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 23) as int], s23, 5usize, false, 12u8, REG_R9, 0i64, in_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s23, s24, 23);
    // [24] vpxor xmm0, xmm12, xmm0 (0x3ff, len 4)
    assert((0x81u8 | ((12u8 ^ 0x0fu8) << 3u8) | 0u8) == 0x99u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x3ffint, s24.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 12u8, 0u8);
    let s25 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 24) as int], s24, 4usize, SimdAluOp::Vpxor, false, 0u8, 12u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s24, s25, 24);
    let pt = spec_mem_bytes(s0.mem, in_ptr, 16);
    let ct = Seq::new(16, |k: int| pt[k] ^ ks[k]);
    assert(spec_xmm(s25, 0u8) =~= ct) by {
        let ld_v = Seq::new(32, |i: int| if i < 16 { s23.mem[(in_ptr as int + i) as u64] } else { 0u8 });
        assert(ld_v =~= spec_pad_zero_32(pt));
        lemma_read_write_xmm_same_128(s23.ymm, 12u8, pt);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, 0u8);
        let out_v = Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s24, 12u8), spec_ymm(s24, 0u8))[i]);
        lemma_read_write_xmm_same_128(s24.ymm, 0u8, out_v);
        assert forall|i: int| 0 <= i < 16 implies out_v[i] == ct[i] by {
            lemma_vpxor_128_low(spec_ymm(s24, 12u8), spec_ymm(s24, 0u8), i);
        };
    };
    assert(spec_xmm(s25, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(1u32))
        && spec_xmm(s25, 9u8) == spec_ctr_bswap_mask()
        && spec_xmm(s25, 10u8) == spec_ctr_inc_xmm()
        && spec_xmm(s25, 11u8) == Seq::new(16, |i: int| rk[i])) by {
        let ld_v = Seq::new(32, |i: int| if i < 16 { s23.mem[(in_ptr as int + i) as u64] } else { 0u8 });
        let v24 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s24, 12u8), spec_ymm(s24, 0u8)), false);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, 8u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 0u8, v24, 8u8);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, 9u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 0u8, v24, 9u8);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, 10u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 0u8, v24, 10u8);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, 11u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 0u8, v24, 11u8);
    };
    // [25] vmovdqu [r11], xmm0 (0x403, len 5)
    lemma_decode_vex3_vmovdqu_base(code, 0x403int, s25.rip, true, 0xc1u8, 0x7au8, false, 0u8, REG_R11, 0u8, 0u32);
    let s26 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 25) as int], s25, 5usize, false, REG_R11, 0i64, 0u8, out_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s25, s26, 25);
    // [26..29] add r9, 16; add r11, 16; sub r10, 16; jmp 0x375
    let s27 = {
        crate::decode_lemmas::lemma_decode_addsub_r64_imm8(code, 0x408int, s26.rip, 0u8, AluOp::Add, REG_R9, 0x10u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 26) as int], s26, 4usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Imm(16u64), 16u64, None);
        lemma_read_write_reg64_same(s26.regs, REG_R9, in_ptr.wrapping_add(16u64));
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 implies spec_reg64(st, r) == spec_reg64(s26, r) by {
            lemma_read_write_reg64_diff(s26.regs, REG_R9, r, Width::W64, true, in_ptr.wrapping_add(16u64));
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s26, s27, 26);
    let s28 = {
        crate::decode_lemmas::lemma_decode_addsub_r64_imm8(code, 0x40cint, s27.rip, 0u8, AluOp::Add, REG_R11, 0x10u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 27) as int], s27, 4usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Imm(16u64), 16u64, None);
        lemma_read_write_reg64_same(s27.regs, REG_R11, out_ptr.wrapping_add(16u64));
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R11 implies spec_reg64(st, r) == spec_reg64(s27, r) by {
            lemma_read_write_reg64_diff(s27.regs, REG_R11, r, Width::W64, true, out_ptr.wrapping_add(16u64));
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s27, s28, 27);
    let s29 = {
        crate::decode_lemmas::lemma_decode_addsub_r64_imm8(code, 0x410int, s28.rip, 5u8, AluOp::Sub, REG_R10, 0x10u8);
        let st = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 28) as int], s28, 4usize, AluOp::Sub, Width::W64, true, REG_R10, Operand::Imm(16u64), 16u64, None);
        lemma_read_write_reg64_same(s28.regs, REG_R10, (len_left - 16) as u64);
        assert forall|r: u8| 0 <= r < 16u8 && r != REG_R10 implies spec_reg64(st, r) == spec_reg64(s28, r) by {
            lemma_read_write_reg64_diff(s28.regs, REG_R10, r, Width::W64, true, (len_left - 16) as u64);
        };
        st
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s28, s29, 28);
    assert((0xffff_ff5cu32 & 0xffu32) as u8 == 0x5cu8
        && ((0xffff_ff5cu32 >> 8u32) & 0xffu32) as u8 == 0xffu8
        && ((0xffff_ff5cu32 >> 16u32) & 0xffu32) as u8 == 0xffu8
        && ((0xffff_ff5cu32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    assert(uws_x86_ct::isa::decoder::spec_sext_u32_to_u64(0xffff_ff5cu32) == 0xffff_ffff_ffff_ff5cu64) by {
        assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
        assert(spec_width_sign_bit(Width::W32) == 0x8000_0000u64);
        assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
        assert((0xffff_ff5cu64 & 0xffff_ffffu64) == 0xffff_ff5cu64) by (bit_vector);
        assert(((0xffff_ff5cu64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64) by (bit_vector);
        assert((((0xffff_ff5cu64 & 0xffff_ffffu64) | (!0xffff_ffffu64)) & 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_ff5cu64) by (bit_vector);
    };
    assert(code_base.wrapping_add(0x414u64).wrapping_add(5u64).wrapping_add(0xffff_ffff_ffff_ff5cu64)
        == code_base.wrapping_add(0x375u64)) by (bit_vector);
    let s30 = lemma_decode_step_jmp(code, code_base, 0x414int, exts[(idx + 29) as int], s29, true, 0xffff_ff5cu32, 0x375int);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s29, s30, 29);
    assert(spec_reg64(s26, REG_RCX) == rk_ptr && spec_reg64(s26, REG_R11) == out_ptr);
    assert(spec_reg64(s29, REG_RSP) == frame_base);
    assert(spec_reg64(s30, REG_RSP) == frame_base);
    assert(spec_reg64(s30, REG_RCX) == rk_ptr);
    assert(spec_reg64(s30, REG_R11) == out_ptr.wrapping_add(16u64));
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11
        implies spec_reg64(s30, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s26, r) == spec_reg64(s0, r));
        assert(spec_reg64(s27, r) == spec_reg64(s26, r));
        assert(spec_reg64(s28, r) == spec_reg64(s27, r));
        assert(spec_reg64(s29, r) == spec_reg64(s28, r));
    };
    assert(spec_reg64(s30, REG_R10) == (len_left - 16) as u64) by {
        assert(spec_reg64(s28, REG_R10) == len_left as u64);
        assert(spec_reg64(s29, REG_R10) == (len_left - 16) as u64);
    };
    assert forall|r: u8| 13 <= r < 16u8 implies spec_xmm(s30, r) == spec_xmm(s0, r) by {
        let v0 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(s0, 8u8), spec_ymm(s0, 9u8)), false);
        let v1 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(s1, 8u8), spec_ymm(s1, 10u8)), false);
        let v2 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s2, 11u8), spec_ymm(s2, 0u8)), false);
        let ld_v = Seq::new(32, |i: int| if i < 16 { s23.mem[(in_ptr as int + i) as u64] } else { 0u8 });
        let v24 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(s24, 12u8), spec_ymm(s24, 0u8)), false);
        lemma_write_ymm_preserves_other_xmm(s0, s1, 0u8, v0, r);
        lemma_write_ymm_preserves_other_xmm(s1, s2, 8u8, v1, r);
        lemma_write_ymm_preserves_other_xmm(s2, s3, 0u8, v2, r);
        lemma_write_ymm_preserves_other_xmm(s23, s24, 12u8, ld_v, r);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 0u8, v24, r);
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] s30.mem[(out_ptr as int + k) as u64]
            == (s0.mem[(in_ptr as int + k) as u64]
                ^ spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr))[k]) by {
        assert(spec_mem_bytes(s26.mem, out_ptr, 16)[k] == spec_xmm(s25, 0u8)[k]);
        assert(s30.mem[(out_ptr as int + k) as u64] == s26.mem[(out_ptr as int + k) as u64]);
    };
    s30
}

/// Complete 1-block loop (`0x375..0x419`) by induction on `len_left / 16`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_ctr_loop1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
    start_ctr: u32,
    done_bytes: nat,
    orig_in_ptr: u64,
    orig_out_ptr: u64,
    orig_len: nat,
    frame_base: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        done_bytes % 16 == 0,
        done_bytes <= orig_len,
        orig_len <= 0x1000_0000,
        exts.len() >= idx + ((orig_len - done_bytes) / 16) * 32 + 2,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x375u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_R9) == orig_in_ptr.wrapping_add(done_bytes as u64),
        spec_reg64(s0, REG_R10) == (orig_len - done_bytes) as u64,
        spec_reg64(s0, REG_R11) == orig_out_ptr.wrapping_add(done_bytes as u64),
        spec_reg64(s0, REG_RSP) == frame_base,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        orig_in_ptr as nat + orig_len <= u64::MAX as nat + 1,
        orig_out_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, orig_in_ptr, orig_len),
        spec_mem_range_writable_ns(s0, orig_out_ptr, orig_len),
        spec_ranges_disjoint(orig_out_ptr, orig_len, rk_ptr, 176),
        spec_ranges_disjoint(orig_out_ptr, orig_len, orig_in_ptr, orig_len),
        rk.len() == 176,
        nonce.len() == 12,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        spec_xmm(s0, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, (done_bytes / 16) as int)),
        spec_xmm(s0, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s0, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s0, 11u8) == Seq::new(16, |i: int| rk[i]),
    ensures
        ({
            let q1 = (orig_len - done_bytes) / 16;
            let rem = (orig_len - done_bytes) % 16;
            let end_done = done_bytes + q1 * 16;
            spec_exec_n_from(code, code_base, exts, idx, s0, (q1 * 32 + 2) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x419u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_RCX) == rk_ptr
                && spec_reg64(s, REG_R9) == orig_in_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_R10) == rem as u64
                && spec_reg64(s, REG_R11) == orig_out_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_RSP) == frame_base
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
                    spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, (end_done / 16) as int))
                && spec_xmm(s, 9u8) == spec_ctr_bswap_mask()
                && spec_xmm(s, 10u8) == spec_ctr_inc_xmm()
                && spec_xmm(s, 11u8) == Seq::new(16, |i: int| rk[i])
                && (forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
                && spec_mem_eq_outside(s0.mem, s.mem, (orig_out_ptr as int + done_bytes as int) as u64, (q1 * 16) as nat)
                && (forall|k: int| 0 <= k < (q1 * 16) as int ==>
                    #[trigger] s.mem[(orig_out_ptr as int + done_bytes as int + k) as u64]
                        == (s0.mem[(orig_in_ptr as int + done_bytes as int + k) as u64]
                            ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)))
        }),
    decreases orig_len - done_bytes,
{
    let left = orig_len - done_bytes;
    let s1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0x375int, exts[idx as int], s0, REG_R10, 0x10u32, false);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert((0x80u8 | 2u8) == 0x82u8) by (bit_vector);
    lemma_u32_bytes_small(0x9au32);
    lemma_sext_u32_small_eq(0x9au32);
    assert(code_base.wrapping_add(0x379u64).wrapping_add(6u64).wrapping_add(0x9au64)
        == code_base.wrapping_add(0x419u64)) by (bit_vector);
    assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s1.flags, 2u8) == s1.flags.cf);
    if left < 16 {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x379int, exts[(idx + 1) as int], s1, 2u8, true, 0x9au32, 0x419int, true);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        s2
    } else {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x379int, exts[(idx + 1) as int], s1, 2u8, true, 0x9au32, 0x419int, false);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        let in_p = (orig_in_ptr as int + done_bytes as int) as u64;
        let out_p = (orig_out_ptr as int + done_bytes as int) as u64;
        let ctr = spec_u32_wrapping_add(start_ctr, (done_bytes / 16) as int);
        lemma_mem_range_readable_subrange(s0, orig_in_ptr, orig_len, in_p, 16);
        lemma_mem_range_writable_subrange(s0, orig_out_ptr, orig_len, out_p, 16);
        lemma_mem_range_no_sink_subrange(s0, orig_out_ptr, orig_len, out_p, 16);
        let s3 = lemma_aes_ctr_loop1_body(
            code, code_base, exts, (idx + 2) as nat, s2, rk_ptr, nonce, rk, ctr, in_p, out_p, left as nat,
            frame_base, orig_out_ptr, orig_len,
        );
        lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 2, 30);
        lemma_mem_bytes_eq_of_outside(s0.mem, s3.mem, out_p, 16, rk_ptr, 176);
        let next_done = done_bytes + 16;
        let db = done_bytes as u64;
        let nd = next_done as u64;
        assert(in_p.wrapping_add(16u64) == orig_in_ptr.wrapping_add(nd)) by (bit_vector)
            requires
                in_p == orig_in_ptr.wrapping_add(db),
                db <= 0x1000_0000u64,
                nd == (db + 16u64);
        assert(out_p.wrapping_add(16u64) == orig_out_ptr.wrapping_add(nd)) by (bit_vector)
            requires
                out_p == orig_out_ptr.wrapping_add(db),
                db <= 0x1000_0000u64,
                nd == (db + 16u64);
        let s_end = lemma_aes_ctr_loop1(
            code, code_base, exts, idx + 32, s3, rk_ptr, nonce, rk, start_ctr,
            next_done, orig_in_ptr, orig_out_ptr, orig_len, frame_base,
        );
        let q1 = left / 16;
        lemma_exec_seq(code, code_base, exts, idx, s0, s3, s_end, 32, ((q1 - 1) * 32 + 2) as nat);
        assert((out_p as nat) == (orig_out_ptr as nat + done_bytes as nat));
        lemma_mem_eq_outside_mono(s0.mem, s3.mem, out_p, 16, out_p, (q1 * 16) as nat);
        if q1 > 1 {
            let next_out_p = orig_out_ptr.wrapping_add(next_done as u64);
            assert((next_out_p as nat) == (orig_out_ptr as nat + next_done as nat));
            lemma_mem_eq_outside_mono(s3.mem, s_end.mem, next_out_p, ((q1 - 1) * 16) as nat, out_p, (q1 * 16) as nat);
            lemma_mem_eq_outside_trans(s0.mem, s3.mem, s_end.mem, out_p, (q1 * 16) as nat);
        }
        assert forall|k: int| 0 <= k < (q1 * 16) as int implies
            #[trigger] s_end.mem[(orig_out_ptr as int + done_bytes as int + k) as u64]
                == (s0.mem[(orig_in_ptr as int + done_bytes as int + k) as u64]
                    ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)) by {
            if k < 16 {
                let oa = (orig_out_ptr as int + done_bytes as int + k) as u64;
                assert(s_end.mem[oa] == s3.mem[oa]);
                assert((done_bytes as int + k) / 16 == (done_bytes / 16) as int);
                assert((done_bytes as int + k) % 16 == k);
                assert(spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)
                    == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr))[k]);
            } else {
                let ia = (orig_in_ptr as int + done_bytes as int + k) as u64;
                assert(s3.mem[ia] == s0.mem[ia]);
                let kk = k - 16;
                assert(s_end.mem[(orig_out_ptr as int + next_done as int + kk) as u64]
                    == (s3.mem[(orig_in_ptr as int + next_done as int + kk) as u64]
                        ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, next_done as int + kk)));
            }
        };
        s_end
    }
}

/// Complete 8-block body (`0xa2..0x375`, `142` instructions after loop header).
proof fn lemma_aes_ctr_loop8_body(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
    ctr: u32,
    in_ptr: u64,
    out_ptr: u64,
    len_left: nat,
    frame_base: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx + 142,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0xa2u64),
        128 <= len_left <= u64::MAX as nat,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_reg64(s0, REG_R10) == len_left as u64,
        spec_reg64(s0, REG_R11) == out_ptr,
        spec_reg64(s0, REG_RSP) == frame_base,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_ptr as nat + 128 <= u64::MAX as nat + 1,
        out_ptr as nat + 128 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, in_ptr, 128),
        spec_mem_range_writable_ns(s0, out_ptr, 128),
        spec_ranges_disjoint(out_ptr, 128, rk_ptr, 176),
        spec_ranges_disjoint(out_ptr, 128, in_ptr, 128),
        rk.len() == 176,
        nonce.len() == 12,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        spec_xmm(s0, 8u8) == spec_ctr_state_xmm(nonce, ctr),
        spec_xmm(s0, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s0, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s0, 11u8) == Seq::new(16, |i: int| rk[i]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 142) == Some(s),
        s.regs.len() == 128,
        s.ymm.len() == 512,
        s.rip == code_base.wrapping_add(0x95u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RCX) == rk_ptr,
        spec_reg64(s, REG_R9) == in_ptr.wrapping_add(128u64),
        spec_reg64(s, REG_R10) == (len_left - 128) as u64,
        spec_reg64(s, REG_R11) == out_ptr.wrapping_add(128u64),
        spec_reg64(s, REG_RSP) == frame_base,
        forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
            spec_reg64(s, r) == spec_reg64(s0, r),
        spec_xmm(s, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(s, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s, 11u8) == Seq::new(16, |i: int| rk[i]),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r),
        spec_mem_eq_outside(s0.mem, s.mem, out_ptr, 128),
        forall|k: int| 0 <= k < 128 ==>
            #[trigger] s.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64]
                    ^ spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add((k / 16) as u32)))[k % 16]),
{
    let rk0 = Seq::new(16, |i: int| rk[i]);
    let cbs = Seq::new(8, |l: int| spec_aes128_ctr_block(nonce, ctr.wrapping_add(l as u32)));
    let inits = Seq::new(8, |l: int| Seq::new(16, |i: int| cbs[l][i] ^ rk[i]));
    // [0..16] 8 pairs of vpshufb xmm(l), xmm8, xmm9; vpaddd xmm8, xmm8, xmm10
    let s16 = lemma_aes_ctr_loop8_prep_cbs(code, code_base, exts, idx, s0, s0, nonce, ctr, rk0, cbs, 0);
    // [16..24] 8x vpxor xmm(l), xmm11, xmm(l) (0xf2..0x112)
    let s24 = lemma_aes_ctr_loop8_init_xor(code, code_base, exts, idx, s0, s16, nonce, ctr, rk, rk0, cbs, inits, 0);
    // [24..114] 10 rounds across 8 lanes (0x112..0x2dd)
    let s114 = lemma_aes_ctr_loop8_rounds(code, code_base, exts, idx, s0, s24, rk_ptr, nonce, ctr, rk, rk0, inits, inits, 1, 0x112int);
    // [114..138] 8 triples of vmovdqu xmm12, [r9+off]; vpxor xmm(l), xmm12, xmm(l); vmovdqu [r11+off], xmm(l)
    let states_final = Seq::new(8, |k: int| spec_aes128_encrypt_block(rk, cbs[k]));
    assert forall|k: int| 0 <= k < 8 implies spec_xmm(s114, k as u8) == #[trigger] states_final[k] by {
        assert(spec_aes128_encrypt_block(rk, cbs[k]) == spec_aes128_rounds_from(inits[k], rk, 1));
    };
    let cur = lemma_aes_ctr_loop8_store(code, code_base, exts, idx, s0, s114, in_ptr, out_ptr, nonce, ctr, rk0, states_final, 0);
    // [138..142] add r9, 0x80; add r11, 0x80; sub r10, 0x80; jmp 0x95
    lemma_u32_bytes_small(0x80u32);
    let s139 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0x35bint, exts[(idx + 138) as int], cur, REG_R9, false, 0x80u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, cur, s139, 138);
    let s140 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0x362int, exts[(idx + 139) as int], s139, REG_R11, false, 0x80u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s139, s140, 139);
    let s141 = lemma_decode_step_addsub_r64_imm32(code, code_base, 0x369int, exts[(idx + 140) as int], s140, REG_R10, true, 0x80u32);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s140, s141, 140);
    assert((0xffff_fd20u32 & 0xffu32) as u8 == 0x20u8
        && ((0xffff_fd20u32 >> 8u32) & 0xffu32) as u8 == 0xfdu8
        && ((0xffff_fd20u32 >> 16u32) & 0xffu32) as u8 == 0xffu8
        && ((0xffff_fd20u32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    assert(uws_x86_ct::isa::decoder::spec_sext_u32_to_u64(0xffff_fd20u32) == 0xffff_ffff_ffff_fd20u64) by {
        assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
        assert(spec_width_sign_bit(Width::W32) == 0x8000_0000u64);
        assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
        assert((0xffff_fd20u64 & 0xffff_ffffu64) == 0xffff_fd20u64) by (bit_vector);
        assert(((0xffff_fd20u64 & 0xffff_ffffu64) & 0x8000_0000u64) != 0u64) by (bit_vector);
        assert((((0xffff_fd20u64 & 0xffff_ffffu64) | (!0xffff_ffffu64)) & 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_fd20u64) by (bit_vector);
    };
    assert(code_base.wrapping_add(0x370u64).wrapping_add(5u64).wrapping_add(0xffff_ffff_ffff_fd20u64)
        == code_base.wrapping_add(0x95u64)) by (bit_vector);
    let s142 = lemma_decode_step_jmp(code, code_base, 0x370int, exts[(idx + 141) as int], s141, true, 0xffff_fd20u32, 0x95int);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s141, s142, 141);
    assert(cur.regs == s0.regs);
    assert(spec_reg64(s139, REG_RCX) == rk_ptr && spec_reg64(s140, REG_RCX) == rk_ptr && spec_reg64(s141, REG_RCX) == rk_ptr);
    assert(spec_reg64(s139, REG_RSP) == frame_base && spec_reg64(s140, REG_RSP) == frame_base && spec_reg64(s141, REG_RSP) == frame_base);
    assert(spec_reg64(s142, REG_RCX) == rk_ptr);
    assert(spec_reg64(s142, REG_RSP) == frame_base);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11
        implies spec_reg64(s142, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s139, r) == spec_reg64(cur, r));
        assert(spec_reg64(s140, r) == spec_reg64(s139, r));
        assert(spec_reg64(s141, r) == spec_reg64(s140, r));
    };
    assert(spec_reg64(s142, REG_R10) == (len_left - 128) as u64) by {
        assert(spec_reg64(s140, REG_R10) == len_left as u64);
        assert(spec_reg64(s141, REG_R10) == (len_left - 128) as u64);
    };
    s142
}

/// Complete 8-block loop (`0x95..0x375`) by induction on `len_left / 128`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_ctr_loop8(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
    start_ctr: u32,
    done_bytes: nat,
    orig_in_ptr: u64,
    orig_out_ptr: u64,
    orig_len: nat,
    frame_base: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        done_bytes % 128 == 0,
        done_bytes <= orig_len,
        orig_len <= 0x1000_0000,
        exts.len() >= idx + ((orig_len - done_bytes) / 128) * 144 + 2,
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x95u64),
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_R9) == orig_in_ptr.wrapping_add(done_bytes as u64),
        spec_reg64(s0, REG_R10) == (orig_len - done_bytes) as u64,
        spec_reg64(s0, REG_R11) == orig_out_ptr.wrapping_add(done_bytes as u64),
        spec_reg64(s0, REG_RSP) == frame_base,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        orig_in_ptr as nat + orig_len <= u64::MAX as nat + 1,
        orig_out_ptr as nat + orig_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, orig_in_ptr, orig_len),
        spec_mem_range_writable_ns(s0, orig_out_ptr, orig_len),
        spec_ranges_disjoint(orig_out_ptr, orig_len, rk_ptr, 176),
        spec_ranges_disjoint(orig_out_ptr, orig_len, orig_in_ptr, orig_len),
        rk.len() == 176,
        nonce.len() == 12,
        spec_mem_bytes(s0.mem, rk_ptr, 176) == rk,
        spec_xmm(s0, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, (done_bytes / 16) as int)),
        spec_xmm(s0, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s0, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s0, 11u8) == Seq::new(16, |i: int| rk[i]),
    ensures
        ({
            let q8 = (orig_len - done_bytes) / 128;
            let r8 = (orig_len - done_bytes) % 128;
            let end_done = done_bytes + q8 * 128;
            spec_exec_n_from(code, code_base, exts, idx, s0, (q8 * 144 + 2) as nat) == Some(s)
                && s.regs.len() == 128
                && s.ymm.len() == 512
                && s.rip == code_base.wrapping_add(0x375u64)
                && spec_perms_eq(s0, s)
                && spec_reg64(s, REG_RCX) == rk_ptr
                && spec_reg64(s, REG_R9) == orig_in_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_R10) == r8 as u64
                && spec_reg64(s, REG_R11) == orig_out_ptr.wrapping_add(end_done as u64)
                && spec_reg64(s, REG_RSP) == frame_base
                && (forall|r: u8| 0 <= r < 16u8 && r != REG_R9 && r != REG_R10 && r != REG_R11 ==>
                    spec_reg64(s, r) == spec_reg64(s0, r))
                && spec_xmm(s, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, (end_done / 16) as int))
                && spec_xmm(s, 9u8) == spec_ctr_bswap_mask()
                && spec_xmm(s, 10u8) == spec_ctr_inc_xmm()
                && spec_xmm(s, 11u8) == Seq::new(16, |i: int| rk[i])
                && (forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s, r) == spec_xmm(s0, r))
                && spec_mem_eq_outside(s0.mem, s.mem, (orig_out_ptr as int + done_bytes as int) as u64, (q8 * 128) as nat)
                && (forall|k: int| 0 <= k < (q8 * 128) as int ==>
                    #[trigger] s.mem[(orig_out_ptr as int + done_bytes as int + k) as u64]
                        == (s0.mem[(orig_in_ptr as int + done_bytes as int + k) as u64]
                            ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)))
        }),
    decreases orig_len - done_bytes,
{
    let left = orig_len - done_bytes;
    lemma_u32_bytes_small(0x80u32);
    let s1 = lemma_decode_step_cmp_r64_imm(code, code_base, 0x95int, exts[idx as int], s0, REG_R10, 0x80u32, true);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert((0x80u8 | 2u8) == 0x82u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert((0x2d3u32 & 0xffu32) as u8 == 0xd3u8
        && ((0x2d3u32 >> 8u32) & 0xffu32) as u8 == 0x02u8
        && ((0x2d3u32 >> 16u32) & 0xffu32) as u8 == 0u8
        && ((0x2d3u32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x2d3u32);
    assert(code_base.wrapping_add(0x9cu64).wrapping_add(6u64).wrapping_add(0x2d3u64)
        == code_base.wrapping_add(0x375u64)) by (bit_vector);
    assert(spec_eval_cond(s1.flags, 2u8) == s1.flags.cf);
    if left < 128 {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x9cint, exts[(idx + 1) as int], s1, 2u8, true, 0x2d3u32, 0x375int, true);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        s2
    } else {
        let s2 = lemma_decode_step_jcc(code, code_base, 0x9cint, exts[(idx + 1) as int], s1, 2u8, true, 0x2d3u32, 0x375int, false);
        lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
        let in_p = (orig_in_ptr as int + done_bytes as int) as u64;
        let out_p = (orig_out_ptr as int + done_bytes as int) as u64;
        let ctr = spec_u32_wrapping_add(start_ctr, (done_bytes / 16) as int);
        lemma_mem_range_readable_subrange(s0, orig_in_ptr, orig_len, in_p, 128);
        lemma_mem_range_writable_subrange(s0, orig_out_ptr, orig_len, out_p, 128);
        lemma_mem_range_no_sink_subrange(s0, orig_out_ptr, orig_len, out_p, 128);
        let s3 = lemma_aes_ctr_loop8_body(code, code_base, exts, (idx + 2) as nat, s2, rk_ptr, nonce, rk, ctr, in_p, out_p, left as nat, frame_base);
        lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 2, 142);
        lemma_mem_bytes_eq_of_outside(s0.mem, s3.mem, out_p, 128, rk_ptr, 176);
        let next_done = done_bytes + 128;
        let db = done_bytes as u64;
        let nd = next_done as u64;
        assert(in_p.wrapping_add(128u64) == orig_in_ptr.wrapping_add(nd)) by (bit_vector)
            requires
                in_p == orig_in_ptr.wrapping_add(db),
                db <= 0x1000_0000u64,
                nd == (db + 128u64);
        assert(out_p.wrapping_add(128u64) == orig_out_ptr.wrapping_add(nd)) by (bit_vector)
            requires
                out_p == orig_out_ptr.wrapping_add(db),
                db <= 0x1000_0000u64,
                nd == (db + 128u64);
        let s_end = lemma_aes_ctr_loop8(
            code, code_base, exts, idx + 144, s3, rk_ptr, nonce, rk, start_ctr,
            next_done, orig_in_ptr, orig_out_ptr, orig_len, frame_base,
        );
        let q8 = left / 128;
        lemma_exec_seq(code, code_base, exts, idx, s0, s3, s_end, 144, ((q8 - 1) * 144 + 2) as nat);
        assert((out_p as nat) == (orig_out_ptr as nat + done_bytes as nat));
        lemma_mem_eq_outside_mono(s0.mem, s3.mem, out_p, 128, out_p, (q8 * 128) as nat);
        if q8 > 1 {
            let next_out_p = orig_out_ptr.wrapping_add(next_done as u64);
            assert((next_out_p as nat) == (orig_out_ptr as nat + next_done as nat));
            lemma_mem_eq_outside_mono(s3.mem, s_end.mem, next_out_p, ((q8 - 1) * 128) as nat, out_p, (q8 * 128) as nat);
            lemma_mem_eq_outside_trans(s0.mem, s3.mem, s_end.mem, out_p, (q8 * 128) as nat);
        }
        assert forall|k: int| 0 <= k < (q8 * 128) as int implies
            #[trigger] s_end.mem[(orig_out_ptr as int + done_bytes as int + k) as u64]
                == (s0.mem[(orig_in_ptr as int + done_bytes as int + k) as u64]
                    ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)) by {
            if k < 128 {
                let oa = (orig_out_ptr as int + done_bytes as int + k) as u64;
                assert(s_end.mem[oa] == s3.mem[oa]);
                assert((done_bytes as int + k) / 16 == (done_bytes / 16) as int + k / 16);
                assert((done_bytes as int + k) % 16 == k % 16);
                assert(spec_u32_wrapping_add(ctr, (k / 16) as int) == spec_u32_wrapping_add(start_ctr, ((done_bytes / 16) as int + k / 16)));
                assert(spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, done_bytes as int + k)
                    == spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, ctr.wrapping_add((k / 16) as u32)))[k % 16]);
            } else {
                let ia = (orig_in_ptr as int + done_bytes as int + k) as u64;
                assert(s3.mem[ia] == s0.mem[ia]);
                let kk = k - 128;
                assert(s_end.mem[(orig_out_ptr as int + next_done as int + kk) as u64]
                    == (s3.mem[(orig_in_ptr as int + next_done as int + kk) as u64]
                        ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, next_done as int + kk)));
            }
        };
        s_end
    }
}

/// Tail byte-by-byte XOR loop (`0x4a0..0x4b5`, `6 * (rem - i)` instructions).
proof fn lemma_aes_ctr_tail_byte_loop(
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
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        1 <= rem < 16,
        i < rem,
        exts.len() >= idx + 6 * (rem - i),
        s0.regs.len() == 128,
        s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x4a0u64),
        spec_reg64(s0, REG_RAX) == i as u64,
        spec_reg64(s0, REG_R9) == in_p,
        spec_reg64(s0, REG_R10) == rem as u64,
        spec_reg64(s0, REG_R11) == out_p,
        scratch as nat >= 0x70,
        spec_reg64(s0, REG_RSP) == (scratch as int - 0x70) as u64,
        in_p as nat + rem <= u64::MAX as nat + 1,
        out_p as nat + rem <= u64::MAX as nat + 1,
        scratch as nat + 16 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, in_p, rem),
        spec_mem_range_readable(s0, scratch, 16),
        spec_mem_range_writable(s0, out_p, rem),
        spec_ranges_disjoint(out_p, rem, in_p, rem),
        spec_ranges_disjoint(out_p, rem, scratch, 16),
        ks.len() == 16,
        spec_mem_bytes(s0.mem, scratch, 16) == ks,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, (6 * (rem - i)) as nat) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(0x4b5u64),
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
    lemma_mem_range_readable_subrange(s0, scratch, 16, sc_ea, 1);
    lemma_mem_range_writable_subrange(s0, out_p, rem, out_ea, 1);
    assert(((0u8 << 3u8) | (REG_R9 & 7u8)) == 1u8) by (bit_vector);
    let s1 = lemma_decode_step_movzx_byte_base_rax(code, code_base, 0x4a0int, exts[idx as int], s0, REG_RDX, REG_R9, in_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s0, s1, 0);
    assert(sc_ea == spec_reg64(s1, 4u8).wrapping_add(spec_reg64(s1, 0u8)).wrapping_add(0x70u64));
    let s2 = lemma_decode_step_xor_dl_rsp_rax_disp(code, code_base, 0x4a5int, exts[(idx + 1) as int], s1, 1u8, 0x70u32, sc_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let s3 = lemma_decode_step_mov_byte_r11_rax_dl(code, code_base, 0x4a9int, exts[(idx + 2) as int], s2, out_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    let s4 = lemma_decode_step_inc_r64(code, code_base, 0x4adint, exts[(idx + 3) as int], s3, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    let s5 = lemma_decode_step_cmp_rax_r64(code, code_base, 0x4b0int, exts[(idx + 4) as int], s4, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    let cont = i + 1 < rem;
    assert((0x70u8 | 2u8) == 0x72u8 && (2u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_eval_cond(s5.flags, 2u8) == s5.flags.cf);
    assert(uws_x86_ct::isa::decoder::spec_sext_u8_to_u64(0xebu8) == 0xffff_ffff_ffff_ffebu64) by {
        assert(spec_width_mask(Width::W8) == 0xffu64);
        assert(spec_width_sign_bit(Width::W8) == 0x80u64);
        assert(spec_width_mask(Width::W64) == 0xffff_ffff_ffff_ffffu64);
        assert((0xebu64 & 0xffu64) == 0xebu64) by (bit_vector);
        assert(((0xebu64 & 0xffu64) & 0x80u64) != 0u64) by (bit_vector);
        assert((((0xebu64 & 0xffu64) | (!0xffu64)) & 0xffff_ffff_ffff_ffffu64) == 0xffff_ffff_ffff_ffebu64) by (bit_vector);
    };
    assert(code_base.wrapping_add(0x4b3u64).wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffebu64)
        == code_base.wrapping_add(0x4a0int as u64)) by (bit_vector);
    let s6 = lemma_decode_step_jcc(code, code_base, 0x4b3int, exts[(idx + 5) as int], s5, 2u8, false, 0xebu32, 0x4a0int, cont);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(s6.mem[out_ea] == (s0.mem[in_ea] ^ ks[i as int])) by {
        let ib = s0.mem[in_ea];
        let kb = ks[i as int];
        assert((((ib as u64) & 0xffu64) ^ (kb as u64)) as u8 == (ib ^ kb)) by (bit_vector);
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX
        implies spec_reg64(s6, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s1, r) == spec_reg64(s0, r));
        assert(spec_reg64(s2, r) == spec_reg64(s1, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
        assert(spec_reg64(s4, r) == spec_reg64(s3, r));
        assert(spec_reg64(s5, r) == spec_reg64(s4, r));
    };
    assert(spec_reg64(s6, REG_R9) == spec_reg64(s0, REG_R9));
    assert(spec_reg64(s6, REG_RSP) == spec_reg64(s0, REG_RSP));
    if cont {
        lemma_mem_bytes_eq_of_outside(s0.mem, s6.mem, out_ea, 1, scratch, 16);
        let s_end = lemma_aes_ctr_tail_byte_loop(code, code_base, exts, idx + 6, s6, in_p, out_p, scratch, rem, i + 1, ks);
        lemma_exec_seq(code, code_base, exts, idx, s0, s6, s_end, 6, (6 * (rem - i - 1)) as nat);
        lemma_mem_eq_outside_mono(s0.mem, s6.mem, out_ea, 1, out_ea, (rem - i) as nat);
        lemma_mem_eq_outside_mono(s6.mem, s_end.mem, (out_p as int + (i + 1) as int) as u64, (rem - i - 1) as nat, out_ea, (rem - i) as nat);
        lemma_mem_eq_outside_trans(s0.mem, s6.mem, s_end.mem, out_ea, (rem - i) as nat);
        assert forall|k: int| 0 <= k < (rem - i) as int implies
            #[trigger] s_end.mem[(out_p as int + i as int + k) as u64]
                == (s0.mem[(in_p as int + i as int + k) as u64] ^ ks[i as int + k]) by {
            if k == 0 {
                assert(s_end.mem[out_ea] == s6.mem[out_ea]);
            } else {
                let ia = (in_p as int + i as int + k) as u64;
                assert(s6.mem[ia] == s0.mem[ia]);
                let kk = k - 1;
                assert(s_end.mem[(out_p as int + (i + 1) as int + kk) as u64]
                    == (s6.mem[(in_p as int + (i + 1) as int + kk) as u64] ^ ks[(i + 1) as int + kk]));
            }
        };
        s_end
    } else {
        s6
    }
}

proof fn lemma_aes_ctr_save_xmm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    frame: u64,
    k: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= k <= 7,
        exts.len() >= 10,
        cur.regs.len() == 128,
        cur.ymm == s0.ymm,
        s0.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 136 <= u64::MAX as nat + 1,
        spec_mem_range_writable_ns(cur, frame, 136),
        cur.rip == code_base.wrapping_add((if k == 0 { 0x11int } else { 0x11int + 5 + ((k - 1) as int) * 6 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, 0, s0, (3 + k) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, frame, 112),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==>
            spec_mem_bytes(cur.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 10) == Some(sf),
        sf.regs == cur.regs,
        sf.ymm == s0.ymm,
        sf.rip == code_base.wrapping_add(0x3au64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, frame, 112),
        forall|r: u8| 6 <= r < 13u8 ==>
            spec_mem_bytes(sf.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
    decreases 7 - k,
{
    if k == 7 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0x11int } else { 0x11int + 5 + ((k - 1) as int) * 6 };
        let disp_kind: u8 = if k == 0 { 0u8 } else { 1u8 };
        let d32 = (k * 16) as u32;
        let slen: usize = if k == 0 { 5usize } else { 6usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_writable_subrange(cur, frame, 136, ea, 16);
        lemma_mem_range_no_sink_subrange(cur, frame, 136, ea, 16);
        if k > 0 {
            lemma_sext_u8_small_eq(d32 as u8);
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        }
        lemma_vex_common_bits(reg);
        lemma_decode_vex2_vmovdqu_store_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_store(code, code_base, exts[(3 + k) as int], cur, slen, false, REG_RSP, d32 as i64, reg, ea);
        lemma_exec_snoc(code, code_base, exts, 0, s0, cur, nxt, (3 + k) as nat);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 16, frame, 112);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, frame, 112);
        assert forall|r: u8| 6 <= r < (6 + k + 1) as u8 implies
            spec_mem_bytes(nxt.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
            if r == reg {
                assert(spec_mem_bytes(nxt.mem, ea, 16) =~= spec_xmm(cur, reg));
            } else {
                let r_ea = (frame as int + ((r - 6) as int) * 16) as u64;
                lemma_mem_bytes_eq_of_outside(cur.mem, nxt.mem, ea, 16, r_ea, 16);
            }
        };
        lemma_aes_ctr_save_xmm(code, code_base, exts, s0, nxt, frame, k + 1)
    }
}

proof fn lemma_aes_ctr_restore_xmm(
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
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= k <= 7,
        exts.len() >= idx + 7,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        spec_reg64(cur, REG_RSP) == frame,
        frame as nat + 144 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, frame, 144),
        forall|r: u8| 6 <= r < 13u8 ==>
            spec_mem_bytes(s0.mem, (frame as int + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s_entry, r),
        cur.rip == code_base.wrapping_add((if k == 0 { 0x4c1int } else { 0x4c1int + 5 + ((k - 1) as int) * 6 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, k) == Some(cur),
        forall|r: u8| 6 <= r < (6 + k) as u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x4eau64),
        spec_perms_eq(s0, sf),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s_entry, r),
    decreases 7 - k,
{
    if k == 7 {
        cur
    } else {
        let reg = (6 + k) as u8;
        let off = if k == 0 { 0x4c1int } else { 0x4c1int + 5 + ((k - 1) as int) * 6 };
        let disp_kind: u8 = if k == 0 { 0u8 } else { 1u8 };
        let d32 = (k * 16) as u32;
        let load_len: usize = if k == 0 { 5usize } else { 6usize };
        let ea = (frame as int + (k as int) * 16) as u64;
        lemma_mem_range_readable_subrange(s0, frame, 144, ea, 16);
        if k > 0 {
            lemma_sext_u8_small_eq(d32 as u8);
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        }
        lemma_vex_common_bits(reg);
        lemma_decode_vex2_vmovdqu_load_rsp(code, off, cur.rip, false, reg, disp_kind, d32);
        let nxt = lemma_step_vmovdqu_load(code, code_base, exts[(idx + k) as int], cur, load_len, false, reg, REG_RSP, d32 as i64, ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, k);
        let ld_v = Seq::new(32, |i: int| if i < 16 { cur.mem[(ea as int + i) as u64] } else { 0u8 });
        let ld_16 = spec_mem_bytes(cur.mem, ea, 16);
        assert(ld_v =~= spec_pad_zero_32(ld_16));
        lemma_read_write_xmm_same_128(cur.ymm, reg, ld_16);
        assert(spec_xmm(nxt, reg) == spec_xmm(s_entry, reg)) by {
            assert(ld_16 == spec_mem_bytes(s0.mem, (frame as int + ((reg - 6) as int) * 16) as u64, 16));
        };
        assert forall|r: u8| 6 <= r < 16u8 && r != reg implies spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            lemma_write_ymm_preserves_other_xmm(cur, nxt, reg, ld_v, r);
        };
        lemma_aes_ctr_restore_xmm(code, code_base, exts, idx, s0, s_entry, nxt, frame, k + 1)
    }
}

proof fn lemma_aes_ctr_zero_ymm(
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
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= j <= 6,
        exts.len() >= idx + 13,
        cur.regs == s0.regs,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0x4eaint + (j as int) * 4) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (7 + j) as nat) == Some(cur),
        forall|r: u8| 0 <= r < j as u8 ==> spec_ymm(cur, r) == spec_pad_zero_32(Seq::new(16, |_i: int| 0u8)),
        forall|r: u8| 6 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s_entry, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(sf),
        sf.regs == s0.regs,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x502u64),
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
        let off = 0x4eaint + (j as int) * 4;
        lemma_vex_common_bits(ju);
        assert((0x81u8 | ((ju ^ 0x0fu8) << 3u8)) == (0xf9u8 - (ju * 8u8) as u8)) by (bit_vector)
            requires ju < 6u8;
        assert(code[off + 1] == (0xf9u8 - (ju * 8u8) as u8)) by {
            if j == 0 { assert(code[0x4eb] == 0xf9u8); }
            else if j == 1 { assert(code[0x4ef] == 0xf1u8); }
            else if j == 2 { assert(code[0x4f3] == 0xe9u8); }
            else if j == 3 { assert(code[0x4f7] == 0xe1u8); }
            else if j == 4 { assert(code[0x4fb] == 0xd9u8); }
            else { assert(code[0x4ff] == 0xd1u8); }
        };
        lemma_decode_vex2_bin_rr(code, off, cur.rip, 0xefu8, SimdAluOp::Vpxor, false, ju, ju, ju);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7 + j) as int], cur, 4usize, SimdAluOp::Vpxor, false, ju, ju, ju);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (7 + j) as nat);
        let zv = spec_pad_zero_32(Seq::new(16, |i: int| spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(cur, ju), spec_ymm(cur, ju))[i]));
        assert forall|i: int| 0 <= i < 32 implies zv[i] == 0u8 by {
            if i < 16 {
                let x = spec_ymm(cur, ju)[i];
                assert((x ^ x) == 0u8) by (bit_vector);
            }
        };
        assert(zv =~= z32);
        lemma_read_write_ymm_same(cur.ymm, ju, z32);
        assert(nxt.ymm == spec_write_ymm_concrete(cur.ymm, ju, z32));
        assert(spec_ymm(nxt, ju) == z32);
        assert forall|r: u8| 0 <= r < 16u8 && r != ju implies spec_ymm(nxt, r) == spec_ymm(cur, r) && spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            lemma_read_write_ymm_diff(cur.ymm, ju, r, z32);
            lemma_write_ymm_preserves_other_xmm(cur, nxt, ju, z32, r);
        };
        lemma_aes_ctr_zero_ymm(code, code_base, exts, idx, s0, s_entry, nxt, j + 1)
    }
}

proof fn lemma_aes_ctr_loop8_prep_cbs(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    nonce: Seq<u8>,
    ctr: u32,
    rk0: Seq<u8>,
    cbs: Seq<Seq<u8>>,
    l: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= l <= 8,
        exts.len() >= idx + 16,
        nonce.len() == 12,
        cbs.len() == 8,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] cbs[k]) == spec_aes128_ctr_block(nonce, ctr.wrapping_add(k as u32)),
        cur.regs == s0.regs,
        cur.flags == s0.flags,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0xa2int + (l as int) * 10) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (l * 2) as nat) == Some(cur),
        spec_xmm(cur, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(l as u32)),
        spec_xmm(cur, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(cur, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(cur, 11u8) == rk0,
        forall|k: int| 0 <= k < l ==> spec_xmm(cur, k as u8) == #[trigger] cbs[k],
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 16) == Some(sf),
        sf.regs == s0.regs,
        sf.flags == s0.flags,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0xf2u64),
        spec_perms_eq(s0, sf),
        spec_xmm(sf, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(sf, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(sf, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(sf, 11u8) == rk0,
        forall|k: int| 0 <= k < 8 ==> spec_xmm(sf, k as u8) == #[trigger] cbs[k],
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r),
    decreases 8 - l,
{
    if l == 8 {
        cur
    } else {
        let lu = l as u8;
        let loff = 0xa2int + (l as int) * 10;
        let b4 = code[loff + 4];
        assert(b4 == ((3u8 << 6u8) | (lu << 3u8) | 1u8)) by (bit_vector)
            requires lu < 8u8, b4 == (0xc1u8 + (lu * 8u8) as u8);
        assert(b4 == spec_modrm_byte(3u8, lu, 9u8));
        lemma_vex_common_bits(lu);
        lemma_decode_vex3_bin_rr(code, loff, cur.rip, 0xc2u8, 0x39u8, 0x00u8, SimdAluOp::Vpshufb, false, lu, 8u8, 9u8);
        let n1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + l * 2) as int], cur, 5usize, SimdAluOp::Vpshufb, false, lu, 8u8, 9u8);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, n1, (l * 2) as nat);
        lemma_vpshufb_128_low(spec_ymm(cur, 8u8), spec_ymm(cur, 9u8));
        lemma_vpshufb_ctr_block(nonce, ctr.wrapping_add(l as u32));
        let v1_raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(cur, 8u8), spec_ymm(cur, 9u8));
        let v1_16 = Seq::new(16, |i: int| v1_raw[i]);
        let v1_z = spec_zero_upper_32(v1_raw, false);
        assert(spec_ymm(cur, 8u8).subrange(0, 16) =~= spec_ctr_state_xmm(nonce, ctr.wrapping_add(l as u32)));
        assert(spec_ymm(cur, 9u8).subrange(0, 16) =~= spec_ctr_bswap_mask());
        lemma_read_write_xmm_same_128(cur.ymm, lu, v1_16);
        assert(spec_xmm(n1, lu) =~= cbs[l as int]);
        assert forall|r: u8| 0 <= r < 16u8 && r != lu implies spec_xmm(n1, r) == spec_xmm(cur, r) by {
            lemma_write_ymm_preserves_other_xmm(cur, n1, lu, v1_z, r);
        };
        lemma_decode_vex3_bin_rr(code, loff + 5, n1.rip, 0x41u8, 0x39u8, 0xfeu8, SimdAluOp::Vpaddd, false, 8u8, 8u8, 10u8);
        let n2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + l * 2 + 1) as int], n1, 5usize, SimdAluOp::Vpaddd, false, 8u8, 8u8, 10u8);
        lemma_exec_snoc(code, code_base, exts, idx, s0, n1, n2, (l * 2 + 1) as nat);
        lemma_vpaddd_128_low(spec_ymm(n1, 8u8), spec_ymm(n1, 10u8));
        lemma_vpaddd_ctr_inc(nonce, ctr.wrapping_add(l as u32));
        let v2_raw = spec_eval_simd_bin(SimdAluOp::Vpaddd, spec_ymm(n1, 8u8), spec_ymm(n1, 10u8));
        let v2_16 = Seq::new(16, |i: int| v2_raw[i]);
        let v2_z = spec_zero_upper_32(v2_raw, false);
        assert(spec_ymm(n1, 8u8).subrange(0, 16) =~= spec_ctr_state_xmm(nonce, ctr.wrapping_add(l as u32)));
        assert(spec_ymm(n1, 10u8).subrange(0, 16) =~= spec_ctr_inc_xmm());
        lemma_read_write_xmm_same_128(n1.ymm, 8u8, v2_16);
        assert(spec_xmm(n2, 8u8) =~= spec_ctr_state_xmm(nonce, ctr.wrapping_add((l + 1) as u32)));
        assert forall|r: u8| 0 <= r < 16u8 && r != 8u8 implies spec_xmm(n2, r) == spec_xmm(n1, r) by {
            lemma_write_ymm_preserves_other_xmm(n1, n2, 8u8, v2_z, r);
        };
        lemma_aes_ctr_loop8_prep_cbs(code, code_base, exts, idx, s0, n2, nonce, ctr, rk0, cbs, l + 1)
    }
}

proof fn lemma_aes_ctr_loop8_init_xor(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    nonce: Seq<u8>,
    ctr: u32,
    rk: Seq<u8>,
    rk0: Seq<u8>,
    cbs: Seq<Seq<u8>>,
    inits: Seq<Seq<u8>>,
    l: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= l <= 8,
        exts.len() >= idx + 24,
        rk.len() == 176 && nonce.len() == 12,
        rk0 == Seq::new(16, |i: int| rk[i]),
        cbs.len() == 8 && inits.len() == 8,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] cbs[k]).len() == 16,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] inits[k]).len() == 16,
        forall|k: int, i: int| 0 <= k < 8 && 0 <= i < 16 ==> (#[trigger] inits[k][i]) == (cbs[k][i] ^ rk[i]),
        cur.regs == s0.regs,
        cur.flags == s0.flags,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((0xf2int + (l as int) * 4) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (16 + l) as nat) == Some(cur),
        spec_xmm(cur, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(cur, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(cur, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(cur, 11u8) == rk0,
        forall|k: int| 0 <= k < l ==> spec_xmm(cur, k as u8) == #[trigger] inits[k],
        forall|k: int| l <= k < 8 ==> spec_xmm(cur, k as u8) == #[trigger] cbs[k],
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 24) == Some(sf),
        sf.regs == s0.regs,
        sf.flags == s0.flags,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x112u64),
        spec_perms_eq(s0, sf),
        spec_xmm(sf, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(sf, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(sf, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(sf, 11u8) == rk0,
        forall|k: int| 0 <= k < 8 ==> spec_xmm(sf, k as u8) == #[trigger] inits[k],
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r),
    decreases 8 - l,
{
    if l == 8 {
        cur
    } else {
        let lu = l as u8;
        let loff = 0xf2int + (l as int) * 4;
        assert((0x81u8 | ((11u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xa1u8) by (bit_vector);
        lemma_decode_vex2_bin_rr(code, loff, cur.rip, 0xefu8, SimdAluOp::Vpxor, false, lu, 11u8, lu);
        let nxt = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 16 + l) as int], cur, 4usize, SimdAluOp::Vpxor, false, lu, 11u8, lu);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, nxt, (16 + l) as nat);
        let out_raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(cur, 11u8), spec_ymm(cur, lu));
        let out_v = Seq::new(16, |i: int| out_raw[i]);
        let out_z = spec_zero_upper_32(out_raw, false);
        lemma_read_write_xmm_same_128(cur.ymm, lu, out_v);
        assert forall|i: int| 0 <= i < 16 implies out_v[i] == inits[l as int][i] by {
            assert(spec_ymm(cur, 11u8)[i] == spec_xmm(cur, 11u8)[i]);
            assert(spec_ymm(cur, lu)[i] == spec_xmm(cur, lu)[i]);
            lemma_vpxor_128_low(spec_ymm(cur, 11u8), spec_ymm(cur, lu), i);
            let a = rk[i];
            let b = cbs[l as int][i];
            assert((a ^ b) == (b ^ a)) by (bit_vector);
        };
        assert(spec_xmm(nxt, lu) =~= inits[l as int]) by {
            assert(inits[l as int].len() == 16);
            assert forall|i: int| 0 <= i < 16 implies spec_xmm(nxt, lu)[i] == inits[l as int][i] by {
                assert(out_v[i] == inits[l as int][i]);
            };
        };
        assert forall|r: u8| 0 <= r < 16u8 && r != lu implies spec_xmm(nxt, r) == spec_xmm(cur, r) by {
            lemma_write_ymm_preserves_other_xmm(cur, nxt, lu, out_z, r);
        };
        lemma_aes_ctr_loop8_init_xor(code, code_base, exts, idx, s0, nxt, nonce, ctr, rk, rk0, cbs, inits, l + 1)
    }
}

proof fn lemma_aes_ctr_loop8_rounds(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    ctr: u32,
    rk: Seq<u8>,
    rk0: Seq<u8>,
    inits: Seq<Seq<u8>>,
    states: Seq<Seq<u8>>,
    r_idx: nat,
    r_off: int,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        1 <= r_idx <= 11,
        r_off == (if r_idx <= 8 {
            0x112int + ((r_idx - 1) as int) * 45
        } else {
            0x112int + 7 * 45 + ((r_idx - 8) as int) * 48
        }),
        exts.len() >= idx + 114,
        cur.regs == s0.regs,
        cur.flags == s0.flags,
        cur.mem == s0.mem,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add(r_off as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (24 + (r_idx - 1) * 9) as nat) == Some(cur),
        spec_reg64(cur, REG_RCX) == rk_ptr,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        spec_mem_range_readable(cur, rk_ptr, 176),
        spec_mem_bytes(cur.mem, rk_ptr, 176) == rk,
        rk.len() == 176 && nonce.len() == 12,
        inits.len() == 8 && states.len() == 8,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] states[k]).len() == 16 && spec_xmm(cur, k as u8) == states[k],
        forall|k: int| 0 <= k < 8 ==>
            spec_aes128_rounds_from(#[trigger] states[k], rk, r_idx)
                == spec_aes128_rounds_from(inits[k], rk, 1),
        spec_xmm(cur, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(cur, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(cur, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(cur, 11u8) == rk0,
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 114) == Some(sf),
        sf.regs == s0.regs,
        sf.flags == s0.flags,
        sf.mem == s0.mem,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x2ddu64),
        spec_perms_eq(s0, sf),
        spec_xmm(sf, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(sf, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(sf, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(sf, 11u8) == rk0,
        forall|k: int| 0 <= k < 8 ==> spec_xmm(sf, k as u8) == spec_aes128_rounds_from(#[trigger] inits[k], rk, 1),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r),
    decreases 11 - r_idx,
{
    if r_idx == 11 {
        assert forall|k: int| 0 <= k < 8 implies spec_xmm(cur, k as u8) == spec_aes128_rounds_from(#[trigger] inits[k], rk, 1) by {
            assert(spec_aes128_rounds_from(states[k], rk, 11) == states[k]);
        };
        cur
    } else {
        let nxt = lemma_aes_round_8lanes(
            code, code_base, exts, (idx + 24 + (r_idx - 1) * 9) as nat, cur, r_off, r_idx, rk_ptr, rk, states,
        );
        lemma_exec_seq(code, code_base, exts, idx, s0, cur, nxt, (24 + (r_idx - 1) * 9) as nat, 9);
        let next_states = Seq::new(8, |k: int| spec_aes128_round(states[k], rk, r_idx));
        let next_off = r_off + (if r_idx >= 8 { 48int } else { 45int });
        lemma_aes_ctr_loop8_rounds(
            code, code_base, exts, idx, s0, nxt, rk_ptr, nonce, ctr, rk, rk0, inits, next_states, r_idx + 1, next_off,
        )
    }
}

proof fn lemma_aes_ctr_loop8_store(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    cur: SpecConcreteState,
    in_ptr: u64,
    out_ptr: u64,
    nonce: Seq<u8>,
    ctr: u32,
    rk0: Seq<u8>,
    states: Seq<Seq<u8>>,
    l: nat,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        0 <= l <= 8,
        exts.len() >= idx + 138,
        nonce.len() == 12,
        states.len() == 8,
        forall|k: int| 0 <= k < 8 ==> (#[trigger] states[k]).len() == 16,
        in_ptr as nat + 128 <= u64::MAX as nat + 1,
        out_ptr as nat + 128 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_reg64(s0, REG_R11) == out_ptr,
        spec_mem_range_readable(s0, in_ptr, 128),
        spec_mem_range_writable_ns(s0, out_ptr, 128),
        spec_ranges_disjoint(out_ptr, 128, in_ptr, 128),
        cur.regs == s0.regs,
        cur.flags == s0.flags,
        cur.regs.len() == 128,
        cur.ymm.len() == 512,
        cur.rip == code_base.wrapping_add((if l == 0 { 0x2ddint } else { 0x2ddint + 14 + ((l - 1) as int) * 16 }) as u64),
        spec_perms_eq(s0, cur),
        spec_exec_n_from(code, code_base, exts, idx, s0, (114 + l * 3) as nat) == Some(cur),
        spec_mem_eq_outside(s0.mem, cur.mem, out_ptr, 128),
        spec_xmm(cur, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(cur, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(cur, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(cur, 11u8) == rk0,
        forall|k: int| l <= k < 8 ==> spec_xmm(cur, k as u8) == #[trigger] states[k],
        forall|k: int| 0 <= k < (l * 16) as int ==>
            #[trigger] cur.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64] ^ states[k / 16][k % 16]),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(cur, r) == spec_xmm(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 138) == Some(sf),
        sf.regs == s0.regs,
        sf.flags == s0.flags,
        sf.ymm.len() == 512,
        sf.rip == code_base.wrapping_add(0x35bu64),
        spec_perms_eq(s0, sf),
        spec_mem_eq_outside(s0.mem, sf.mem, out_ptr, 128),
        spec_xmm(sf, 8u8) == spec_ctr_state_xmm(nonce, ctr.wrapping_add(8u32)),
        spec_xmm(sf, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(sf, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(sf, 11u8) == rk0,
        forall|k: int| 0 <= k < 128 ==>
            #[trigger] sf.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64] ^ states[k / 16][k % 16]),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(sf, r) == spec_xmm(s0, r),
    decreases 8 - l,
{
    if l == 8 {
        cur
    } else {
        let lu = l as u8;
        let loff = if l == 0 { 0x2ddint } else { 0x2ddint + 14 + ((l - 1) as int) * 16 };
        let disp_kind: u8 = if l == 0 { 0u8 } else { 1u8 };
        let d32 = (l * 16) as u32;
        let mlen: usize = if l == 0 { 5usize } else { 6usize };
        let in_ea = (in_ptr as int + (l as int) * 16) as u64;
        let out_ea = (out_ptr as int + (l as int) * 16) as u64;
        lemma_mem_range_readable_subrange(s0, in_ptr, 128, in_ea, 16);
        lemma_mem_range_writable_subrange(s0, out_ptr, 128, out_ea, 16);
        lemma_mem_range_no_sink_subrange(s0, out_ptr, 128, out_ea, 16);
        lemma_mem_bytes_eq_of_outside(s0.mem, cur.mem, out_ptr, 128, in_ea, 16);
        if l > 0 {
            assert((d32 as u8) as i8 as i64 == d32 as i64) by (bit_vector)
                requires d32 < 128u32;
        }
        lemma_vex_common_bits(12u8);
        lemma_vex_common_bits(lu);
        if l > 0 {
            lemma_sext_u8_small_eq(d32 as u8);
        }
        lemma_decode_vex3_vmovdqu_base(code, loff, cur.rip, false, 0x41u8, 0x7au8, false, 12u8, REG_R9, disp_kind, d32);
        let n1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 114 + l * 3) as int], cur, mlen, false, 12u8, REG_R9, d32 as i64, in_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, cur, n1, (114 + l * 3) as nat);
        assert((0x81u8 | ((12u8 ^ 0x0fu8) << 3u8) | 0u8) == 0x99u8) by (bit_vector);
        lemma_decode_vex2_bin_rr(code, loff + mlen as int, n1.rip, 0xefu8, SimdAluOp::Vpxor, false, lu, 12u8, lu);
        let n2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 114 + l * 3 + 1) as int], n1, 4usize, SimdAluOp::Vpxor, false, lu, 12u8, lu);
        lemma_exec_snoc(code, code_base, exts, idx, s0, n1, n2, (114 + l * 3 + 1) as nat);
        let pt = spec_mem_bytes(s0.mem, in_ea, 16);
        let ct = Seq::new(16, |i: int| pt[i] ^ states[l as int][i]);
        let ld_v = Seq::new(32, |i: int| if i < 16 { cur.mem[(in_ea as int + i) as u64] } else { 0u8 });
        assert(ld_v =~= spec_pad_zero_32(pt));
        lemma_read_write_xmm_same_128(cur.ymm, 12u8, pt);
        lemma_write_ymm_preserves_other_xmm(cur, n1, 12u8, ld_v, lu);
        let xor_raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(n1, 12u8), spec_ymm(n1, lu));
        let xor_v = Seq::new(16, |i: int| xor_raw[i]);
        let xor_z = spec_zero_upper_32(xor_raw, false);
        lemma_read_write_xmm_same_128(n1.ymm, lu, xor_v);
        assert forall|i: int| 0 <= i < 16 implies xor_v[i] == ct[i] by {
            assert(spec_ymm(n1, 12u8)[i] == spec_xmm(n1, 12u8)[i]);
            assert(spec_ymm(n1, lu)[i] == spec_xmm(n1, lu)[i]);
            lemma_vpxor_128_low(spec_ymm(n1, 12u8), spec_ymm(n1, lu), i);
        };
        assert(spec_xmm(n2, lu) =~= ct);
        lemma_decode_vex3_vmovdqu_base(code, loff + mlen as int + 4, n2.rip, true, 0xc1u8, 0x7au8, false, lu, REG_R11, disp_kind, d32);
        let n3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 114 + l * 3 + 2) as int], n2, mlen, false, REG_R11, d32 as i64, lu, out_ea);
        lemma_exec_snoc(code, code_base, exts, idx, s0, n2, n3, (114 + l * 3 + 2) as nat);
        lemma_mem_eq_outside_mono(n2.mem, n3.mem, out_ea, 16, out_ptr, 128);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, n3.mem, out_ptr, 128);
        assert forall|r: u8| 0 <= r < 16u8 && r != 12u8 && r != lu implies spec_xmm(n3, r) == spec_xmm(cur, r) by {
            lemma_write_ymm_preserves_other_xmm(cur, n1, 12u8, ld_v, r);
            lemma_write_ymm_preserves_other_xmm(n1, n2, lu, xor_z, r);
        };
        assert forall|k: int| 0 <= k < ((l + 1) * 16) as int implies
            #[trigger] n3.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64] ^ states[k / 16][k % 16]) by {
            if k < (l as int) * 16 {
                let addr = (out_ptr as int + k) as u64;
                assert((addr as int) < (out_ea as int));
                assert(n3.mem[addr] == n2.mem[addr]);
                assert(n2.mem[addr] == cur.mem[addr]);
            } else {
                let bi = k - (l as int) * 16;
                assert(k / 16 == l as int && k % 16 == bi);
                assert(spec_mem_bytes(n3.mem, out_ea, 16)[bi] == spec_xmm(n2, lu)[bi]);
            }
        };
        lemma_aes_ctr_loop8_store(code, code_base, exts, idx, s0, n3, in_ptr, out_ptr, nonce, ctr, rk0, states, l + 1)
    }
}

/// Complete Verus machine-code functional-equivalence theorem for `uws_aes128_ctr_xor_aesni`.
#[verifier::rlimit(120)]
#[verifier::spinoff_prover]
pub proof fn theorem_uws_aes128_ctr_xor_aesni_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce_ptr: u64,
    start_ctr: u32,
    in_ptr: u64,
    len: usize,
    out_ptr: u64,
    entry_rsp: u64,
    ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        (len as nat) <= 0x1000_0000,
        exts.len() >= spec_aes128_ctr_steps(len as nat),
        spec_win64_entry(s0, code_base, ret_addr, 136),
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == nonce_ptr,
        (spec_reg64(s0, REG_R8) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R9) == in_ptr,
        entry_rsp as nat >= 136,
        entry_rsp as nat + 56 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, entry_rsp, 56),
        spec_read_u64_mem(s0.mem, (entry_rsp + 40) as u64) == len as u64,
        spec_read_u64_mem(s0.mem, (entry_rsp + 48) as u64) == out_ptr,
        spec_mem_range_writable_ns(s0, (entry_rsp - 136) as u64, 136),
        spec_mem_range_readable(s0, (entry_rsp - 136) as u64, 136),
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        nonce_ptr as nat + 12 <= u64::MAX as nat + 1,
        in_ptr as nat + (len as nat) <= u64::MAX as nat + 1,
        out_ptr as nat + (len as nat) <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, rk_ptr, 176),
        spec_mem_range_readable(s0, nonce_ptr, 12),
        spec_mem_range_readable(s0, in_ptr, len as nat),
        spec_mem_range_writable_ns(s0, out_ptr, len as nat),
        spec_ranges_disjoint(out_ptr, len as nat, rk_ptr, 176),
        spec_ranges_disjoint(out_ptr, len as nat, nonce_ptr, 12),
        spec_ranges_disjoint(out_ptr, len as nat, in_ptr, len as nat),
        spec_ranges_disjoint(out_ptr, len as nat, (entry_rsp - 136) as u64, 192),
        spec_ranges_disjoint((entry_rsp - 136) as u64, 136, rk_ptr, 176),
        spec_ranges_disjoint((entry_rsp - 136) as u64, 136, nonce_ptr, 12),
        spec_ranges_disjoint((entry_rsp - 136) as u64, 136, in_ptr, len as nat),
        spec_ranges_disjoint((entry_rsp - 136) as u64, 136, entry_rsp, 56),
    ensures
        spec_exec_n(code, code_base, exts, s0, spec_aes128_ctr_steps(len as nat)) == Some(sf),
        sf.regs.len() == 128,
        sf.ymm.len() == 512,
        sf.rip == ret_addr,
        spec_perms_eq(s0, sf),
        win64_callee_saved_gprs_eq(s0, sf),
        win64_callee_saved_xmm_eq(s0, sf),
        ymm_upper_zeroed(sf),
        ymm_volatile_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, out_ptr, len as nat, (entry_rsp - 136) as u64, 136),
        forall|k: int| 0 <= k < (len as int) ==>
            #[trigger] sf.mem[(out_ptr as int + k) as u64]
                == (s0.mem[(in_ptr as int + k) as u64]
                    ^ spec_aes128_ctr_stream_byte(
                        spec_mem_bytes(s0.mem, rk_ptr, 176),
                        spec_mem_bytes(s0.mem, nonce_ptr, 12),
                        start_ctr,
                        k,
                    )),
{
    let frame = (entry_rsp - 136) as u64;
    let rk = spec_mem_bytes(s0.mem, rk_ptr, 176);
    let nonce = spec_mem_bytes(s0.mem, nonce_ptr, 12);
    let is_zero = len == 0;
    assert(spec_mem_range_readable(s0, frame, 144)) by {
        assert forall|k: nat| k < 144 implies #[trigger] s0.mem_readable[((frame as nat) + k) as u64] by {
            if k < 136 {
                assert(s0.mem_readable[((frame as nat) + k) as u64]);
            } else {
                let kk = (k - 136) as nat;
                assert(s0.mem_readable[((entry_rsp as nat) + kk) as u64]);
            }
        };
    };
    let s12 = lemma_aes_ctr_prologue(code, code_base, exts, s0, rk_ptr, nonce_ptr, start_ctr, in_ptr, out_ptr, len as nat, entry_rsp);
    if is_zero {
        let sf = lemma_aes_ctr_epilogue(code, code_base, exts, 12, s12, s0, entry_rsp, ret_addr);
        lemma_exec_seq(code, code_base, exts, 0, s0, s12, sf, 12, 16);
        lemma_mem_eq_outside_to2(s0.mem, sf.mem, out_ptr, 0, frame, 136);
        return sf;
    }
    lemma_mem_bytes_eq_of_outside(s0.mem, s12.mem, frame, 136, rk_ptr, 176);
    lemma_mem_bytes_eq_of_outside(s0.mem, s12.mem, frame, 136, nonce_ptr, 12);
    lemma_mem_bytes_eq_of_outside(s0.mem, s12.mem, frame, 136, in_ptr, len as nat);
    let s28 = lemma_aes_ctr_setup(code, code_base, exts, s0, s12, rk_ptr, nonce_ptr, start_ctr, in_ptr, out_ptr, len as nat, frame, nonce, rk);
    lemma_exec_seq(code, code_base, exts, 0, s0, s12, s28, 12, 16);
    let q8 = (len as nat) / 128;
    let r8 = (len as nat) % 128;
    let q1 = r8 / 16;
    let rem = r8 % 16;
    let after8 = lemma_aes_ctr_loop8(code, code_base, exts, 28, s28, rk_ptr, nonce, rk, start_ctr, 0, in_ptr, out_ptr, len as nat, frame);
    lemma_exec_seq(code, code_base, exts, 0, s0, s28, after8, 28, q8 * 144 + 2);
    lemma_mem_bytes_eq_of_outside(s28.mem, after8.mem, out_ptr, q8 * 128, rk_ptr, 176);
    let idx1 = 28 + q8 * 144 + 2;
    let after1 = lemma_aes_ctr_loop1(code, code_base, exts, idx1, after8, rk_ptr, nonce, rk, start_ctr, q8 * 128, in_ptr, out_ptr, len as nat, frame);
    lemma_exec_seq(code, code_base, exts, 0, s0, after8, after1, idx1, q1 * 32 + 2);
    let idx_t = idx1 + q1 * 32 + 2;
    let done = q8 * 128 + q1 * 16;
    let (pre_epi, epi_idx): (SpecConcreteState, nat) = if rem == 0 {
        let t2 = lemma_aes_ctr_tail_zero(code, code_base, exts, idx_t, after1);
        lemma_exec_seq(code, code_base, exts, 0, s0, after1, t2, idx_t, 2);
        (t2, idx_t + 2)
    } else {
        lemma_mem_bytes_eq_of_outside(s28.mem, after1.mem, out_ptr, done, rk_ptr, 176);
        let sc3 = lemma_aes_ctr_tail(code, code_base, exts, idx_t, after1, rk_ptr, nonce, rk, start_ctr, done, in_ptr, out_ptr, len as nat, rem, frame);
        lemma_exec_seq(code, code_base, exts, 0, s0, after1, sc3, idx_t, 29 + 6 * rem);
        (sc3, idx_t + 29 + 6 * rem)
    };
    assert forall|r: u8| 6 <= r < 13u8 implies
        spec_mem_bytes(pre_epi.mem, ((entry_rsp - 136) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r) by {
        let r_ea = (frame as int + ((r - 6) as int) * 16) as u64;
        assert(spec_mem_bytes(s12.mem, r_ea, 16) == spec_xmm(s0, r));
        if q8 > 0 {
            lemma_mem_bytes_eq_of_outside(s28.mem, after8.mem, out_ptr, q8 * 128, r_ea, 16);
        }
        if q1 > 0 {
            lemma_mem_bytes_eq_of_outside(after8.mem, after1.mem, out_ptr.wrapping_add((q8 * 128) as u64), q1 * 16, r_ea, 16);
        }
        if rem > 0 {
            assert(spec_mem_bytes(pre_epi.mem, r_ea, 16) == spec_mem_bytes(after1.mem, r_ea, 16));
        }
    };
    let sf = lemma_aes_ctr_epilogue(code, code_base, exts, epi_idx, pre_epi, s0, entry_rsp, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, pre_epi, sf, epi_idx, 16);
    lemma_aes_ctr_combine_mem(s0.mem, s28.mem, after8.mem, after1.mem, pre_epi.mem, sf.mem, in_ptr, out_ptr, len as nat, frame, rk, nonce, start_ctr);
    sf
}

proof fn lemma_aes_ctr_prologue(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    rk_ptr: u64,
    nonce_ptr: u64,
    start_ctr: u32,
    in_ptr: u64,
    out_ptr: u64,
    len: nat,
    entry_rsp: u64,
) -> (s12: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        len <= 0x1000_0000,
        exts.len() >= 12,
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base,
        entry_rsp as nat >= 136,
        entry_rsp as nat + 56 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) == entry_rsp,
        spec_reg64(s0, REG_RCX) == rk_ptr,
        spec_reg64(s0, REG_RDX) == nonce_ptr,
        (spec_reg64(s0, REG_R8) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s0, REG_R9) == in_ptr,
        spec_mem_range_readable(s0, entry_rsp, 56),
        spec_mem_range_writable_ns(s0, (entry_rsp - 136) as u64, 136),
        spec_read_u64_mem(s0.mem, (entry_rsp + 40) as u64) == len as u64,
        spec_read_u64_mem(s0.mem, (entry_rsp + 48) as u64) == out_ptr,
    ensures
        spec_exec_n(code, code_base, exts, s0, 12) == Some(s12),
        s12.regs.len() == 128 && s12.ymm.len() == 512,
        s12.rip == code_base.wrapping_add(if len == 0 { 0x4c1u64 } else { 0x43u64 }),
        spec_perms_eq(s0, s12),
        spec_reg64(s12, REG_RCX) == rk_ptr,
        spec_reg64(s12, REG_RDX) == nonce_ptr,
        (spec_reg64(s12, REG_R8) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s12, REG_R9) == in_ptr,
        spec_reg64(s12, REG_R10) == len as u64,
        spec_reg64(s12, REG_R11) == out_ptr,
        spec_reg64(s12, REG_RSP) == (entry_rsp - 136) as u64,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s12, r) == spec_reg64(s0, r),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s12, r) == spec_xmm(s0, r),
        forall|r: u8| 6 <= r < 13u8 ==>
            spec_mem_bytes(s12.mem, ((entry_rsp - 136) + ((r - 6) as int) * 16) as u64, 16) == spec_xmm(s0, r),
        spec_mem_eq_outside(s0.mem, s12.mem, (entry_rsp - 136) as u64, 136),
{
    let frame = (entry_rsp - 136) as u64;
    lemma_decode_mov_rm64_rsp_disp(code, 0x00int, s0.rip, REG_R10, 0x28i8, true);
    lemma_mem_range_readable_subrange(s0, entry_rsp, 56, (entry_rsp + 40) as u64, 8);
    let s1 = lemma_step_mov_rm64(code, code_base, exts[0], s0, 5usize, REG_R10, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, (entry_rsp + 40) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s0, s1, 0);
    lemma_decode_mov_rm64_rsp_disp(code, 0x05int, s1.rip, REG_R11, 0x30i8, true);
    lemma_mem_range_readable_subrange(s1, entry_rsp, 56, (entry_rsp + 48) as u64, 8);
    let s2 = lemma_step_mov_rm64(code, code_base, exts[1], s1, 5usize, REG_R11, MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }, (entry_rsp + 48) as u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);
    lemma_u32_bytes_small(0x88u32);
    let s3 = lemma_decode_step_addsub_rsp_imm32(code, code_base, 0x0aint, exts[2], s2, true, 0x88u32);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s2, s3, 2);
    assert(spec_reg64(s3, REG_RSP) == frame);
    let cur = lemma_aes_ctr_save_xmm(code, code_base, exts, s0, s3, frame, 0);
    let s11 = lemma_decode_step_test_r64_self(code, code_base, 0x3aint, exts[10], cur, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 0, s0, cur, s11, 10);
    let is_zero = len == 0;
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert((0x47eu32 & 0xffu32) as u8 == 0x7eu8
        && ((0x47eu32 >> 8u32) & 0xffu32) as u8 == 0x04u8
        && ((0x47eu32 >> 16u32) & 0xffu32) as u8 == 0u8
        && ((0x47eu32 >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector);
    lemma_sext_u32_small_eq(0x47eu32);
    assert(code_base.wrapping_add(0x3du64).wrapping_add(6u64).wrapping_add(0x47eu64)
        == code_base.wrapping_add(0x4c1u64)) by (bit_vector);
    assert(spec_eval_cond(s11.flags, 4u8) == s11.flags.zf);
    let s12 = lemma_decode_step_jcc(code, code_base, 0x3dint, exts[11], s11, 4u8, true, 0x47eu32, 0x4c1int, is_zero);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s11, s12, 11);
    lemma_mem_eq_outside_mono(s0.mem, s12.mem, frame, 112, frame, 136);
    s12
}

proof fn lemma_aes_ctr_tail_zero(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx_t: nat,
    after1: SpecConcreteState,
) -> (t2: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        exts.len() >= idx_t + 2,
        after1.regs.len() == 128 && after1.ymm.len() == 512,
        after1.rip == code_base.wrapping_add(0x419u64),
        spec_reg64(after1, REG_R10) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx_t, after1, 2) == Some(t2),
        t2.regs == after1.regs && t2.ymm == after1.ymm && t2.mem == after1.mem,
        t2.rip == code_base.wrapping_add(0x4c1u64),
        spec_perms_eq(after1, t2),
{
    let t1 = lemma_decode_step_test_r64_self(code, code_base, 0x419int, exts[idx_t as int], after1, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, after1, t1, 0);
    lemma_u32_bytes_small(0x9fu32);
    lemma_sext_u32_small_eq(0x9fu32);
    assert(code_base.wrapping_add(0x41cu64).wrapping_add(6u64).wrapping_add(0x9fu64)
        == code_base.wrapping_add(0x4c1u64)) by (bit_vector);
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(spec_eval_cond(t1.flags, 4u8) == t1.flags.zf);
    let t2 = lemma_decode_step_jcc(code, code_base, 0x41cint, exts[(idx_t + 1) as int], t1, 4u8, true, 0x9fu32, 0x4c1int, true);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, t1, t2, 1);
    t2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_ctr_combine_mem(
    m0: Map<u64, u8>,
    m28: Map<u64, u8>,
    m8: Map<u64, u8>,
    m1: Map<u64, u8>,
    mp: Map<u64, u8>,
    mf: Map<u64, u8>,
    in_ptr: u64,
    out_ptr: u64,
    len: nat,
    frame: u64,
    rk: Seq<u8>,
    nonce: Seq<u8>,
    start_ctr: u32,
)
    requires
        len > 0,
        in_ptr as nat + len <= u64::MAX as nat + 1,
        out_ptr as nat + len <= u64::MAX as nat + 1,
        frame as nat + 136 <= u64::MAX as nat + 1,
        spec_ranges_disjoint(out_ptr, len, in_ptr, len),
        spec_ranges_disjoint(out_ptr, len, frame, 136),
        spec_ranges_disjoint(frame, 136, in_ptr, len),
        rk.len() == 176 && nonce.len() == 12,
        spec_mem_eq_outside(m0, m28, frame, 136),
        spec_mem_eq_outside(m28, m8, out_ptr, (len / 128) * 128),
        spec_mem_eq_outside(m8, m1, out_ptr.wrapping_add(((len / 128) * 128) as u64), ((len % 128) / 16) * 16),
        spec_mem_eq_outside2(m1, mp, (out_ptr as int + ((len / 128) * 128 + ((len % 128) / 16) * 16) as int) as u64, len % 16, (frame + 112) as u64, 16),
        mf == mp,
        forall|k: int| 0 <= k < ((len / 128) * 128) as int ==>
            #[trigger] m8[(out_ptr as int + k) as u64]
                == (m28[(in_ptr as int + k) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, k)),
        forall|k: int| 0 <= k < (((len % 128) / 16) * 16) as int ==>
            #[trigger] m1[(out_ptr as int + ((len / 128) * 128) as int + k) as u64]
                == (m8[(in_ptr as int + ((len / 128) * 128) as int + k) as u64]
                    ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, ((len / 128) * 128) as int + k)),
        forall|k: int| 0 <= k < (len % 16) as int ==>
            #[trigger] mp[(out_ptr as int + ((len / 128) * 128 + ((len % 128) / 16) * 16) as int + k) as u64]
                == (m1[(in_ptr as int + ((len / 128) * 128 + ((len % 128) / 16) * 16) as int + k) as u64]
                    ^ spec_aes128_encrypt_block(
                        rk,
                        spec_aes128_ctr_block(
                            nonce,
                            spec_u32_wrapping_add(start_ctr, (((len / 128) * 128 + ((len % 128) / 16) * 16) / 16) as int),
                        ),
                    )[k]),
    ensures
        spec_mem_eq_outside2(m0, mf, out_ptr, len, frame, 136),
        forall|k: int| 0 <= k < len as int ==>
            #[trigger] mf[(out_ptr as int + k) as u64]
                == (m0[(in_ptr as int + k) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, k)),
{
    let q8 = len / 128;
    let r8 = len % 128;
    let q1 = r8 / 16;
    let rem = r8 % 16;
    let d8 = q8 * 128;
    let done = d8 + q1 * 16;
    assert(spec_mem_eq_outside2(m0, mf, out_ptr, len, frame, 136)) by {
        assert forall|a: u64|
            !((out_ptr as int) <= (a as int) && (a as int) < (out_ptr as int) + (len as int))
                && !((frame as int) <= (a as int) && (a as int) < (frame as int) + 136)
            implies mf[a] == m0[a] by {
            assert(m28[a] == m0[a]);
            assert(m8[a] == m28[a]);
            assert(m1[a] == m8[a]);
            assert(mp[a] == m1[a]);
        };
    };
    assert forall|k: int| 0 <= k < len as int implies
        #[trigger] mf[(out_ptr as int + k) as u64]
            == (m0[(in_ptr as int + k) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, k)) by {
        let ia = (in_ptr as int + k) as u64;
        let oa = (out_ptr as int + k) as u64;
        assert(m28[ia] == m0[ia]);
        if k < d8 as int {
            assert(m1[oa] == m8[oa]) by {
                if q1 > 0 {
                    assert((oa as int) < (out_ptr.wrapping_add(d8 as u64) as int));
                }
            };
            assert(mp[oa] == m1[oa]);
        } else if k < done as int {
            let kk = k - d8 as int;
            assert(m8[ia] == m28[ia]);
            assert(mp[oa] == m1[oa]);
            assert(m1[(out_ptr as int + d8 as int + kk) as u64]
                == (m8[(in_ptr as int + d8 as int + kk) as u64] ^ spec_aes128_ctr_stream_byte(rk, nonce, start_ctr, d8 as int + kk)));
        } else {
            let kk = k - done as int;
            assert(m8[ia] == m28[ia]);
            assert(m1[ia] == m8[ia]);
            assert((done / 16) as int == k / 16 && kk == k % 16);
            assert(mp[(out_ptr as int + done as int + kk) as u64]
                == (m1[(in_ptr as int + done as int + kk) as u64]
                    ^ spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, spec_u32_wrapping_add(start_ctr, (done / 16) as int)))[kk]));
        }
    };
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_aes_ctr_setup(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    s12: SpecConcreteState,
    rk_ptr: u64,
    nonce_ptr: u64,
    start_ctr: u32,
    in_ptr: u64,
    out_ptr: u64,
    len: nat,
    frame: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
) -> (s28: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        exts.len() >= 28,
        s12.regs.len() == 128,
        s12.ymm.len() == 512,
        s12.rip == code_base.wrapping_add(0x43u64),
        spec_reg64(s12, REG_RCX) == rk_ptr,
        spec_reg64(s12, REG_RDX) == nonce_ptr,
        (spec_reg64(s12, REG_R8) & 0xffff_ffffu64) == start_ctr as u64,
        spec_reg64(s12, REG_R9) == in_ptr,
        spec_reg64(s12, REG_R10) == len as u64,
        spec_reg64(s12, REG_R11) == out_ptr,
        spec_reg64(s12, REG_RSP) == frame,
        spec_mem_range_readable(s12, rk_ptr, 176),
        spec_mem_range_readable(s12, nonce_ptr, 12),
        nonce.len() == 12 && rk.len() == 176,
        spec_mem_bytes(s12.mem, nonce_ptr, 12) == nonce,
        spec_mem_bytes(s12.mem, rk_ptr, 176) == rk,
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s12, r) == spec_xmm(s0, r),
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s12, r) == spec_reg64(s0, r),
    ensures
        spec_exec_n_from(code, code_base, exts, 12, s12, 16) == Some(s28),
        s28.regs.len() == 128 && s28.ymm.len() == 512,
        s28.mem == s12.mem,
        s28.rip == code_base.wrapping_add(0x95u64),
        spec_perms_eq(s12, s28),
        spec_reg64(s28, REG_RCX) == rk_ptr,
        spec_reg64(s28, REG_R9) == in_ptr,
        spec_reg64(s28, REG_R10) == len as u64,
        spec_reg64(s28, REG_R11) == out_ptr,
        spec_reg64(s28, REG_RSP) == frame,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_R10 && r != REG_R11 && r != REG_RSP ==>
            spec_reg64(s28, r) == spec_reg64(s0, r),
        spec_xmm(s28, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, 0)),
        spec_xmm(s28, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(s28, 10u8) == spec_ctr_inc_xmm(),
        spec_xmm(s28, 11u8) == Seq::new(16, |i: int| rk[i]),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s28, r) == spec_xmm(s0, r),
{
    lemma_mem_range_readable_subrange(s12, nonce_ptr, 12, nonce_ptr, 8);
    assert(((if 8u8 >= 8u8 { 0x78u8 } else { 0xf8u8 }) | 2u8) == 0x7au8
        && ((if 0u8 >= 8u8 { 0x78u8 } else { 0xf8u8 }) | 1u8) == 0xf9u8
        && (0x81u8 | ((11u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xa1u8
        && (0x81u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xf9u8
        && (0x01u8 | ((8u8 ^ 0x0fu8) << 3u8) | 0u8) == 0x39u8
        && (0x01u8 | ((9u8 ^ 0x0fu8) << 3u8) | 0u8) == 0x31u8
        && (0xe1u8 & 0xdfu8) == 0xc1u8
        && (0x61u8 & 0xffu8) == 0x61u8 && (0xe1u8 & 0xffu8) == 0xe1u8
        && (0x01u8 | ((10u8 ^ 0x0fu8) << 3u8) | 0u8) == 0x29u8
        && (0x29u8 & 0x03u8) == 1u8 && (0x29u8 & 0x04u8) == 0u8 && (((0x29u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 10u8) by (bit_vector);
    lemma_vex_common_bits(8u8);
    lemma_vex_common_bits(9u8);
    lemma_vex_common_bits(10u8);
    lemma_vex_common_bits(11u8);
    lemma_vex_common_bits(0u8);
    lemma_decode_vex_mov_mem_to_xmm(code, 0x43int, s12.rip, false, true, 8u8, REG_RDX, 0u8, 0u32);
    let s13 = lemma_step_vmovq_to_xmm_mem(code, code_base, exts[12], s12, 4usize, 8u8, REG_RDX, 0i64, nonce_ptr);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s12, s13, 0);
    lemma_mem_range_readable_subrange(s13, nonce_ptr, 12, (nonce_ptr + 8) as u64, 4);
    lemma_sext_u8_small_eq(8u8);
    lemma_decode_vex_mov_mem_to_xmm(code, 0x47int, s13.rip, false, false, 0u8, REG_RDX, 1u8, 8u32);
    let s14 = lemma_step_vmovd_to_xmm_mem(code, code_base, exts[13], s13, 5usize, 0u8, REG_RDX, 8i64, (nonce_ptr + 8) as u64);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s13, s14, 1);
    lemma_decode_vex2_bin_rr(code, 0x4cint, s14.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 8u8, 8u8, 0u8);
    let s15 = lemma_step_simd_bin_rr(code, code_base, exts[14], s14, 4usize, SimdAluOp::Vpunpcklqdq, false, 8u8, 8u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s14, s15, 2);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x50int, s15.rip, false, 0u8, REG_R8);
    let s16 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[15], s15, 5usize, 0u8, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s15, s16, 3);
    lemma_decode_vex2_shift_imm(code, 0x55int, s16.rip, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 0u8, 0u8, 12u8);
    let s17 = lemma_step_simd_shift_imm(code, code_base, exts[16], s16, 5usize, SimdShiftImmOp::Vpslldq, false, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s16, s17, 4);
    lemma_decode_vex2_bin_rr(code, 0x5aint, s17.rip, 0xebu8, SimdAluOp::Vpor, false, 8u8, 8u8, 0u8);
    let s18 = lemma_step_simd_bin_rr(code, code_base, exts[17], s17, 4usize, SimdAluOp::Vpor, false, 8u8, 8u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s17, s18, 5);
    assert(spec_xmm(s18, 8u8) =~= spec_ctr_state_xmm(nonce, start_ctr)) by {
        assert(spec_xmm(s13, 8u8) =~= Seq::new(16, |i: int| if i < 8 { nonce[i] } else { 0u8 }));
        assert(spec_xmm(s14, 0u8) =~= Seq::new(16, |i: int| if i < 4 { nonce[8 + i] } else { 0u8 }));
        assert(spec_xmm(s15, 8u8) =~= Seq::new(16, |i: int| if i < 12 { nonce[i] } else { 0u8 }));
        assert(spec_xmm(s16, 0u8) =~= Seq::new(16, |i: int| if i < 4 { spec_u32_byte(start_ctr, i) } else { 0u8 })) by {
            assert((spec_reg64(s15, REG_R8) & 0xffff_ffffu64) as u32 == start_ctr);
            lemma_u32_byte_eq_be(start_ctr);
        };
        assert(spec_xmm(s17, 0u8) =~= Seq::new(16, |i: int| if i >= 12 { spec_u32_byte(start_ctr, i - 12) } else { 0u8 })) by {
            assert forall|i: int| 0 <= i < 16 implies spec_xmm(s17, 0u8)[i] == (if i >= 12 { spec_u32_byte(start_ctr, i - 12) } else { 0u8 }) by {
                if i >= 12 {
                    assert(spec_xmm(s16, 0u8)[i - 12] == spec_u32_byte(start_ctr, i - 12));
                }
            };
        };
        let v16 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s15, REG_R8) & 0xffff_ffffu64, i) } else { 0u8 });
        lemma_write_ymm_preserves_other_xmm(s15, s16, 0u8, v16, 8u8);
        let v17 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s16, 0u8), 12u8), false);
        lemma_write_ymm_preserves_other_xmm(s16, s17, 0u8, v17, 8u8);
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s18, 8u8)[i] == spec_ctr_state_xmm(nonce, start_ctr)[i] by {
            assert(spec_ymm(s17, 8u8)[i] == spec_xmm(s17, 8u8)[i]);
            assert(spec_ymm(s17, 0u8)[i] == spec_xmm(s17, 0u8)[i]);
            if i < 12 {
                assert((nonce[i] | 0u8) == nonce[i]) by (bit_vector);
            } else {
                let b = spec_u32_byte(start_ctr, i - 12);
                assert((0u8 | b) == b) by (bit_vector);
            }
        };
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x60) == Some((0x0706_0504_0302_0100u64, 0x68usize))) by {
        assert(code[0x60] == 0x00u8 && code[0x61] == 0x01u8 && code[0x62] == 0x02u8 && code[0x63] == 0x03u8
            && code[0x64] == 0x04u8 && code[0x65] == 0x05u8 && code[0x66] == 0x06u8 && code[0x67] == 0x07u8);
        let lo = (0x00u64 | (0x01u64 << 8) | (0x02u64 << 16) | (0x03u64 << 24)) as u64;
        let hi = (0x04u64 | (0x05u64 << 8) | (0x06u64 << 16) | (0x07u64 << 24)) as u64;
        assert(((lo | (hi << 32)) as u64) == 0x0706_0504_0302_0100u64) by (bit_vector)
            requires
                lo == ((0x00u64 | (0x01u64 << 8) | (0x02u64 << 16) | (0x03u64 << 24)) as u64),
                hi == ((0x04u64 | (0x05u64 << 8) | (0x06u64 << 16) | (0x07u64 << 24)) as u64);
    };
    lemma_decode_mov_abs_ri64(code, 0x5eint, s18.rip, REG_RAX, 0x0706_0504_0302_0100u64);
    let s19 = lemma_step_mov_ri(code, code_base, exts[18], s18, 10usize, Width::W64, true, REG_RAX, 0x0706_0504_0302_0100u64);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s18, s19, 6);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x68int, s19.rip, true, 9u8, REG_RAX);
    let s20 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[19], s19, 5usize, 9u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s19, s20, 7);
    assert(uws_x86_ct::isa::decoder::spec_read_u64_le(code, 0x6f) == Some((0x0c0d_0e0f_0b0a_0908u64, 0x77usize))) by {
        assert(code[0x6f] == 0x08u8 && code[0x70] == 0x09u8 && code[0x71] == 0x0au8 && code[0x72] == 0x0bu8
            && code[0x73] == 0x0fu8 && code[0x74] == 0x0eu8 && code[0x75] == 0x0du8 && code[0x76] == 0x0cu8);
        let lo = (0x08u64 | (0x09u64 << 8) | (0x0au64 << 16) | (0x0bu64 << 24)) as u64;
        let hi = (0x0fu64 | (0x0eu64 << 8) | (0x0du64 << 16) | (0x0cu64 << 24)) as u64;
        assert(((lo | (hi << 32)) as u64) == 0x0c0d_0e0f_0b0a_0908u64) by (bit_vector)
            requires
                lo == ((0x08u64 | (0x09u64 << 8) | (0x0au64 << 16) | (0x0bu64 << 24)) as u64),
                hi == ((0x0fu64 | (0x0eu64 << 8) | (0x0du64 << 16) | (0x0cu64 << 24)) as u64);
    };
    lemma_decode_mov_abs_ri64(code, 0x6dint, s20.rip, REG_RAX, 0x0c0d_0e0f_0b0a_0908u64);
    let s21 = lemma_step_mov_ri(code, code_base, exts[20], s20, 10usize, Width::W64, true, REG_RAX, 0x0c0d_0e0f_0b0a_0908u64);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s20, s21, 8);
    lemma_decode_vex_mov_gpr_to_xmm(code, 0x77int, s21.rip, true, 0u8, REG_RAX);
    let s22 = lemma_step_vmovq_to_xmm_reg(code, code_base, exts[21], s21, 5usize, 0u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s21, s22, 9);
    lemma_decode_vex2_bin_rr(code, 0x7cint, s22.rip, 0x6cu8, SimdAluOp::Vpunpcklqdq, false, 9u8, 9u8, 0u8);
    let s23 = lemma_step_simd_bin_rr(code, code_base, exts[22], s22, 4usize, SimdAluOp::Vpunpcklqdq, false, 9u8, 9u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s22, s23, 10);
    assert(spec_xmm(s23, 9u8) =~= spec_ctr_bswap_mask()) by {
        assert(spec_reg64(s19, REG_RAX) == 0x0706_0504_0302_0100u64);
        assert(spec_reg64(s21, REG_RAX) == 0x0c0d_0e0f_0b0a_0908u64);
        assert(spec_xmm(s20, 9u8) =~= Seq::new(16, |i: int| if i < 8 { i as u8 } else { 0u8 })) by {
            assert((0x0706_0504_0302_0100u64 & 0xffu64) as u8 == 0u8
                && ((0x0706_0504_0302_0100u64 >> 8u64) & 0xffu64) as u8 == 1u8
                && ((0x0706_0504_0302_0100u64 >> 16u64) & 0xffu64) as u8 == 2u8
                && ((0x0706_0504_0302_0100u64 >> 24u64) & 0xffu64) as u8 == 3u8
                && ((0x0706_0504_0302_0100u64 >> 32u64) & 0xffu64) as u8 == 4u8
                && ((0x0706_0504_0302_0100u64 >> 40u64) & 0xffu64) as u8 == 5u8
                && ((0x0706_0504_0302_0100u64 >> 48u64) & 0xffu64) as u8 == 6u8
                && ((0x0706_0504_0302_0100u64 >> 56u64) & 0xffu64) as u8 == 7u8) by (bit_vector);
        };
        assert(spec_xmm(s22, 0u8) =~= Seq::new(16, |i: int| if i < 4 { (8 + i) as u8 } else if i < 8 { (19 - i) as u8 } else { 0u8 })) by {
            assert((0x0c0d_0e0f_0b0a_0908u64 & 0xffu64) as u8 == 8u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 8u64) & 0xffu64) as u8 == 9u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 16u64) & 0xffu64) as u8 == 10u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 24u64) & 0xffu64) as u8 == 11u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 32u64) & 0xffu64) as u8 == 15u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 40u64) & 0xffu64) as u8 == 14u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 48u64) & 0xffu64) as u8 == 13u8
                && ((0x0c0d_0e0f_0b0a_0908u64 >> 56u64) & 0xffu64) as u8 == 12u8) by (bit_vector);
        };
        let v22 = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(spec_reg64(s21, REG_RAX), i) } else { 0u8 });
        lemma_write_ymm_preserves_other_xmm(s21, s22, 0u8, v22, 9u8);
        assert(spec_xmm(s22, 9u8) == spec_xmm(s20, 9u8));
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(s23, 9u8)[i] == spec_ctr_bswap_mask()[i] by {
            assert(spec_ymm(s22, 9u8)[i] == spec_xmm(s22, 9u8)[i]);
            assert(spec_ymm(s22, 0u8)[i] == spec_xmm(s22, 0u8)[i]);
            if i < 8 {
                assert(spec_xmm(s23, 9u8)[i] == spec_xmm(s22, 9u8)[i]);
            } else {
                assert(spec_xmm(s23, 9u8)[i] == spec_xmm(s22, 0u8)[i - 8]);
            }
        };
    };
    assert(uws_x86_ct::isa::decoder::spec_read_u32_le(code, 0x81) == Some((1u32, 0x85usize))) by {
        assert(code[0x81] == 0x01u8 && code[0x82] == 0x00u8 && code[0x83] == 0x00u8 && code[0x84] == 0x00u8);
        assert(((0x01u32 | (0x00u32 << 8) | (0x00u32 << 16) | (0x00u32 << 24)) as u32) == 1u32) by (bit_vector);
    };
    lemma_decode_mov_ri32(code, 0x80int, s23.rip, REG_RAX, 1u32);
    let s24 = lemma_step_mov_ri(code, code_base, exts[23], s23, 5usize, Width::W32, true, REG_RAX, 1u64);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s23, s24, 11);
    assert(code[0x85] == 0xc5u8 && code[0x86] == 0x79u8 && code[0x87] == 0x6eu8 && code[0x88] == 0xd0u8);
    assert(((0x79u8 & 0x80u8) == 0u8) == true
        && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8
        && ((0x79u8 & 0x04u8) != 0u8) == false
        && (0x79u8 & 0x03u8) == 1u8) by (bit_vector);
    crate::simd_exec_aead::lemma_decode_vex2_payload(code, 0x85int, s24.rip, 0x79u8, true, 0u8, false, 1u8);
    crate::simd_exec_aead::lemma_modrm_reg_reg(code, 0x88int, true, false, false, 10u8, REG_RAX);
    let s25 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[24], s24, 4usize, 10u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s24, s25, 12);
    lemma_decode_vex3_shift_imm(code, 0x89int, s25.rip, 0xc1u8, 0x29u8, 0x73u8, 7u8, SimdShiftImmOp::Vpslldq, false, 10u8, 10u8, 12u8);
    let s26 = lemma_step_simd_shift_imm(code, code_base, exts[25], s25, 6usize, SimdShiftImmOp::Vpslldq, false, 10u8, 10u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s25, s26, 13);
    assert(spec_xmm(s26, 10u8) =~= spec_ctr_inc_xmm()) by {
        assert(spec_reg64(s24, REG_RAX) == 1u64);
        assert(((1u64 & 0xffff_ffffu64) & 0xffu64) as u8 == 1u8
            && (((1u64 & 0xffff_ffffu64) >> 8u64) & 0xffu64) as u8 == 0u8
            && (((1u64 & 0xffff_ffffu64) >> 16u64) & 0xffu64) as u8 == 0u8
            && (((1u64 & 0xffff_ffffu64) >> 24u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
        assert(spec_xmm(s25, 10u8) =~= Seq::new(16, |i: int| if i == 0 { 1u8 } else { 0u8 }));
    };
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s26, r) == spec_reg64(s12, r) by {
        assert(s18.regs == s12.regs);
        lemma_read_write_reg64_diff(s18.regs, REG_RAX, r, Width::W64, true, 0x0706_0504_0302_0100u64);
        assert(spec_reg64(s19, r) == spec_reg64(s18, r));
        assert(s20.regs == s19.regs);
        lemma_read_write_reg64_diff(s20.regs, REG_RAX, r, Width::W64, true, 0x0c0d_0e0f_0b0a_0908u64);
        assert(spec_reg64(s21, r) == spec_reg64(s20, r));
        assert(s23.regs == s21.regs);
        lemma_read_write_reg64_diff(s23.regs, REG_RAX, r, Width::W32, true, 1u64);
        assert(spec_reg64(s24, r) == spec_reg64(s23, r));
        assert(s26.regs == s24.regs);
    };
    lemma_mem_range_readable_subrange(s26, rk_ptr, 176, rk_ptr, 16);
    lemma_decode_vex2_vmovdqu_load_base(code, 0x8fint, s26.rip, false, 11u8, REG_RCX, 0u8, 0u32);
    let s27 = lemma_step_vmovdqu_load(code, code_base, exts[26], s26, 4usize, false, 11u8, REG_RCX, 0i64, rk_ptr);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s26, s27, 14);
    assert(spec_xmm(s27, 11u8) =~= Seq::new(16, |i: int| rk[i])) by {
        lemma_read_write_xmm_same_128(s26.ymm, 11u8, spec_mem_bytes(s26.mem, rk_ptr, 16));
    };
    lemma_decode_xor_rr32(code, 0x93int, s27.rip, REG_RAX, REG_RAX);
    let s28 = lemma_step_alu_reg_dst(code, code_base, exts[27], s27, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s27.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 12, s12, s27, s28, 15);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(s28, r) == spec_reg64(s12, r) by {
        lemma_read_write_reg64_diff(s27.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    assert(spec_xmm(s28, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, 0))
        && spec_xmm(s28, 9u8) == spec_ctr_bswap_mask()
        && spec_xmm(s28, 10u8) == spec_ctr_inc_xmm()
        && spec_xmm(s28, 11u8) == Seq::new(16, |i: int| rk[i])
        && (forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(s28, r) == spec_xmm(s0, r))) by {
        let v13 = Seq::new(32, |i: int| if i < 8 { s12.mem[(nonce_ptr as int + i) as u64] } else { 0u8 });
        let v14 = Seq::new(32, |i: int| if i < 4 { s13.mem[((nonce_ptr + 8) as int + i) as u64] } else { 0u8 });
        let v15 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s14, 8u8), spec_ymm(s14, 0u8)), false);
        let v16 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s15, REG_R8) & 0xffff_ffffu64, i) } else { 0u8 });
        let v17 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s16, 0u8), 12u8), false);
        let v18 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpor, spec_ymm(s17, 8u8), spec_ymm(s17, 0u8)), false);
        let v20 = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(spec_reg64(s19, REG_RAX), i) } else { 0u8 });
        let v22 = Seq::new(32, |i: int| if i < 8 { spec_extract_byte(spec_reg64(s21, REG_RAX), i) } else { 0u8 });
        let v23 = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_ymm(s22, 9u8), spec_ymm(s22, 0u8)), false);
        let v25 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(s24, REG_RAX) & 0xffff_ffffu64, i) } else { 0u8 });
        let v26 = spec_zero_upper_32(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslldq, spec_ymm(s25, 10u8), 12u8), false);
        let v27 = Seq::new(32, |i: int| if i < 16 { s26.mem[(rk_ptr as int + i) as u64] } else { 0u8 });
        lemma_write_ymm_preserves_other_xmm(s19, s20, 9u8, v20, 8u8);
        lemma_write_ymm_preserves_other_xmm(s21, s22, 0u8, v22, 8u8);
        lemma_write_ymm_preserves_other_xmm(s22, s23, 9u8, v23, 8u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 10u8, v25, 8u8);
        lemma_write_ymm_preserves_other_xmm(s25, s26, 10u8, v26, 8u8);
        lemma_write_ymm_preserves_other_xmm(s26, s27, 11u8, v27, 8u8);
        lemma_write_ymm_preserves_other_xmm(s24, s25, 10u8, v25, 9u8);
        lemma_write_ymm_preserves_other_xmm(s25, s26, 10u8, v26, 9u8);
        lemma_write_ymm_preserves_other_xmm(s26, s27, 11u8, v27, 9u8);
        lemma_write_ymm_preserves_other_xmm(s26, s27, 11u8, v27, 10u8);
        assert forall|r: u8| 13 <= r < 16u8 implies spec_xmm(s28, r) == spec_xmm(s0, r) by {
            lemma_write_ymm_preserves_other_xmm(s12, s13, 8u8, v13, r);
            lemma_write_ymm_preserves_other_xmm(s13, s14, 0u8, v14, r);
            lemma_write_ymm_preserves_other_xmm(s14, s15, 8u8, v15, r);
            lemma_write_ymm_preserves_other_xmm(s15, s16, 0u8, v16, r);
            lemma_write_ymm_preserves_other_xmm(s16, s17, 0u8, v17, r);
            lemma_write_ymm_preserves_other_xmm(s17, s18, 8u8, v18, r);
            lemma_write_ymm_preserves_other_xmm(s19, s20, 9u8, v20, r);
            lemma_write_ymm_preserves_other_xmm(s21, s22, 0u8, v22, r);
            lemma_write_ymm_preserves_other_xmm(s22, s23, 9u8, v23, r);
            lemma_write_ymm_preserves_other_xmm(s24, s25, 10u8, v25, r);
            lemma_write_ymm_preserves_other_xmm(s25, s26, 10u8, v26, r);
            lemma_write_ymm_preserves_other_xmm(s26, s27, 11u8, v27, r);
        };
    };
    s28
}

proof fn lemma_aes_ctr_tail(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx_t: nat,
    after1: SpecConcreteState,
    rk_ptr: u64,
    nonce: Seq<u8>,
    rk: Seq<u8>,
    start_ctr: u32,
    done: nat,
    in_ptr: u64,
    out_ptr: u64,
    len: nat,
    rem: nat,
    frame: u64,
) -> (sc3: SpecConcreteState)
    requires
        code == UWS_AES128_CTR_XOR_AESNI_BYTES@,
        code_base as nat + AES128_CTR_LEN <= u64::MAX as nat + 1,
        1 <= rem < 16,
        done + rem == len,
        done % 16 == 0,
        len <= 0x1000_0000,
        exts.len() >= idx_t + 29 + 6 * rem,
        after1.regs.len() == 128 && after1.ymm.len() == 512,
        after1.rip == code_base.wrapping_add(0x419u64),
        spec_reg64(after1, REG_RCX) == rk_ptr,
        spec_reg64(after1, REG_R9) == (in_ptr as int + done as int) as u64,
        spec_reg64(after1, REG_R10) == rem as u64,
        spec_reg64(after1, REG_R11) == (out_ptr as int + done as int) as u64,
        spec_reg64(after1, REG_RSP) == frame,
        rk_ptr as nat + 176 <= u64::MAX as nat + 1,
        in_ptr as nat + len <= u64::MAX as nat + 1,
        out_ptr as nat + len <= u64::MAX as nat + 1,
        frame as nat + 136 <= u64::MAX as nat + 1,
        spec_mem_range_readable(after1, rk_ptr, 176),
        spec_mem_range_readable(after1, in_ptr, len),
        spec_mem_range_readable(after1, frame, 136),
        spec_mem_range_writable_ns(after1, out_ptr, len),
        spec_mem_range_writable_ns(after1, frame, 136),
        spec_ranges_disjoint(out_ptr, len, rk_ptr, 176),
        spec_ranges_disjoint(out_ptr, len, in_ptr, len),
        spec_ranges_disjoint(out_ptr, len, frame, 136),
        spec_ranges_disjoint(frame, 136, in_ptr, len),
        spec_ranges_disjoint(frame, 136, rk_ptr, 176),
        rk.len() == 176 && nonce.len() == 12,
        spec_mem_bytes(after1.mem, rk_ptr, 176) == rk,
        spec_xmm(after1, 8u8) == spec_ctr_state_xmm(nonce, spec_u32_wrapping_add(start_ctr, (done / 16) as int)),
        spec_xmm(after1, 9u8) == spec_ctr_bswap_mask(),
        spec_xmm(after1, 11u8) == Seq::new(16, |i: int| rk[i]),
    ensures
        spec_exec_n_from(code, code_base, exts, idx_t, after1, 29 + 6 * rem) == Some(sc3),
        sc3.regs.len() == 128 && sc3.ymm.len() == 512,
        sc3.rip == code_base.wrapping_add(0x4c1u64),
        spec_perms_eq(after1, sc3),
        spec_reg64(sc3, REG_RSP) == frame,
        forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX ==> spec_reg64(sc3, r) == spec_reg64(after1, r),
        forall|r: u8| 13 <= r < 16u8 ==> spec_xmm(sc3, r) == spec_xmm(after1, r),
        spec_mem_eq_outside2(after1.mem, sc3.mem, (out_ptr as int + done as int) as u64, rem, (frame + 112) as u64, 16),
        forall|k: int| 0 <= k < rem as int ==>
            #[trigger] sc3.mem[(out_ptr as int + done as int + k) as u64]
                == (after1.mem[(in_ptr as int + done as int + k) as u64]
                    ^ spec_aes128_encrypt_block(rk, spec_aes128_ctr_block(nonce, spec_u32_wrapping_add(start_ctr, (done / 16) as int)))[k]),
{
    let ctr_t = spec_u32_wrapping_add(start_ctr, (done / 16) as int);
    let cb = spec_aes128_ctr_block(nonce, ctr_t);
    let init = Seq::new(16, |i: int| cb[i] ^ rk[i]);
    let ks = spec_aes128_encrypt_block(rk, cb);
    let scratch = (frame + 112) as u64;
    let t1 = lemma_decode_step_test_r64_self(code, code_base, 0x419int, exts[idx_t as int], after1, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, after1, t1, 0);
    lemma_u32_bytes_small(0x9fu32);
    lemma_sext_u32_small_eq(0x9fu32);
    assert(code_base.wrapping_add(0x41cu64).wrapping_add(6u64).wrapping_add(0x9fu64)
        == code_base.wrapping_add(0x4c1u64)) by (bit_vector);
    assert((0x80u8 | 4u8) == 0x84u8 && (4u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(spec_eval_cond(t1.flags, 4u8) == t1.flags.zf);
    let t2 = lemma_decode_step_jcc(code, code_base, 0x41cint, exts[(idx_t + 1) as int], t1, 4u8, true, 0x9fu32, 0x4c1int, false);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, t1, t2, 1);
    lemma_vex_common_bits(0u8);
    assert((0x81u8 | ((11u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xa1u8
        && (0x81u8 | ((0u8 ^ 0x0fu8) << 3u8) | 0u8) == 0xf9u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, 0x422int, t2.rip, 0xc2u8, 0x39u8, 0x00u8, SimdAluOp::Vpshufb, false, 0u8, 8u8, 9u8);
    let u1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx_t + 2) as int], t2, 5usize, SimdAluOp::Vpshufb, false, 0u8, 8u8, 9u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, t2, u1, 2);
    lemma_vpshufb_128_low(spec_ymm(t2, 8u8), spec_ymm(t2, 9u8));
    lemma_vpshufb_ctr_block(nonce, ctr_t);
    let tv1_raw = spec_eval_simd_bin(SimdAluOp::Vpshufb, spec_ymm(t2, 8u8), spec_ymm(t2, 9u8));
    let tv1_16 = Seq::new(16, |i: int| tv1_raw[i]);
    let tv1_z = spec_zero_upper_32(tv1_raw, false);
    assert(spec_ymm(t2, 8u8).subrange(0, 16) =~= spec_ctr_state_xmm(nonce, ctr_t));
    assert(spec_ymm(t2, 9u8).subrange(0, 16) =~= spec_ctr_bswap_mask());
    lemma_read_write_xmm_same_128(t2.ymm, 0u8, tv1_16);
    lemma_write_ymm_preserves_other_xmm(t2, u1, 0u8, tv1_z, 11u8);
    lemma_decode_vex2_bin_rr(code, 0x427int, u1.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 11u8, 0u8);
    let u2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx_t + 3) as int], u1, 4usize, SimdAluOp::Vpxor, false, 0u8, 11u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, u1, u2, 3);
    let tv2_raw = spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(u1, 11u8), spec_ymm(u1, 0u8));
    let tv2_16 = Seq::new(16, |i: int| tv2_raw[i]);
    let tv2_z = spec_zero_upper_32(tv2_raw, false);
    lemma_read_write_xmm_same_128(u1.ymm, 0u8, tv2_16);
    assert(spec_xmm(u2, 0u8) =~= init) by {
        assert forall|i: int| 0 <= i < 16 implies spec_xmm(u2, 0u8)[i] == init[i] by {
            assert(spec_ymm(u1, 11u8)[i] == spec_xmm(u1, 11u8)[i]);
            assert(spec_ymm(u1, 0u8)[i] == spec_xmm(u1, 0u8)[i]);
            lemma_vpxor_128_low(spec_ymm(u1, 11u8), spec_ymm(u1, 0u8), i);
            let a = rk[i];
            let b = cb[i];
            assert((a ^ b) == (b ^ a)) by (bit_vector);
        };
    };
    let u22 = lemma_aes_10_rounds_1lane(code, code_base, exts, idx_t + 4, u2, 0x42bint, rk_ptr, rk, init);
    lemma_exec_seq(code, code_base, exts, idx_t, after1, u2, u22, 4, 20);
    lemma_mem_range_writable_subrange(u22, frame, 136, scratch, 16);
    lemma_mem_range_no_sink_subrange(u22, frame, 136, scratch, 16);
    lemma_sext_u8_small_eq(0x70u8);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x498int, u22.rip, false, 0u8, 1u8, 0x70u32);
    let u23 = lemma_step_vmovdqu_store(code, code_base, exts[(idx_t + 24) as int], u22, 6usize, false, REG_RSP, 0x70i64, 0u8, scratch);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, u22, u23, 24);
    assert(spec_mem_bytes(u23.mem, scratch, 16) =~= ks);
    lemma_decode_xor_rr32(code, 0x49eint, u23.rip, REG_RAX, REG_RAX);
    let u24 = lemma_step_alu_reg_dst(code, code_base, exts[(idx_t + 25) as int], u23, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(u23.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, u23, u24, 25);
    lemma_read_write_reg64_w32_same(u23.regs, REG_RAX, 0u64);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX implies spec_reg64(u24, r) == spec_reg64(u23, r) by {
        lemma_read_write_reg64_diff(u23.regs, REG_RAX, r, Width::W32, true, 0u64);
    };
    let in_t = (in_ptr as int + done as int) as u64;
    let out_t = (out_ptr as int + done as int) as u64;
    lemma_mem_range_readable_subrange(u24, in_ptr, len, in_t, rem);
    lemma_mem_range_readable_subrange(u24, frame, 136, scratch, 16);
    lemma_mem_range_writable_subrange(u24, out_ptr, len, out_t, rem);
    let u_loop = lemma_aes_ctr_tail_byte_loop(code, code_base, exts, idx_t + 26, u24, in_t, out_t, scratch, rem, 0, ks);
    lemma_exec_seq(code, code_base, exts, idx_t, after1, u24, u_loop, 26, 6 * rem);
    let isc = idx_t + 26 + 6 * rem;
    lemma_decode_vex2_bin_rr(code, 0x4b5int, u_loop.rip, 0xefu8, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    let sc1 = lemma_step_simd_bin_rr(code, code_base, exts[isc as int], u_loop, 4usize, SimdAluOp::Vpxor, false, 0u8, 0u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, u_loop, sc1, 26 + 6 * rem);
    lemma_decode_vex2_vmovdqu_store_rsp(code, 0x4b9int, sc1.rip, false, 0u8, 1u8, 0x70u32);
    let sc2 = lemma_step_vmovdqu_store(code, code_base, exts[(isc + 1) as int], sc1, 6usize, false, REG_RSP, 0x70i64, 0u8, scratch);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, sc1, sc2, 27 + 6 * rem);
    lemma_decode_xor_rr32(code, 0x4bfint, sc2.rip, REG_RAX, REG_RAX);
    let sc3 = lemma_step_alu_reg_dst(code, code_base, exts[(isc + 2) as int], sc2, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(sc2.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx_t, after1, sc2, sc3, 28 + 6 * rem);
    assert forall|r: u8| 0 <= r < 16u8 && r != REG_RAX && r != REG_RDX implies spec_reg64(sc3, r) == spec_reg64(after1, r) by {
        lemma_read_write_reg64_diff(sc2.regs, REG_RAX, r, Width::W32, true, 0u64);
        assert(spec_reg64(sc2, r) == spec_reg64(u_loop, r));
        assert(spec_reg64(u_loop, r) == spec_reg64(u24, r));
        assert(spec_reg64(u24, r) == spec_reg64(after1, r));
    };
    assert forall|r: u8| 13 <= r < 16u8 implies spec_xmm(sc3, r) == spec_xmm(after1, r) by {
        lemma_write_ymm_preserves_other_xmm(t2, u1, 0u8, tv1_z, r);
        lemma_write_ymm_preserves_other_xmm(u1, u2, 0u8, tv2_z, r);
        let z_raw = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_ymm(u_loop, 0u8), spec_ymm(u_loop, 0u8)), false);
        lemma_write_ymm_preserves_other_xmm(u_loop, sc1, 0u8, z_raw, r);
    };
    assert(spec_mem_eq_outside2(after1.mem, sc3.mem, out_t, rem, scratch, 16)) by {
        assert forall|a: u64|
            !((out_t as int) <= (a as int) && (a as int) < (out_t as int) + (rem as int))
                && !((scratch as int) <= (a as int) && (a as int) < (scratch as int) + 16)
            implies sc3.mem[a] == after1.mem[a] by {
            assert(u23.mem[a] == after1.mem[a]);
            assert(u_loop.mem[a] == u24.mem[a]);
            assert(sc2.mem[a] == sc1.mem[a]);
        };
    };
    assert forall|k: int| 0 <= k < rem as int implies
        sc3.mem[(out_ptr as int + done as int + k) as u64]
            == (after1.mem[(in_ptr as int + done as int + k) as u64] ^ ks[k]) by {
        let oa = (out_t as int + k) as u64;
        let ia = (in_t as int + k) as u64;
        assert(sc3.mem[oa] == u_loop.mem[oa]);
        assert(u24.mem[ia] == after1.mem[ia]);
    };
    sc3
}

} // verus!
