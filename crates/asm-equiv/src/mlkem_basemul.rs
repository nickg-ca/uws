//! Verus machine-code functional-equivalence proof for `uws_mlkem_basemul_acc_avx2`
//! (`570` bytes, `123` instructions, 16-iteration loop).
//!
//! Directly executes `UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES` over `uws_x86_ct`'s concrete
//! `spec_decode_x86_64`, `eval_inst_ext_spec`, and `eval_simd_inst_spec` semantics.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::*;
use crate::exec_proof::spec_ranges_disjoint;
use crate::kernel_bytes::UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES;
use crate::simd_exec_hs::*;
use uws_tls::mlkem::field::{spec_add_q, spec_poly_add, spec_poly_canon};
use uws_tls::mlkem::ntt::{spec_bcm_c0, spec_bcm_c1, spec_gamma, spec_multiply_ntts};
use uws_x86_ct::isa::decoder::{spec_alu_op_from_code, spec_sext_u32_to_u64};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::*;

#[verifier::opaque]
spec fn spec_basemul_code() -> Seq<u8> {
    UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@
}

#[verifier::opaque]
spec fn spec_basemul_target(old_acc: Seq<u16>, f_poly: Seq<u16>, g_poly: Seq<u16>) -> Seq<u16> {
    spec_poly_add(old_acc, spec_multiply_ntts(f_poly, g_poly))
}

/// Exact 16-iteration loop body invariants at RIP `code_base + 0x00a0`.
spec fn spec_basemul_loop_inv(
    code_base: u64,
    s_entry: SpecConcreteState,
    s: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> bool {
    let target_poly = spec_basemul_target(old_acc, f_poly, g_poly);
    let rsp_save = spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64);
    iter <= 16
        && s.regs.len() == 128
        && s.ymm.len() == 512
        && s.rip == code_base.wrapping_add(0x00a0u64)
        && spec_perms_eq(s_entry, s)
        && spec_reg64(s, REG_RSP) == rsp_save
        && spec_reg64(s, REG_RCX) == acc_ptr
        && spec_reg64(s, REG_RDX) == f_ptr
        && spec_reg64(s, REG_R8) == g_ptr
        && spec_reg64(s, REG_R9) == gam_ptr
        && spec_reg64(s, REG_RSI) == (iter * 32) as u64
        && spec_reg64(s, REG_RBX) == spec_reg64(s_entry, REG_RBX)
        && spec_reg64(s, REG_RBP) == spec_reg64(s_entry, REG_RBP)
        && spec_reg64(s, REG_RDI) == spec_reg64(s_entry, REG_RDI)
        && spec_reg64(s, REG_R12) == spec_reg64(s_entry, REG_R12)
        && spec_reg64(s, REG_R13) == spec_reg64(s_entry, REG_R13)
        && spec_reg64(s, REG_R14) == spec_reg64(s_entry, REG_R14)
        && spec_reg64(s, REG_R15) == spec_reg64(s_entry, REG_R15)
        && spec_mlkem_const_ymms(s)
        // ymm11 = 0x0000_ffff (u32x8), ymm10 = 1353 (i16x16)
        && (forall|k: int| 0 <= k < 8 ==> #[trigger] spec_ymm_u32(spec_read_ymm_concrete(s.ymm, 11u8), k) == 0xffffu32)
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 10u8), k) == 1353i16)
        // Saved XMM6..XMM15 on stack intact
        && (forall|r: int, k: int|
            6 <= r < 16 && 0 <= k < 16
                ==> #[trigger] s.mem[((rsp_save as int) + (r - 6) * 16 + k) as u64] == s_entry.ymm[r * 32 + k])
        // Saved RSI at [rsp_save + 160] intact
        && spec_read_u64_mem(s.mem, (rsp_save + 160u64) as u64) == spec_reg64(s_entry, REG_RSI)
        // Memory outside stack save (168 B) and acc (512 B) unchanged
        && (forall|a: u64|
            !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 168)
                && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
                ==> #[trigger] s.mem[a] == s_entry.mem[a])
        // Processed acc coefficients [0 .. iter*16) equal target; remaining [iter*16 .. 256) equal old_acc
        && (forall|m: int|
            0 <= m < (iter * 16) as int ==> #[trigger] spec_mem_u16(s.mem, acc_ptr, m) == target_poly[m])
        && (forall|m: int|
            (iter * 16) as int <= m < 256 ==> #[trigger] spec_mem_u16(s.mem, acc_ptr, m) == old_acc[m])
}

/// Pure lane-level arithmetic for one even coefficient `c0` in `basemul_acc`.
#[verifier::spinoff_prover]
proof fn lemma_basemul_even_lane(a0: u16, a1: u16, b0: u16, b1: u16, g_r2: i16, gamma: int)
    requires
        a0 < 3329u16,
        a1 < 3329u16,
        b0 < 3329u16,
        b1 < 3329u16,
        -1664i16 <= g_r2 && g_r2 <= 1664i16,
        (g_r2 as int) % 3329 == (gamma * 1353) % 3329,
    ensures
        ({
            let t0 = spec_mont_i16(spec_mont_i16(a0 as i16, b0 as i16), 1353i16);
            let t1 = spec_mont_i16(spec_mont_i16(a1 as i16, b1 as i16), g_r2);
            spec_caddq_i16(spec_barrett_i16(t0.wrapping_add(t1))) as u16
                == spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma) as u16
        }),
{
    let t0 = spec_mont_i16(spec_mont_i16(a0 as i16, b0 as i16), 1353i16);
    let t1 = spec_mont_i16(spec_mont_i16(a1 as i16, b1 as i16), g_r2);
    lemma_mont_mul_r2_congr(a0 as i16, b0 as i16);
    lemma_mont_mul_gamma_r2_congr(a1 as i16, b1 as i16, g_r2, gamma);
    let sum = t0.wrapping_add(t1);
    assert(sum as int == (t0 as int) + (t1 as int));
    assert((sum as int) % 3329 == spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma)) by {
        vstd::arithmetic::div_mod::lemma_add_mod_noop(t0 as int, t1 as int, 3329);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            (a0 as int) * (b0 as int),
            (a1 as int) * (b1 as int) * gamma,
            3329,
        );
    };
    let target = spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma) as u16;
    assert(0 <= spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma) < 3329);
    lemma_caddq_barrett_canon(sum, target);
}

/// Pure lane-level arithmetic for one odd coefficient `c1` in `basemul_acc`.
#[verifier::spinoff_prover]
proof fn lemma_basemul_odd_lane(a0: u16, a1: u16, b0: u16, b1: u16)
    requires
        a0 < 3329u16,
        a1 < 3329u16,
        b0 < 3329u16,
        b1 < 3329u16,
    ensures
        ({
            let u0 = spec_mont_i16(a1 as i16, b0 as i16);
            let u1 = spec_mont_i16(a0 as i16, b1 as i16);
            let r = spec_mont_i16(u0.wrapping_add(u1), 1353i16);
            spec_caddq_i16(spec_barrett_i16(r)) as u16
                == spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int) as u16
        }),
{
    let u0 = spec_mont_i16(a1 as i16, b0 as i16);
    let u1 = spec_mont_i16(a0 as i16, b1 as i16);
    lemma_mont_i16_math(a1 as i16, b0 as i16);
    lemma_mont_i16_math(a0 as i16, b1 as i16);
    let s = u0.wrapping_add(u1);
    assert(s as int == (u0 as int) + (u1 as int));
    // Prove `mont(s, 1353) ≡ (a0*b1 + a1*b0) mod 3329` directly from `mulhw` + linear identities.
    let lo = s.wrapping_mul(1353i16);
    let hi = spec_mulhw_i16(s, 1353i16);
    let t = lo.wrapping_mul(-3327i16);
    let u = spec_mulhw_i16(t, 3329i16);
    lemma_mulhw_i16_eq_div(s, 1353i16);
    lemma_mulhw_i16_eq_div(t, 3329i16);
    assert((lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int)) by {
        let lo_u = lo as u16;
        let t_u = t as u16;
        lemma_i16_wrapping_mul_as_u16(lo, -3327i16);
        assert((-3327i16) as u16 == 62209u16) by (bit_vector);
        assert(t_u == lo_u.wrapping_mul(62209u16));
        let q1 = ((lo_u as int) * 62209) / 65536;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((lo_u as int) * 62209, 65536);
        assert((t_u as int) * 3329 - (lo_u as int) == (3160 * (lo_u as int) - q1 * 3329) * 65536)
            by (nonlinear_arith)
            requires
                t_u as int == (lo_u as int) * 62209 - q1 * 65536;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(3160 * (lo_u as int) - q1 * 3329, lo_u as int, 65536);
        lemma_i16_wrapping_mul_as_u16(t, 3329i16);
        assert((3329i16) as u16 == 3329u16) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_small_mod(lo_u as nat, 65536);
    };
    let r = spec_mont_i16(s, 1353i16);
    let diff = (hi as int) - (u as int);
    assert(diff * 65536 == (s as int) * 1353 - (t as int) * 3329) by (nonlinear_arith)
        requires
            (s as int) * 1353 == (hi as int) * 65536 + (lo as u16 as int),
            (t as int) * 3329 == (u as int) * 65536 + (t.wrapping_mul(3329i16) as u16 as int),
            (lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int),
            diff == (hi as int) - (u as int);
    assert(-3800 <= s as int && s as int <= 3800);
    assert(-3800 * 1353 <= (s as int) * 1353 && (s as int) * 1353 <= 3800 * 1353);
    assert(-1900 <= diff && diff <= 1900);
    assert(r as int == diff);
    assert((r as int) % 3329 == spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int)) by {
        let p = (a0 as int) * (b1 as int) + (a1 as int) * (b0 as int);
        let k0 = ((u0 as int) * 65536 - (a1 as int) * (b0 as int)) / 3329;
        let k1 = ((u1 as int) * 65536 - (a0 as int) * (b1 as int)) / 3329;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((u0 as int) * 65536 - (a1 as int) * (b0 as int), 3329);
        vstd::arithmetic::div_mod::lemma_sub_mod_noop((u0 as int) * 65536, (a1 as int) * (b0 as int), 3329);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((u1 as int) * 65536 - (a0 as int) * (b1 as int), 3329);
        vstd::arithmetic::div_mod::lemma_sub_mod_noop((u1 as int) * 65536, (a0 as int) * (b1 as int), 3329);
        let kr = ((r as int) * 65536 - (s as int) * 1353) / 3329;
        assert(((r as int) * 65536 - (s as int) * 1353) == (-(t as int)) * 3329) by (nonlinear_arith)
            requires
                (r as int) * 65536 == (s as int) * 1353 - (t as int) * 3329;
        let kk = (-(t as int)) + 65536 * (k0 + k1) - 1290167 * (s as int);
        let d = (r as int) - p;
        assert(d * 65536 == 3329 * kk) by (nonlinear_arith)
            requires
                (s as int) == (u0 as int) + (u1 as int),
                (u0 as int) * 65536 - (a1 as int) * (b0 as int) == 3329 * k0,
                (u1 as int) * 65536 - (a0 as int) * (b1 as int) == 3329 * k1,
                (r as int) * 65536 - (s as int) * 1353 == (-(t as int)) * 3329,
                d == (r as int) - p,
                p == (a0 as int) * (b1 as int) + (a1 as int) * (b0 as int),
                kk == (-(t as int)) + 65536 * (k0 + k1) - 1290167 * (s as int);
        assert(d == (169 * kk - 3327 * d) * 3329) by (nonlinear_arith)
            requires
                d * 65536 == 3329 * kk;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(169 * kk - 3327 * d, p, 3329);
    };
    let target = spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int) as u16;
    assert(0 <= spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int) < 3329);
    lemma_caddq_barrett_canon(r, target);
}

/// Helper: exact 4-byte `u32` lane unpack/pack for `vpand ymm11`, `vpsrld 16`, `vpslld 16`, `vpor`.
proof fn lemma_u32_extract_even_i16(x: Seq<u8>, m: Seq<u8>, lane: int)
    requires
        x.len() == 32,
        m.len() == 32,
        0 <= lane < 8,
        spec_ymm_u32(m, lane) == 0xffffu32,
    ensures
        spec_ymm_i16(spec_eval_simd_bin(SimdAluOp::Vpand, m, x), 2 * lane)
            == spec_ymm_i16(x, 2 * lane),
        spec_ymm_i16(spec_eval_simd_bin(SimdAluOp::Vpand, m, x), 2 * lane + 1) == 0i16,
{
    let out = spec_eval_simd_bin(SimdAluOp::Vpand, m, x);
    let o = lane * 4;
    assert(spec_ymm_u32(m, lane) == 0xffffu32);
    let m0 = m[o]; let m1 = m[o + 1]; let m2 = m[o + 2]; let m3 = m[o + 3];
    assert(m0 == 0xffu8 && m1 == 0xffu8 && m2 == 0u8 && m3 == 0u8) by (bit_vector)
        requires
            ((m0 as u32) | ((m1 as u32) << 8u32) | ((m2 as u32) << 16u32) | ((m3 as u32) << 24u32)) == 0xffffu32;
    let x0 = x[o]; let x1 = x[o + 1]; let x2 = x[o + 2]; let x3 = x[o + 3];
    assert((0xffu8 & x0) == x0 && (0xffu8 & x1) == x1 && (0u8 & x2) == 0u8 && (0u8 & x3) == 0u8) by (bit_vector);
    assert(out[o] == x0 && out[o + 1] == x1 && out[o + 2] == 0u8 && out[o + 3] == 0u8);
    assert(((0u8 as u16) | ((0u8 as u16) << 8u16)) as i16 == 0i16) by (bit_vector);
}

proof fn lemma_u32_extract_odd_i16(x: Seq<u8>, lane: int)
    requires
        x.len() == 32,
        0 <= lane < 8,
    ensures
        spec_ymm_i16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, x, 16u8), 2 * lane)
            == spec_ymm_i16(x, 2 * lane + 1),
        spec_ymm_i16(spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, x, 16u8), 2 * lane + 1) == 0i16,
{
    let out = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, x, 16u8);
    let o = lane * 4;
    let x0 = x[o]; let x1 = x[o + 1]; let x2 = x[o + 2]; let x3 = x[o + 3];
    let w = (x0 as u32) | ((x1 as u32) << 8u32) | ((x2 as u32) << 16u32) | ((x3 as u32) << 24u32);
    let r = w >> 16u32;
    assert((r & 0xffu32) as u8 == x2 && ((r >> 8u32) & 0xffu32) as u8 == x3
        && ((r >> 16u32) & 0xffu32) as u8 == 0u8 && ((r >> 24u32) & 0xffu32) as u8 == 0u8) by (bit_vector)
        requires
            w == ((x0 as u32) | ((x1 as u32) << 8u32) | ((x2 as u32) << 16u32) | ((x3 as u32) << 24u32)),
            r == (w >> 16u32);
    assert(((r >> 0u32) & 0xffu32) == (r & 0xffu32)) by (bit_vector);
    assert((o + 0) / 4 * 4 == o && (o + 1) / 4 * 4 == o && (o + 2) / 4 * 4 == o && (o + 3) / 4 * 4 == o);
    assert(spec_get_u32_le(x, o) == w);
    assert(out[o] == x2 && out[o + 1] == x3 && out[o + 2] == 0u8 && out[o + 3] == 0u8);
    assert(((0u8 as u16) | ((0u8 as u16) << 8u16)) as i16 == 0i16) by (bit_vector);
}

proof fn lemma_u32_pack_even_odd_i16(ev: Seq<u8>, od: Seq<u8>, lane: int)
    requires
        ev.len() == 32,
        od.len() == 32,
        0 <= lane < 8,
        spec_ymm_i16(ev, 2 * lane + 1) == 0i16,
    ensures
        ({
            let od_sh = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, od, 16u8);
            let p = spec_eval_simd_bin(SimdAluOp::Vpor, ev, od_sh);
            spec_ymm_i16(p, 2 * lane) == spec_ymm_i16(ev, 2 * lane)
                && spec_ymm_i16(p, 2 * lane + 1) == spec_ymm_i16(od, 2 * lane)
        }),
{
    let od_sh = spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, od, 16u8);
    let p = spec_eval_simd_bin(SimdAluOp::Vpor, ev, od_sh);
    let o = lane * 4;
    let d0 = od[o]; let d1 = od[o + 1]; let d2 = od[o + 2]; let d3 = od[o + 3];
    let w = (d0 as u32) | ((d1 as u32) << 8u32) | ((d2 as u32) << 16u32) | ((d3 as u32) << 24u32);
    let r = (w << 16u32) as u32;
    assert((r & 0xffu32) as u8 == 0u8 && ((r >> 8u32) & 0xffu32) as u8 == 0u8
        && ((r >> 16u32) & 0xffu32) as u8 == d0 && ((r >> 24u32) & 0xffu32) as u8 == d1) by (bit_vector)
        requires
            w == ((d0 as u32) | ((d1 as u32) << 8u32) | ((d2 as u32) << 16u32) | ((d3 as u32) << 24u32)),
            r == ((w << 16u32) as u32);
    assert(((r >> 0u32) & 0xffu32) == (r & 0xffu32)) by (bit_vector);
    assert((o + 0) / 4 * 4 == o && (o + 1) / 4 * 4 == o && (o + 2) / 4 * 4 == o && (o + 3) / 4 * 4 == o);
    assert(spec_get_u32_le(od, o) == w);
    assert(od_sh[o] == 0u8 && od_sh[o + 1] == 0u8 && od_sh[o + 2] == d0 && od_sh[o + 3] == d1);
    let e2 = ev[o + 2]; let e3 = ev[o + 3];
    assert(e2 == 0u8 && e3 == 0u8) by (bit_vector)
        requires
            (((e2 as u16) | ((e3 as u16) << 8u16)) as i16) == 0i16;
    let e0 = ev[o]; let e1 = ev[o + 1];
    assert((e0 | 0u8) == e0 && (e1 | 0u8) == e1 && (0u8 | d0) == d0 && (0u8 | d1) == d1) by (bit_vector);
    assert(p[o] == e0 && p[o + 1] == e1 && p[o + 2] == d0 && p[o + 3] == d1);
}

proof fn lemma_eval_addr_sib1(s: SpecConcreteState, base: u8, index: u8, ft: u64)
    requires
        s.regs.len() == 128,
        base < 16u8,
        index < 16u8,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 1u8)), disp: 0i64, rip_rel: false }, ft)
            == Some(spec_reg64(s, base).wrapping_add(spec_reg64(s, index))),
{
    let bv = spec_reg64(s, base);
    let iv = spec_reg64(s, index);
    assert(spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 1u8)), disp: 0i64, rip_rel: false }, ft)
        == Some(bv.wrapping_add(iv.wrapping_mul(1u64)).wrapping_add(0u64)));
    assert(iv.wrapping_mul(1u64) == iv);
    assert(bv.wrapping_add(iv).wrapping_add(0u64) == bv.wrapping_add(iv));
}

/// First micro-stage (`7` steps, `0x00a0..0x00c3`): load `f`, `g`, `gammas`, unpack `ymm6..ymm9`.
#[verifier::spinoff_prover]
proof fn lemma_basemul_iter_load_unpack(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s7: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        idx + 7 <= exts.len(),
        iter < 16,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_mem_range_readable(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, g_ptr, 512),
        spec_mem_range_readable(s_entry, gam_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, f_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, g_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, gam_ptr, 512),
        spec_ranges_disjoint(f_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(g_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(gam_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        f_poly == spec_read_poly_u16(s_entry.mem, f_ptr),
        g_poly == spec_read_poly_u16(s_entry.mem, g_ptr),
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        forall|j: int| 0 <= j < 256 ==> #[trigger] spec_mem_i16(s_entry.mem, gam_ptr, j) == GAMMAS_R2_EVEN_HS@[j],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s7),
        s7.regs == s0.regs,
        s7.mem == s0.mem,
        s7.flags == s0.flags,
        spec_perms_eq(s0, s7),
        s7.ymm.len() == 512,
        s7.rip == code_base.wrapping_add(0x00c3u64),
        spec_mlkem_const_ymms(s7),
        spec_read_ymm_concrete(s7.ymm, 10u8) == spec_read_ymm_concrete(s0.ymm, 10u8),
        spec_read_ymm_concrete(s7.ymm, 11u8) == spec_read_ymm_concrete(s0.ymm, 11u8),
        forall|j: int| 0 <= j < 8 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 6u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 7u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j + 1] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 7u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 8u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 8u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 9u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j + 1] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 9u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), 2 * j) == GAMMAS_R2_EVEN_HS@[(iter * 16) as int + 2 * j]
        ),
{
    let rsi = (iter * 32) as u64;
    let ea_f = (f_ptr + rsi) as u64;
    let ea_g = (g_ptr + rsi) as u64;
    let ea_gam = (gam_ptr + rsi) as u64;

    assert(code.len() == 570);
    assert(code[0x00a0] == 0xc5u8 && code[0x00a1] == 0xfeu8 && code[0x00a2] == 0x6fu8 && code[0x00a3] == 0x04u8 && code[0x00a4] == 0x32u8);
    assert(code[0x00a5] == 0xc4u8 && code[0x00a6] == 0xc1u8 && code[0x00a7] == 0x7eu8 && code[0x00a8] == 0x6fu8 && code[0x00a9] == 0x0cu8 && code[0x00aa] == 0x30u8);
    assert(code[0x00ab] == 0xc5u8 && code[0x00ac] == 0xa5u8 && code[0x00ad] == 0xdbu8 && code[0x00ae] == 0xf0u8);
    assert(code[0x00af] == 0xc5u8 && code[0x00b0] == 0xc5u8 && code[0x00b1] == 0x72u8 && code[0x00b2] == 0xd0u8 && code[0x00b3] == 0x10u8);
    assert(code[0x00b4] == 0xc5u8 && code[0x00b5] == 0x25u8 && code[0x00b6] == 0xdbu8 && code[0x00b7] == 0xc1u8);
    assert(code[0x00b8] == 0xc5u8 && code[0x00b9] == 0xb5u8 && code[0x00ba] == 0x72u8 && code[0x00bb] == 0xd1u8 && code[0x00bc] == 0x10u8);
    assert(code[0x00bd] == 0xc4u8 && code[0x00be] == 0xc1u8 && code[0x00bf] == 0x7eu8 && code[0x00c0] == 0x6fu8 && code[0x00c1] == 0x14u8 && code[0x00c2] == 0x31u8);

    lemma_mem_range_readable_subrange(s0, f_ptr, 512, ea_f, 32);
    lemma_mem_range_readable_subrange(s0, g_ptr, 512, ea_g, 32);
    lemma_mem_range_readable_subrange(s0, gam_ptr, 512, ea_gam, 32);
    assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_f as int) + k) as u64] by {
        assert(((ea_f as nat) + (k as nat)) as u64 == ((ea_f as int) + k) as u64);
    }
    assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_g as int) + k) as u64] by {
        assert(((ea_g as nat) + (k as nat)) as u64 == ((ea_g as int) + k) as u64);
    }
    assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_gam as int) + k) as u64] by {
        assert(((ea_gam as nat) + (k as nat)) as u64 == ((ea_gam as int) + k) as u64);
    }

    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x7eu8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x00a0, s0.rip, false, 0u8, REG_RDX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1(s0, REG_RDX, REG_RSI, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea_f);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    assert(0xc1u8 == (((if 1u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 8u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_sib(code, 0x00a5, s1.rip, false, 1u8, REG_R8, REG_RSI);
    lemma_eval_addr_sib1(s1, REG_R8, REG_RSI, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 1u8, MemAddr { base: Some(REG_R8), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea_g);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    assert(0xa5u8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x00ab, s2.rip, true, 0xdbu8, SimdAluOp::Vpand, 6u8, 11u8, 0u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpand, true, 6u8, 11u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    assert(0xc5u8 == (0x80u8 | ((7u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x00af, s3.rip, 0x72u8, 2u8, SimdShiftImmOp::Vpsrld, 7u8, 0u8, 16u8);
    let s4 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 3) as int], s3, 5usize, SimdShiftImmOp::Vpsrld, 7u8, 0u8, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    assert(0x25u8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x00b4, s4.rip, true, 0xdbu8, SimdAluOp::Vpand, 8u8, 11u8, 1u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpand, true, 8u8, 11u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert(0xb5u8 == (0x80u8 | ((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x00b8, s5.rip, 0x72u8, 2u8, SimdShiftImmOp::Vpsrld, 9u8, 1u8, 16u8);
    let s6 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 5) as int], s5, 5usize, SimdShiftImmOp::Vpsrld, 9u8, 1u8, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);

    assert(0xc1u8 == (((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_sib(code, 0x00bd, s6.rip, false, 2u8, REG_R9, REG_RSI);
    lemma_eval_addr_sib1(s6, REG_R9, REG_RSI, s6.rip.wrapping_add(6u64));
    let s7 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 6) as int], s6, 6usize, true, 2u8, MemAddr { base: Some(REG_R9), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea_gam);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    let y_f = spec_read_ymm_concrete(s1.ymm, 0u8);
    let y_g = spec_read_ymm_concrete(s2.ymm, 1u8);
    let y_gam = spec_read_ymm_concrete(s7.ymm, 2u8);
    let y11 = spec_read_ymm_concrete(s0.ymm, 11u8);
    assert(y_f.len() == 32 && y_g.len() == 32 && y_gam.len() == 32 && y11.len() == 32);
    assert(spec_read_ymm_concrete(s2.ymm, 0u8) == y_f);
    assert(spec_read_ymm_concrete(s2.ymm, 11u8) == y11);
    assert(spec_read_ymm_concrete(s3.ymm, 0u8) == y_f);
    assert(spec_read_ymm_concrete(s4.ymm, 1u8) == y_g);
    assert(spec_read_ymm_concrete(s4.ymm, 11u8) == y11);
    assert(spec_read_ymm_concrete(s5.ymm, 1u8) == y_g);
    assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_eval_simd_bin(SimdAluOp::Vpand, y11, y_f));
    assert(spec_read_ymm_concrete(s4.ymm, 7u8) == spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, y_f, 16u8));
    assert(spec_read_ymm_concrete(s5.ymm, 8u8) == spec_eval_simd_bin(SimdAluOp::Vpand, y11, y_g));
    assert(spec_read_ymm_concrete(s6.ymm, 9u8) == spec_eval_simd_shift_imm(SimdShiftImmOp::Vpsrld, y_g, 16u8));
    assert forall|j: int| 0 <= j < 8 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 6u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 7u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j + 1] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 7u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 8u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 8u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 9u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j + 1] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 9u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), 2 * j) == GAMMAS_R2_EVEN_HS@[(iter * 16) as int + 2 * j]
    ) by {
        let fi0 = (iter * 16) as int + 2 * j;
        let fi1 = fi0 + 1;
        assert(spec_ymm_u16(y_f, 2 * j) == f_poly[fi0]) by {
            let a = ((ea_f as int) + 4 * j) as u64;
            assert(y_f[4 * j] == s0.mem[a] && y_f[4 * j + 1] == s0.mem[(a + 1u64) as u64]);
            assert(s0.mem[a] == s_entry.mem[a] && s0.mem[(a + 1u64) as u64] == s_entry.mem[(a + 1u64) as u64]);
            assert(a == ((f_ptr as int) + fi0 * 2) as u64);
        };
        assert(spec_ymm_u16(y_f, 2 * j + 1) == f_poly[fi1]) by {
            let a = ((ea_f as int) + 4 * j + 2) as u64;
            assert(y_f[4 * j + 2] == s0.mem[a] && y_f[4 * j + 3] == s0.mem[(a + 1u64) as u64]);
            assert(s0.mem[a] == s_entry.mem[a] && s0.mem[(a + 1u64) as u64] == s_entry.mem[(a + 1u64) as u64]);
            assert(a == ((f_ptr as int) + fi1 * 2) as u64);
        };
        assert(spec_ymm_u16(y_g, 2 * j) == g_poly[fi0]) by {
            let a = ((ea_g as int) + 4 * j) as u64;
            assert(y_g[4 * j] == s0.mem[a] && y_g[4 * j + 1] == s0.mem[(a + 1u64) as u64]);
            assert(s0.mem[a] == s_entry.mem[a] && s0.mem[(a + 1u64) as u64] == s_entry.mem[(a + 1u64) as u64]);
            assert(a == ((g_ptr as int) + fi0 * 2) as u64);
        };
        assert(spec_ymm_u16(y_g, 2 * j + 1) == g_poly[fi1]) by {
            let a = ((ea_g as int) + 4 * j + 2) as u64;
            assert(y_g[4 * j + 2] == s0.mem[a] && y_g[4 * j + 3] == s0.mem[(a + 1u64) as u64]);
            assert(s0.mem[a] == s_entry.mem[a] && s0.mem[(a + 1u64) as u64] == s_entry.mem[(a + 1u64) as u64]);
            assert(a == ((g_ptr as int) + fi1 * 2) as u64);
        };
        assert(spec_ymm_i16(y_gam, 2 * j) == GAMMAS_R2_EVEN_HS@[fi0]) by {
            let a = ((ea_gam as int) + 4 * j) as u64;
            assert(y_gam[4 * j] == s0.mem[a] && y_gam[4 * j + 1] == s0.mem[(a + 1u64) as u64]);
            assert(s0.mem[a] == s_entry.mem[a] && s0.mem[(a + 1u64) as u64] == s_entry.mem[(a + 1u64) as u64]);
            assert(a == ((gam_ptr as int) + fi0 * 2) as u64);
            assert(spec_ymm_u16(y_gam, 2 * j) == spec_mem_u16(s_entry.mem, gam_ptr, fi0));
            assert(spec_mem_i16(s_entry.mem, gam_ptr, fi0) == GAMMAS_R2_EVEN_HS@[fi0]);
        };
        assert(spec_read_ymm_concrete(s7.ymm, 6u8) == spec_read_ymm_concrete(s3.ymm, 6u8));
        assert(spec_read_ymm_concrete(s7.ymm, 7u8) == spec_read_ymm_concrete(s4.ymm, 7u8));
        assert(spec_read_ymm_concrete(s7.ymm, 8u8) == spec_read_ymm_concrete(s5.ymm, 8u8));
        assert(spec_read_ymm_concrete(s7.ymm, 9u8) == spec_read_ymm_concrete(s6.ymm, 9u8));
        lemma_u32_extract_even_i16(y_f, y11, j);
        lemma_u32_extract_odd_i16(y_f, j);
        lemma_u32_extract_even_i16(y_g, y11, j);
        lemma_u32_extract_odd_i16(y_g, j);
        assert(spec_ymm_i16(y_f, 2 * j) == f_poly[fi0] as i16);
        assert(spec_ymm_i16(y_f, 2 * j + 1) == f_poly[fi1] as i16);
        assert(spec_ymm_i16(y_g, 2 * j) == g_poly[fi0] as i16);
        assert(spec_ymm_i16(y_g, 2 * j + 1) == g_poly[fi1] as i16);
    }
    s7
}

/// First half (`36` steps, `0x00a0..0x0139`) of one `basemul_acc` iteration:
/// loads `f`, `g`, `gammas`, unpacks even/odd lanes into `ymm6..ymm9`, computes `c0` into `ymm0`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_basemul_iter_p1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s36: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        idx + 36 <= exts.len(),
        iter < 16,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_mem_range_readable(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, g_ptr, 512),
        spec_mem_range_readable(s_entry, gam_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, f_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, g_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, gam_ptr, 512),
        spec_ranges_disjoint(f_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(g_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(gam_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        f_poly == spec_read_poly_u16(s_entry.mem, f_ptr),
        g_poly == spec_read_poly_u16(s_entry.mem, g_ptr),
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        forall|j: int| 0 <= j < 256 ==> #[trigger] spec_mem_i16(s_entry.mem, gam_ptr, j) == GAMMAS_R2_EVEN_HS@[j],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 36) == Some(s36),
        s36.regs == s0.regs,
        s36.mem == s0.mem,
        s36.flags == s0.flags,
        spec_perms_eq(s0, s36),
        s36.ymm.len() == 512,
        s36.rip == code_base.wrapping_add(0x0139u64),
        spec_mlkem_const_ymms(s36),
        spec_read_ymm_concrete(s36.ymm, 10u8) == spec_read_ymm_concrete(s0.ymm, 10u8),
        spec_read_ymm_concrete(s36.ymm, 11u8) == spec_read_ymm_concrete(s0.ymm, 11u8),
        forall|j: int| 0 <= j < 8 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 7u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j + 1] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 7u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 8u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 8u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 9u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j + 1] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 9u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j)
                == spec_bcm_c0(
                    f_poly[(iter * 16) as int + 2 * j] as int,
                    f_poly[(iter * 16) as int + 2 * j + 1] as int,
                    g_poly[(iter * 16) as int + 2 * j] as int,
                    g_poly[(iter * 16) as int + 2 * j + 1] as int,
                    spec_gamma(((iter * 16) as int + 2 * j) / 2),
                ) as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j + 1) == 0i16
        ),
{
    let s7 = lemma_basemul_iter_load_unpack(code, code_base, exts, idx, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter);

    assert(code.subrange(0x00cb, 0x00d3) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x00df, 0x00e7) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x00f3, 0x00fb) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x0107, 0x010f) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x011b, 0x0128) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(code.subrange(0x0131, 0x0135) =~= seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8]);

    assert(0xbdu8 == (0x80u8 | ((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s12 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 7, s7, 0x00c3, 0u8, 8u8, 6u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s12, 7, 5);

    assert(0xadu8 == (0x80u8 | ((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s17 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 12, s12, 0x00d7, 0u8, 10u8, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s17, 12, 5);

    assert(0xb5u8 == (0x80u8 | ((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s22 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 17, s17, 0x00eb, 1u8, 9u8, 7u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s17, s22, 17, 5);

    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s27 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 22, s22, 0x00ff, 1u8, 1u8, 2u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s22, s27, 22, 5);

    assert(0xfdu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x0113, s27.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 0u8, 0u8, 1u8);
    let s28 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 27) as int], s27, 4usize, SimdAluOp::Vpaddw, true, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s27, s28, 27);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s28.ymm, 0u8), k)
        == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s27.ymm, 1u8), k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s17.ymm, 0u8), spec_read_ymm_concrete(s27.ymm, 1u8), k);
    };

    let s33 = lemma_step_barrett_ymm(code, code_base, exts, idx + 28, s28, 0x0117, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s28, s33, 28, 5);

    let s36 = lemma_step_caddq_ymm(code, code_base, exts, idx + 33, s33, 0x012c, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s33, s36, 33, 3);

    assert(spec_read_ymm_concrete(s36.ymm, 6u8) == spec_read_ymm_concrete(s7.ymm, 6u8));
    assert(spec_read_ymm_concrete(s36.ymm, 7u8) == spec_read_ymm_concrete(s7.ymm, 7u8));
    assert(spec_read_ymm_concrete(s36.ymm, 8u8) == spec_read_ymm_concrete(s7.ymm, 8u8));
    assert(spec_read_ymm_concrete(s36.ymm, 9u8) == spec_read_ymm_concrete(s7.ymm, 9u8));
    assert forall|j: int| 0 <= j < 8 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 7u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j + 1] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 7u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 8u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 8u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 9u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j + 1] as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 9u8), 2 * j + 1) == 0i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j)
            == spec_bcm_c0(
                f_poly[(iter * 16) as int + 2 * j] as int,
                f_poly[(iter * 16) as int + 2 * j + 1] as int,
                g_poly[(iter * 16) as int + 2 * j] as int,
                g_poly[(iter * 16) as int + 2 * j + 1] as int,
                spec_gamma(((iter * 16) as int + 2 * j) / 2),
            ) as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j + 1) == 0i16
    ) by {
        let m0 = (iter * 16) as int + 2 * j;
        let a0 = f_poly[m0]; let a1 = f_poly[m0 + 1];
        let b0 = g_poly[m0]; let b1 = g_poly[m0 + 1];
        let g_r2 = GAMMAS_R2_EVEN_HS@[m0];
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 6u8), 2 * j);
        lemma_gammas_r2_even_prop(m0 / 2);
        lemma_basemul_p1_lane_math(a0, a1, b0, b1, g_r2, spec_gamma(m0 / 2));
        lemma_mont_barrett_caddq_zero(0i16);
        lemma_mont_barrett_caddq_zero(1353i16);
        lemma_mont_barrett_caddq_zero(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), 2 * j + 1));
    };
    s36
}

#[verifier::spinoff_prover]
proof fn lemma_mont_barrett_caddq_zero(x: i16)
    ensures
        spec_mont_i16(0i16, x) == 0i16,
        spec_mont_i16(x, 0i16) == 0i16,
        spec_barrett_i16(0i16) == 0i16,
        spec_caddq_i16(0i16) == 0i16,
{
    assert(0i16.wrapping_mul(x) == 0i16 && x.wrapping_mul(0i16) == 0i16) by (nonlinear_arith);
    assert((0i32 * (x as i32)) == 0i32 && ((x as i32) * 0i32) == 0i32) by (nonlinear_arith);
    assert((((0i32 >> 16i32) & 0xffffi32) as u16 as i16) == 0i16) by (bit_vector);
    assert(spec_mulhw_i16(0i16, x) == 0i16 && spec_mulhw_i16(x, 0i16) == 0i16);
    assert(0i16.wrapping_mul(-3327i16) == 0i16 && spec_mulhw_i16(0i16, 3329i16) == 0i16) by (bit_vector);
    assert(spec_barrett_i16(0i16) == 0i16 && spec_caddq_i16(0i16) == 0i16) by (bit_vector);
}

/// Helper: computes `c1` into `ymm1` (`24` steps, `0x0139..0x019b`).
#[verifier::spinoff_prover]
proof fn lemma_basemul_iter_odd(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s36: SpecConcreteState,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s60: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        idx + 24 <= exts.len(),
        iter < 16,
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        s36.regs.len() == 128 && s36.ymm.len() == 512,
        s36.rip == code_base.wrapping_add(0x0139u64),
        spec_mlkem_const_ymms(s36),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 10u8), k) == 1353i16,
        forall|j: int| 0 <= j < 8 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 7u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j + 1] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 8u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j] as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 9u8), 2 * j) == g_poly[(iter * 16) as int + 2 * j + 1] as i16
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s36, 24) == Some(s60),
        s60.regs == s36.regs,
        s60.mem == s36.mem,
        s60.flags == s36.flags,
        spec_perms_eq(s36, s60),
        s60.ymm.len() == 512,
        s60.rip == code_base.wrapping_add(0x019bu64),
        spec_mlkem_const_ymms(s60),
        spec_read_ymm_concrete(s60.ymm, 0u8) == spec_read_ymm_concrete(s36.ymm, 0u8),
        spec_read_ymm_concrete(s60.ymm, 10u8) == spec_read_ymm_concrete(s36.ymm, 10u8),
        spec_read_ymm_concrete(s60.ymm, 11u8) == spec_read_ymm_concrete(s36.ymm, 11u8),
        forall|j: int| 0 <= j < 8 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s60.ymm, 1u8), 2 * j)
            == spec_bcm_c1(
                f_poly[(iter * 16) as int + 2 * j] as int,
                f_poly[(iter * 16) as int + 2 * j + 1] as int,
                g_poly[(iter * 16) as int + 2 * j] as int,
                g_poly[(iter * 16) as int + 2 * j + 1] as int,
            ) as i16,
{
    assert(code.subrange(0x0141, 0x0149) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x0155, 0x015d) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x016d, 0x0175) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x017d, 0x018a) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(code.subrange(0x0193, 0x0197) =~= seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8]);

    assert(0xb5u8 == (0x80u8 | ((9u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xbdu8 == (0x80u8 | ((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xadu8 == (0x80u8 | ((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    let s41 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 0, s36, 0x0139, 1u8, 9u8, 6u8);
    lemma_exec_seq(code, code_base, exts, idx, s36, s36, s41, 0, 5);
    let s46 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 5, s41, 0x014d, 2u8, 8u8, 7u8);
    lemma_exec_seq(code, code_base, exts, idx, s36, s41, s46, 5, 5);
    lemma_decode_vex2_bin_rr(code, 0x0161, s46.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 1u8, 1u8, 2u8);
    let s47 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10) as int], s46, 4usize, SimdAluOp::Vpaddw, true, 1u8, 1u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s36, s46, s47, 10);
    let s52 = lemma_step_mont_mul_ymm(code, code_base, exts, idx + 11, s47, 0x0165, 1u8, 10u8, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s36, s47, s52, 11, 5);
    let s57 = lemma_step_barrett_ymm(code, code_base, exts, idx + 16, s52, 0x0179, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s36, s52, s57, 16, 5);
    let s60 = lemma_step_caddq_ymm(code, code_base, exts, idx + 21, s57, 0x018e, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s36, s57, s60, 21, 3);

    assert forall|j: int| 0 <= j < 8 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s60.ymm, 1u8), 2 * j)
        == spec_bcm_c1(
            f_poly[(iter * 16) as int + 2 * j] as int,
            f_poly[(iter * 16) as int + 2 * j + 1] as int,
            g_poly[(iter * 16) as int + 2 * j] as int,
            g_poly[(iter * 16) as int + 2 * j + 1] as int,
        ) as i16 by {
        let m0 = (iter * 16) as int + 2 * j;
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s41.ymm, 1u8), spec_read_ymm_concrete(s46.ymm, 2u8), 2 * j);
        lemma_basemul_odd_lane_math(f_poly[m0], f_poly[m0 + 1], g_poly[m0], g_poly[m0 + 1]);
        assert(spec_ymm_i16(spec_read_ymm_concrete(s60.ymm, 1u8), 2 * j)
            == spec_bcm_c1(f_poly[m0] as int, f_poly[m0 + 1] as int, g_poly[m0] as int, g_poly[m0 + 1] as int) as i16);
    }
    s60
}

#[verifier::spinoff_prover]
proof fn lemma_basemul_p1_lane_math(a0: u16, a1: u16, b0: u16, b1: u16, g_r2: i16, gamma: int)
    requires
        a0 < 3329u16 && a1 < 3329u16 && b0 < 3329u16 && b1 < 3329u16,
        -1664i16 <= g_r2 && g_r2 <= 1664i16,
        (g_r2 as int) % 3329 == (gamma * 1353) % 3329,
    ensures
        spec_caddq_i16(spec_barrett_i16(
            spec_mont_i16(1353i16, spec_mont_i16(b0 as i16, a0 as i16))
                .wrapping_add(spec_mont_i16(spec_mont_i16(b1 as i16, a1 as i16), g_r2))))
            == spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma) as i16,
{
    let m0_ab = spec_mont_i16(a0 as i16, b0 as i16);
    let m1_ab = spec_mont_i16(a1 as i16, b1 as i16);
    assert(spec_mont_i16(b0 as i16, a0 as i16) == m0_ab) by { lemma_mont_i16_comm(b0 as i16, a0 as i16); };
    assert(spec_mont_i16(b1 as i16, a1 as i16) == m1_ab) by { lemma_mont_i16_comm(b1 as i16, a1 as i16); };
    assert(spec_mont_i16(1353i16, m0_ab) == spec_mont_i16(m0_ab, 1353i16)) by { lemma_mont_i16_comm(1353i16, m0_ab); };
    let res = spec_caddq_i16(spec_barrett_i16(
        spec_mont_i16(m0_ab, 1353i16).wrapping_add(spec_mont_i16(m1_ab, g_r2))));
    let target = spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gamma) as u16;
    lemma_basemul_even_lane(a0, a1, b0, b1, g_r2, gamma);
    assert(res as u16 == target);
    assert(res == target as i16) by (bit_vector)
        requires (res as u16) == target;
}

#[verifier::spinoff_prover]
proof fn lemma_basemul_odd_lane_math(a0: u16, a1: u16, b0: u16, b1: u16)
    requires
        a0 < 3329u16 && a1 < 3329u16 && b0 < 3329u16 && b1 < 3329u16,
    ensures
        spec_caddq_i16(spec_barrett_i16(spec_mont_i16(1353i16,
            spec_mont_i16(b1 as i16, a0 as i16).wrapping_add(spec_mont_i16(b0 as i16, a1 as i16)))))
            == spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int) as i16,
{
    let u0 = spec_mont_i16(a1 as i16, b0 as i16);
    let u1 = spec_mont_i16(a0 as i16, b1 as i16);
    assert(spec_mont_i16(b1 as i16, a0 as i16) == u1) by { lemma_mont_i16_comm(b1 as i16, a0 as i16); };
    assert(spec_mont_i16(b0 as i16, a1 as i16) == u0) by { lemma_mont_i16_comm(b0 as i16, a1 as i16); };
    assert(u1.wrapping_add(u0) == u0.wrapping_add(u1));
    assert(spec_mont_i16(1353i16, u0.wrapping_add(u1)) == spec_mont_i16(u0.wrapping_add(u1), 1353i16)) by {
        lemma_mont_i16_comm(1353i16, u0.wrapping_add(u1));
    };
    let res = spec_caddq_i16(spec_barrett_i16(spec_mont_i16(u0.wrapping_add(u1), 1353i16)));
    let target = spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int) as u16;
    lemma_basemul_odd_lane(a0, a1, b0, b1);
    assert(res as u16 == target);
    assert(res == target as i16) by (bit_vector)
        requires (res as u16) == target;
}

/// Tail (`12` steps, `0x019b..0x01d5`) of one `basemul_acc` iteration:
/// packs `(c0, c1)`, accumulates into `acc`, reduces mod `q`, advances counter, branches.
#[verifier::spinoff_prover]
proof fn lemma_basemul_iter_pack_store(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    s36: SpecConcreteState,
    s60: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s72: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        idx + 12 <= exts.len(),
        iter < 16,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        old_acc == spec_read_poly_u16(s_entry.mem, acc_ptr),
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        spec_poly_canon(old_acc),
        s36.ymm.len() == 512,
        s60.regs == s0.regs,
        s60.mem == s0.mem,
        s60.flags == s0.flags,
        spec_perms_eq(s0, s60),
        s60.ymm.len() == 512,
        s60.rip == code_base.wrapping_add(0x019bu64),
        spec_mlkem_const_ymms(s60),
        spec_read_ymm_concrete(s60.ymm, 10u8) == spec_read_ymm_concrete(s0.ymm, 10u8),
        spec_read_ymm_concrete(s60.ymm, 11u8) == spec_read_ymm_concrete(s0.ymm, 11u8),
        spec_read_ymm_concrete(s60.ymm, 0u8) == spec_read_ymm_concrete(s36.ymm, 0u8),
        forall|j: int| 0 <= j < 8 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j)
                == spec_bcm_c0(
                    f_poly[(iter * 16) as int + 2 * j] as int,
                    f_poly[(iter * 16) as int + 2 * j + 1] as int,
                    g_poly[(iter * 16) as int + 2 * j] as int,
                    g_poly[(iter * 16) as int + 2 * j + 1] as int,
                    spec_gamma(((iter * 16) as int + 2 * j) / 2),
                ) as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s60.ymm, 1u8), 2 * j)
                == spec_bcm_c1(
                    f_poly[(iter * 16) as int + 2 * j] as int,
                    f_poly[(iter * 16) as int + 2 * j + 1] as int,
                    g_poly[(iter * 16) as int + 2 * j] as int,
                    g_poly[(iter * 16) as int + 2 * j + 1] as int,
                ) as i16
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s60, 12) == Some(s72),
        iter < 15 ==> spec_basemul_loop_inv(code_base, s_entry, s72, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter + 1),
        iter == 15 ==> (
            s72.rip == code_base.wrapping_add(0x01d5u64)
            && s72.regs.len() == 128
            && s72.ymm.len() == 512
            && spec_perms_eq(s_entry, s72)
            && spec_reg64(s72, REG_RSP) == spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64)
            && spec_reg64(s72, REG_RBX) == spec_reg64(s_entry, REG_RBX)
            && spec_reg64(s72, REG_RBP) == spec_reg64(s_entry, REG_RBP)
            && spec_reg64(s72, REG_RDI) == spec_reg64(s_entry, REG_RDI)
            && spec_reg64(s72, REG_R12) == spec_reg64(s_entry, REG_R12)
            && spec_reg64(s72, REG_R13) == spec_reg64(s_entry, REG_R13)
            && spec_reg64(s72, REG_R14) == spec_reg64(s_entry, REG_R14)
            && spec_reg64(s72, REG_R15) == spec_reg64(s_entry, REG_R15)
            && (forall|r: int, k: int|
                6 <= r < 16 && 0 <= k < 16
                    ==> #[trigger] s72.mem[((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as int) + (r - 6) * 16 + k) as u64]
                        == s_entry.ymm[r * 32 + k])
            && spec_read_u64_mem(s72.mem, (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) + 160u64) as u64)
                == spec_reg64(s_entry, REG_RSI)
            && (forall|a: u64|
                !((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) <= (a as nat)
                    && (a as nat) < (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) + 168)
                && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
                    ==> #[trigger] s72.mem[a] == s_entry.mem[a])
            && (forall|m: int|
                0 <= m < 256 ==> #[trigger] spec_mem_u16(s72.mem, acc_ptr, m)
                    == spec_basemul_target(old_acc, f_poly, g_poly)[m])
        ),
{
    let rsi = (iter * 32) as u64;
    let ea_acc = (acc_ptr + rsi) as u64;
    assert(code.len() == 570);
    assert(code.subrange(0x01b7, 0x01bb) =~= seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8]);
    assert(code.subrange(0x019b, 0x01d5) =~= seq![
        0xc5u8, 0xf5u8, 0x72u8, 0xf1u8, 0x10u8,
        0xc5u8, 0xfdu8, 0xebu8, 0xc1u8,
        0xc5u8, 0xfeu8, 0x6fu8, 0x0cu8, 0x31u8,
        0xc5u8, 0xfdu8, 0xfdu8, 0xc1u8,
        0xc4u8, 0xc1u8, 0x7du8, 0xf9u8, 0xc4u8,
        0xc5u8, 0xe5u8, 0x71u8, 0xe0u8, 0x0fu8,
        0xc5u8, 0x9du8, 0xdbu8, 0xdbu8,
        0xc5u8, 0xfdu8, 0xfdu8, 0xc3u8,
        0xc5u8, 0xfeu8, 0x7fu8, 0x04u8, 0x31u8,
        0x48u8, 0x83u8, 0xc6u8, 0x20u8,
        0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8,
        0x0fu8, 0x82u8, 0xcbu8, 0xfeu8, 0xffu8, 0xffu8,
    ]);
    lemma_mem_range_rws_subrange(s60, acc_ptr, 512, ea_acc, 32);
    assert forall|k: int| 0 <= k < 32 implies #[trigger] s60.mem_readable[((ea_acc as int) + k) as u64] by {
        assert(((ea_acc as nat) + (k as nat)) as u64 == ((ea_acc as int) + k) as u64);
    }
    assert forall|k: int| 0 <= k < 32 implies #[trigger] s60.mem_writable[((ea_acc as int) + k) as u64] by {
        assert(((ea_acc as nat) + (k as nat)) as u64 == ((ea_acc as int) + k) as u64);
    }
    assert forall|k: int| 0 <= k < 32 implies !(#[trigger] s60.mem_sink[((ea_acc as int) + k) as u64]) by {
        assert(((ea_acc as nat) + (k as nat)) as u64 == ((ea_acc as int) + k) as u64);
    }

    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);

    lemma_decode_vex2_shift_imm(code, 0x019b, s60.rip, 0x72u8, 6u8, SimdShiftImmOp::Vpslld, 1u8, 1u8, 16u8);
    let s61 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 0) as int], s60, 5usize, SimdShiftImmOp::Vpslld, 1u8, 1u8, 16u8);
    lemma_exec_one(code, code_base, exts, idx, s60, s61);

    lemma_decode_vex2_bin_rr(code, 0x01a0, s61.rip, true, 0xebu8, SimdAluOp::Vpor, 0u8, 0u8, 1u8);
    let s62 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s61, 4usize, SimdAluOp::Vpor, true, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s61, s62, 1);

    lemma_decode_vex2_vmovdqu_sib(code, 0x01a4, s62.rip, false, 1u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1(s62, REG_RCX, REG_RSI, s62.rip.wrapping_add(5u64));
    let s63 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 2) as int], s62, 5usize, true, 1u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea_acc);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s62, s63, 2);

    lemma_decode_vex2_bin_rr(code, 0x01a9, s63.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 0u8, 0u8, 1u8);
    let s64 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s63, 4usize, SimdAluOp::Vpaddw, true, 0u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s63, s64, 3);

    assert(0xc1u8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 12u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x7du8 == (((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, 0x01ad, s64.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 0u8, 0u8, 12u8);
    let s65 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s64, 5usize, SimdAluOp::Vpsubw, true, 0u8, 0u8, 12u8);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s64, s65, 4);

    let s68 = lemma_step_caddq_ymm(code, code_base, exts, idx + 5, s65, 0x01b2, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s60, s65, s68, 5, 3);

    lemma_decode_vex2_vmovdqu_sib(code, 0x01bf, s68.rip, true, 0u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1(s68, REG_RCX, REG_RSI, s68.rip.wrapping_add(5u64));
    let s69 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 8) as int], s68, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 0u8, ea_acc);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s68, s69, 8);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x01c4, s69.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s70 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 9) as int], s69, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    lemma_add64_math_any(rsi, 0x20u64, s69.flags.cf, s69.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s60, s69, s70, 9);
    assert(spec_reg64(s70, REG_RSI) == ((iter + 1) * 32) as u64);

    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_alu_op_from_code(7u8) == AluOp::Cmp);
    lemma_decode_alu_r64_imm32(code, 0x01c8, s70.rip, REG_RSI, 7u8, 0x0200u32);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    let s71 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 10) as int], s70, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s71.flags.cf == (spec_reg64(s70, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let a = spec_reg64(s70, REG_RSI);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s60, s70, s71, 10);
    assert(s71.flags.cf == (iter < 15));

    assert(0xcbu8 == (0xffff_fecbu32 & 0xffu32) as u8 && 0xfeu8 == ((0xffff_fecbu32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_fecbu32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_fecbu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x01d1, 0xffff_fecbu32);
    lemma_decode_jb_rel32(code, 0x01cf, s71.rip, 0xffff_fecbu32);
    assert(spec_sext_u32_to_u64(0xffff_fecbu32) == 0xffff_ffff_ffff_fecbu64) by (bit_vector);
    assert(s71.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_fecbu64) == code_base.wrapping_add(0x00a0u64));
    let s72 = lemma_step_jb(code, code_base, exts[(idx + 11) as int], s71, 6usize, code_base.wrapping_add(0x00a0u64));
    lemma_exec_snoc(code, code_base, exts, idx, s60, s71, s72, 11);

    let y_ev = spec_read_ymm_concrete(s36.ymm, 0u8);
    let y_od = spec_read_ymm_concrete(s60.ymm, 1u8);
    let y61_1 = spec_read_ymm_concrete(s61.ymm, 1u8);
    let y62 = spec_read_ymm_concrete(s62.ymm, 0u8);
    let y63 = spec_read_ymm_concrete(s63.ymm, 1u8);
    let y64 = spec_read_ymm_concrete(s64.ymm, 0u8);
    let y68 = spec_read_ymm_concrete(s68.ymm, 0u8);
    let y12 = spec_read_ymm_concrete(s60.ymm, 12u8);
    assert(spec_read_ymm_concrete(s61.ymm, 0u8) == y_ev);
    assert(y61_1 == spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, y_od, 16u8));
    assert(y62 == spec_eval_simd_bin(SimdAluOp::Vpor, y_ev, y61_1));
    assert(spec_read_ymm_concrete(s63.ymm, 0u8) == y62);
    assert(y64 == spec_eval_simd_bin(SimdAluOp::Vpaddw, y62, y63));
    assert(spec_read_ymm_concrete(s64.ymm, 12u8) == y12);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(y68, k) == spec_caddq_i16(spec_ymm_i16(y64, k).wrapping_sub(3329i16)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, y64, y12, k);
    }
    assert(s72.mem == s69.mem && s72.regs == s70.regs && s69.regs == s0.regs && s62.mem == s0.mem);
    assert(spec_mem_eq_outside(s0.mem, s72.mem, ea_acc, 32));
    assert(spec_mlkem_const_ymms(s72));
    assert(spec_read_ymm_concrete(s72.ymm, 10u8) == spec_read_ymm_concrete(s0.ymm, 10u8));
    assert(spec_read_ymm_concrete(s72.ymm, 11u8) == spec_read_ymm_concrete(s0.ymm, 11u8));
    assert forall|r: u8| r < 16u8 && r != REG_RSI implies spec_reg64(s72, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s72, r) == spec_reg64(s70, r));
        assert(spec_reg64(s70, r) == spec_reg64(s69, r));
    }
    lemma_basemul_pack_store_post(
        code_base, s_entry, s0, s36, s60, s72,
        y_ev, y_od, y62, y63, y64, y68, y12,
        acc_ptr, f_ptr, g_ptr, gam_ptr, ea_acc, old_acc, f_poly, g_poly, iter,
    );
    s72
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_basemul_pack_store_post(
    code_base: u64,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    s36: SpecConcreteState,
    s60: SpecConcreteState,
    s72: SpecConcreteState,
    y_ev: Seq<u8>, y_od: Seq<u8>, y62: Seq<u8>, y63: Seq<u8>, y64: Seq<u8>, y68: Seq<u8>, y12: Seq<u8>,
    acc_ptr: u64, f_ptr: u64, g_ptr: u64, gam_ptr: u64, ea_acc: u64,
    old_acc: Seq<u16>, f_poly: Seq<u16>, g_poly: Seq<u16>, iter: nat,
)
    requires
        iter < 16,
        ea_acc == (acc_ptr + (iter * 32) as u64) as u64,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        old_acc == spec_read_poly_u16(s_entry.mem, acc_ptr),
        spec_poly_canon(f_poly), spec_poly_canon(g_poly), spec_poly_canon(old_acc),
        s36.ymm.len() == 512 && s60.ymm.len() == 512 && s72.regs.len() == 128 && s72.ymm.len() == 512,
        spec_perms_eq(s0, s72),
        spec_mlkem_const_ymms(s72),
        spec_read_ymm_concrete(s72.ymm, 10u8) == spec_read_ymm_concrete(s0.ymm, 10u8),
        spec_read_ymm_concrete(s72.ymm, 11u8) == spec_read_ymm_concrete(s0.ymm, 11u8),
        spec_reg64(s72, REG_RSI) == ((iter + 1) * 32) as u64,
        forall|r: u8| r < 16u8 && r != REG_RSI ==> spec_reg64(s72, r) == spec_reg64(s0, r),
        s72.rip == (if iter < 15 { code_base.wrapping_add(0x00a0u64) } else { code_base.wrapping_add(0x01d5u64) }),
        spec_mem_eq_outside(s0.mem, s72.mem, ea_acc, 32),
        y_ev == spec_read_ymm_concrete(s36.ymm, 0u8),
        y_od == spec_read_ymm_concrete(s60.ymm, 1u8),
        y62 == spec_eval_simd_bin(SimdAluOp::Vpor, y_ev, spec_eval_simd_shift_imm(SimdShiftImmOp::Vpslld, y_od, 16u8)),
        y64 == spec_eval_simd_bin(SimdAluOp::Vpaddw, y62, y63),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(y68, k) == spec_caddq_i16(spec_ymm_i16(y64, k).wrapping_sub(3329i16)),
        y62.len() == 32 && y63.len() == 32 && y64.len() == 32 && y12.len() == 32 && y68.len() == 32,
        forall|i: int| 0 <= i < 32 ==> #[trigger] y63[i] == s0.mem[((ea_acc as int) + i) as u64],
        forall|i: int| 0 <= i < 32 ==> #[trigger] s72.mem[((ea_acc as int) + i) as u64] == y68[i],
        forall|j: int| 0 <= j < 8 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j)
                == spec_bcm_c0(f_poly[(iter * 16) as int + 2 * j] as int, f_poly[(iter * 16) as int + 2 * j + 1] as int,
                    g_poly[(iter * 16) as int + 2 * j] as int, g_poly[(iter * 16) as int + 2 * j + 1] as int,
                    spec_gamma(((iter * 16) as int + 2 * j) / 2)) as i16
            && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j + 1) == 0i16
            && spec_ymm_i16(spec_read_ymm_concrete(s60.ymm, 1u8), 2 * j)
                == spec_bcm_c1(f_poly[(iter * 16) as int + 2 * j] as int, f_poly[(iter * 16) as int + 2 * j + 1] as int,
                    g_poly[(iter * 16) as int + 2 * j] as int, g_poly[(iter * 16) as int + 2 * j + 1] as int) as i16
        ),
    ensures
        iter < 15 ==> spec_basemul_loop_inv(code_base, s_entry, s72, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter + 1),
        iter == 15 ==> (
            s72.rip == code_base.wrapping_add(0x01d5u64)
            && s72.regs.len() == 128 && s72.ymm.len() == 512 && spec_perms_eq(s_entry, s72)
            && spec_reg64(s72, REG_RSP) == spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64)
            && spec_reg64(s72, REG_RBX) == spec_reg64(s_entry, REG_RBX)
            && spec_reg64(s72, REG_RBP) == spec_reg64(s_entry, REG_RBP)
            && spec_reg64(s72, REG_RDI) == spec_reg64(s_entry, REG_RDI)
            && spec_reg64(s72, REG_R12) == spec_reg64(s_entry, REG_R12)
            && spec_reg64(s72, REG_R13) == spec_reg64(s_entry, REG_R13)
            && spec_reg64(s72, REG_R14) == spec_reg64(s_entry, REG_R14)
            && spec_reg64(s72, REG_R15) == spec_reg64(s_entry, REG_R15)
            && (forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16
                ==> #[trigger] s72.mem[((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as int) + (r - 6) * 16 + k) as u64]
                    == s_entry.ymm[r * 32 + k])
            && spec_read_u64_mem(s72.mem, (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) + 160u64) as u64)
                == spec_reg64(s_entry, REG_RSI)
            && (forall|a: u64|
                !((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) <= (a as nat)
                    && (a as nat) < (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) + 168)
                && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
                    ==> #[trigger] s72.mem[a] == s_entry.mem[a])
            && (forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s72.mem, acc_ptr, m)
                == spec_basemul_target(old_acc, f_poly, g_poly)[m])
        ),
{
    let target_poly = spec_basemul_target(old_acc, f_poly, g_poly);
    let rsp_save = spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64);
    assert forall|j: int| 0 <= j < 8 implies (
        #[trigger] spec_mem_u16(s72.mem, acc_ptr, (iter * 16) as int + 2 * j) == target_poly[(iter * 16) as int + 2 * j]
        && spec_mem_u16(s72.mem, acc_ptr, (iter * 16) as int + 2 * j + 1) == target_poly[(iter * 16) as int + 2 * j + 1]
    ) by {
        let m0 = (iter * 16) as int + 2 * j;
        let a = ((ea_acc as int) + 4 * j) as u64;
        let c0 = spec_bcm_c0(f_poly[m0] as int, f_poly[m0 + 1] as int, g_poly[m0] as int, g_poly[m0 + 1] as int, spec_gamma(m0 / 2)) as u16;
        let c1 = spec_bcm_c1(f_poly[m0] as int, f_poly[m0 + 1] as int, g_poly[m0] as int, g_poly[m0 + 1] as int) as u16;
        assert(spec_ymm_i16(y62, 2 * j) == spec_ymm_i16(y_ev, 2 * j)
            && spec_ymm_i16(y62, 2 * j + 1) == spec_ymm_i16(y_od, 2 * j)) by {
            assert(y_ev == spec_read_ymm_concrete(s36.ymm, 0u8));
            assert(spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j) == c0 as i16);
            assert(spec_ymm_i16(y_ev, 2 * j + 1) == 0i16);
            lemma_u32_pack_even_odd_i16(y_ev, y_od, j);
        };
        assert(spec_ymm_u16(y63, 2 * j) == old_acc[m0] && spec_ymm_u16(y63, 2 * j + 1) == old_acc[m0 + 1]) by {
            assert(y63[4 * j] == s0.mem[a] && y63[4 * j + 1] == s0.mem[(a + 1u64) as u64]);
            assert(y63[4 * j + 2] == s0.mem[(a + 2u64) as u64] && y63[4 * j + 3] == s0.mem[(a + 3u64) as u64]);
            assert(a == ((acc_ptr as int) + m0 * 2) as u64);
            assert((a + 2u64) as u64 == ((acc_ptr as int) + (m0 + 1) * 2) as u64);
            assert(spec_mem_u16(s0.mem, acc_ptr, m0) == old_acc[m0]);
            assert(spec_mem_u16(s0.mem, acc_ptr, m0 + 1) == old_acc[m0 + 1]);
        };
        assert(spec_ymm_i16(y64, 2 * j) == (c0 as i16).wrapping_add(old_acc[m0] as i16)) by {
            lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, y62, y63, 2 * j);
        };
        assert(spec_ymm_i16(y64, 2 * j + 1) == (c1 as i16).wrapping_add(old_acc[m0 + 1] as i16)) by {
            lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, y62, y63, 2 * j + 1);
        };
        assert(spec_ymm_i16(y68, 2 * j) == spec_caddq_i16(spec_ymm_i16(y64, 2 * j).wrapping_sub(3329i16)));
        assert(spec_ymm_i16(y68, 2 * j + 1) == spec_caddq_i16(spec_ymm_i16(y64, 2 * j + 1).wrapping_sub(3329i16)));
        assert(0 <= spec_bcm_c0(f_poly[m0] as int, f_poly[m0 + 1] as int, g_poly[m0] as int, g_poly[m0 + 1] as int, spec_gamma(m0 / 2)) < 3329);
        assert(0 <= spec_bcm_c1(f_poly[m0] as int, f_poly[m0 + 1] as int, g_poly[m0] as int, g_poly[m0 + 1] as int) < 3329);
        lemma_caddq_add_canon(c0, old_acc[m0]);
        lemma_caddq_add_canon(c1, old_acc[m0 + 1]);
        assert(spec_ymm_u16(y68, 2 * j) == (spec_ymm_i16(y68, 2 * j) as u16)) by {
            let u = spec_ymm_u16(y68, 2 * j);
            assert(((u as i16) as u16) == u) by (bit_vector);
        };
        assert(spec_ymm_u16(y68, 2 * j + 1) == (spec_ymm_i16(y68, 2 * j + 1) as u16)) by {
            let u = spec_ymm_u16(y68, 2 * j + 1);
            assert(((u as i16) as u16) == u) by (bit_vector);
        };
        assert(spec_add_q(old_acc[m0] as int, c0 as int) == ((c0 as int + old_acc[m0] as int) % 3329));
        assert(spec_add_q(old_acc[m0 + 1] as int, c1 as int) == ((c1 as int + old_acc[m0 + 1] as int) % 3329));
        assert(target_poly[m0] == spec_add_q(old_acc[m0] as int, c0 as int) as u16) by { reveal(spec_basemul_target); };
        assert(target_poly[m0 + 1] == spec_add_q(old_acc[m0 + 1] as int, c1 as int) as u16) by { reveal(spec_basemul_target); };
        assert(spec_mem_u16(s72.mem, acc_ptr, m0) == spec_ymm_u16(y68, 2 * j)) by {
            assert(s72.mem[a] == y68[4 * j] && s72.mem[(a + 1u64) as u64] == y68[4 * j + 1]);
        };
        assert(spec_mem_u16(s72.mem, acc_ptr, m0 + 1) == spec_ymm_u16(y68, 2 * j + 1)) by {
            let a2 = ((ea_acc as int) + 4 * j + 2) as u64;
            assert(s72.mem[a2] == y68[4 * j + 2] && s72.mem[(a2 + 1u64) as u64] == y68[4 * j + 3]);
        };
        assert(spec_mem_u16(s72.mem, acc_ptr, m0) == target_poly[m0]);
        assert(spec_mem_u16(s72.mem, acc_ptr, m0 + 1) == target_poly[m0 + 1]);
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] spec_ymm_u32(spec_read_ymm_concrete(s72.ymm, 11u8), k) == 0xffffu32 by {};
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s72.ymm, 10u8), k) == 1353i16 by {};
    assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16
        implies #[trigger] s72.mem[((rsp_save as int) + (r - 6) * 16 + k) as u64] == s_entry.ymm[r * 32 + k] by {
        let a = ((rsp_save as int) + (r - 6) * 16 + k) as u64;
        assert((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 168);
        assert(!((ea_acc as nat) <= (a as nat) && (a as nat) < (ea_acc as nat) + 32));
        assert(s72.mem[a] == s0.mem[a]);
    }
    assert(spec_read_u64_mem(s72.mem, (rsp_save + 160u64) as u64) == spec_reg64(s_entry, REG_RSI)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s72.mem[((rsp_save + 160u64) as int + k) as u64]
            == s0.mem[((rsp_save + 160u64) as int + k) as u64] by {
            let a = ((rsp_save + 160u64) as int + k) as u64;
            assert((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 168);
            assert(!((ea_acc as nat) <= (a as nat) && (a as nat) < (ea_acc as nat) + 32));
        };
    };
    assert forall|a: u64|
        !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 168)
            && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
            implies #[trigger] s72.mem[a] == s_entry.mem[a] by {
        assert(!((ea_acc as nat) <= (a as nat) && (a as nat) < (ea_acc as nat) + 32));
    };
    assert forall|m: int| 0 <= m < ((iter + 1) * 16) as int
        implies #[trigger] spec_mem_u16(s72.mem, acc_ptr, m) == target_poly[m] by {
        if m < (iter * 16) as int {
            let a = ((acc_ptr as int) + m * 2) as u64;
            let a1 = (a + 1u64) as u64;
            assert(!((ea_acc as nat) <= (a as nat) && (a as nat) < (ea_acc as nat) + 32));
            assert(!((ea_acc as nat) <= (a1 as nat) && (a1 as nat) < (ea_acc as nat) + 32));
            assert(s72.mem[a] == s0.mem[a] && s72.mem[a1] == s0.mem[a1]);
            assert(spec_mem_u16(s0.mem, acc_ptr, m) == target_poly[m]);
        } else {
            let j = (m - (iter * 16) as int) / 2;
            assert(m == (iter * 16) as int + 2 * j || m == (iter * 16) as int + 2 * j + 1);
            assert(0 <= j < 8);
            assert(spec_mem_u16(s72.mem, acc_ptr, (iter * 16) as int + 2 * j) == target_poly[(iter * 16) as int + 2 * j]);
            assert(spec_mem_u16(s72.mem, acc_ptr, (iter * 16) as int + 2 * j + 1) == target_poly[(iter * 16) as int + 2 * j + 1]);
        }
    }
    assert forall|m: int| ((iter + 1) * 16) as int <= m < 256
        implies #[trigger] spec_mem_u16(s72.mem, acc_ptr, m) == old_acc[m] by {
        let a = ((acc_ptr as int) + m * 2) as u64;
        let a1 = (a + 1u64) as u64;
        assert(!((ea_acc as nat) <= (a as nat) && (a as nat) < (ea_acc as nat) + 32));
        assert(!((ea_acc as nat) <= (a1 as nat) && (a1 as nat) < (ea_acc as nat) + 32));
        assert(s72.mem[a] == s0.mem[a] && s72.mem[a1] == s0.mem[a1]);
        assert(spec_mem_u16(s0.mem, acc_ptr, m) == old_acc[m]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_mont_i16_comm(a: i16, b: i16)
    ensures
        spec_mont_i16(a, b) == spec_mont_i16(b, a),
{
    lemma_i16_wrapping_mul_comm(a, b);
    lemma_mulhw_i16_comm(a, b);
}

/// One full iteration (`72` instructions, bytes `0x00a0..0x01d5`) of `uws_mlkem_basemul_acc_avx2`.
#[verifier::spinoff_prover]
proof fn lemma_basemul_iter(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        idx + 72 <= exts.len(),
        iter < 16,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_mem_range_readable(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, g_ptr, 512),
        spec_mem_range_readable(s_entry, gam_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(acc_ptr, 512, f_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, g_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, gam_ptr, 512),
        spec_ranges_disjoint(f_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(g_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(gam_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        f_poly == spec_read_poly_u16(s_entry.mem, f_ptr),
        g_poly == spec_read_poly_u16(s_entry.mem, g_ptr),
        old_acc == spec_read_poly_u16(s_entry.mem, acc_ptr),
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        spec_poly_canon(old_acc),
        forall|j: int| 0 <= j < 256 ==> #[trigger] spec_mem_i16(s_entry.mem, gam_ptr, j) == GAMMAS_R2_EVEN_HS@[j],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 72) == Some(s_out),
        iter < 15 ==> spec_basemul_loop_inv(code_base, s_entry, s_out, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter + 1),
        iter == 15 ==> (
            s_out.rip == code_base.wrapping_add(0x01d5u64)
            && s_out.regs.len() == 128
            && s_out.ymm.len() == 512
            && spec_perms_eq(s_entry, s_out)
            && spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64)
            && spec_reg64(s_out, REG_RBX) == spec_reg64(s_entry, REG_RBX)
            && spec_reg64(s_out, REG_RBP) == spec_reg64(s_entry, REG_RBP)
            && spec_reg64(s_out, REG_RDI) == spec_reg64(s_entry, REG_RDI)
            && spec_reg64(s_out, REG_R12) == spec_reg64(s_entry, REG_R12)
            && spec_reg64(s_out, REG_R13) == spec_reg64(s_entry, REG_R13)
            && spec_reg64(s_out, REG_R14) == spec_reg64(s_entry, REG_R14)
            && spec_reg64(s_out, REG_R15) == spec_reg64(s_entry, REG_R15)
            && (forall|r: int, k: int|
                6 <= r < 16 && 0 <= k < 16
                    ==> #[trigger] s_out.mem[((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as int) + (r - 6) * 16 + k) as u64]
                        == s_entry.ymm[r * 32 + k])
            && spec_read_u64_mem(s_out.mem, (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) + 160u64) as u64)
                == spec_reg64(s_entry, REG_RSI)
            && (forall|a: u64|
                !((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) <= (a as nat)
                    && (a as nat) < (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) + 168)
                && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
                    ==> #[trigger] s_out.mem[a] == s_entry.mem[a])
            && (forall|m: int|
                0 <= m < 256 ==> #[trigger] spec_mem_u16(s_out.mem, acc_ptr, m)
                    == spec_basemul_target(old_acc, f_poly, g_poly)[m])
        ),
{
    let s36 = lemma_basemul_iter_p1(code, code_base, exts, idx, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter);
    let s60 = lemma_basemul_iter_odd(code, code_base, exts, idx + 36, s36, f_poly, g_poly, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s36, s60, 36, 24);
    assert(spec_read_ymm_concrete(s60.ymm, 0u8) == spec_read_ymm_concrete(s36.ymm, 0u8));
    assert forall|j: int| 0 <= j < 8 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j)
            == spec_bcm_c0(
                f_poly[(iter * 16) as int + 2 * j] as int,
                f_poly[(iter * 16) as int + 2 * j + 1] as int,
                g_poly[(iter * 16) as int + 2 * j] as int,
                g_poly[(iter * 16) as int + 2 * j + 1] as int,
                spec_gamma(((iter * 16) as int + 2 * j) / 2),
            ) as i16
        && spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 0u8), 2 * j + 1) == 0i16
    ) by {
        assert(spec_ymm_i16(spec_read_ymm_concrete(s36.ymm, 6u8), 2 * j) == f_poly[(iter * 16) as int + 2 * j] as i16);
    }
    let s72 = lemma_basemul_iter_pack_store(code, code_base, exts, idx + 60, s_entry, s0, s36, s60, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s60, s72, 60, 12);
    s72
}

/// Induction over the remaining `16 - iter` iterations of the `basemul_acc` loop.
proof fn lemma_basemul_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    acc_ptr: u64,
    f_ptr: u64,
    g_ptr: u64,
    gam_ptr: u64,
    old_acc: Seq<u16>,
    f_poly: Seq<u16>,
    g_poly: Seq<u16>,
    iter: nat,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        iter < 16,
        spec_reg64(s_entry, REG_RSP) >= 168u64,
        idx + (16 - iter) * 72 <= exts.len(),
        spec_basemul_loop_inv(code_base, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter),
        spec_mem_range_rws(s_entry, acc_ptr, 512),
        spec_mem_range_readable(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, g_ptr, 512),
        spec_mem_range_readable(s_entry, gam_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(acc_ptr, 512, f_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, g_ptr, 512),
        spec_ranges_disjoint(acc_ptr, 512, gam_ptr, 512),
        spec_ranges_disjoint(f_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(g_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        spec_ranges_disjoint(gam_ptr, 512, spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64), 168),
        f_poly == spec_read_poly_u16(s_entry.mem, f_ptr),
        g_poly == spec_read_poly_u16(s_entry.mem, g_ptr),
        old_acc == spec_read_poly_u16(s_entry.mem, acc_ptr),
        spec_poly_canon(f_poly),
        spec_poly_canon(g_poly),
        spec_poly_canon(old_acc),
        forall|j: int| 0 <= j < 256 ==> #[trigger] spec_mem_i16(s_entry.mem, gam_ptr, j) == GAMMAS_R2_EVEN_HS@[j],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((16 - iter) * 72) as nat) == Some(s_end),
        s_end.rip == code_base.wrapping_add(0x01d5u64),
        s_end.regs.len() == 128,
        s_end.ymm.len() == 512,
        spec_perms_eq(s_entry, s_end),
        spec_reg64(s_end, REG_RSP) == spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64),
        spec_reg64(s_end, REG_RBX) == spec_reg64(s_entry, REG_RBX),
        spec_reg64(s_end, REG_RBP) == spec_reg64(s_entry, REG_RBP),
        spec_reg64(s_end, REG_RDI) == spec_reg64(s_entry, REG_RDI),
        spec_reg64(s_end, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s_end, REG_R13) == spec_reg64(s_entry, REG_R13),
        spec_reg64(s_end, REG_R14) == spec_reg64(s_entry, REG_R14),
        spec_reg64(s_end, REG_R15) == spec_reg64(s_entry, REG_R15),
        forall|r: int, k: int|
            6 <= r < 16 && 0 <= k < 16
                ==> #[trigger] s_end.mem[((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as int) + (r - 6) * 16 + k) as u64]
                    == s_entry.ymm[r * 32 + k],
        spec_read_u64_mem(s_end.mem, (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) + 160u64) as u64)
            == spec_reg64(s_entry, REG_RSI),
        forall|a: u64|
            !((spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s_entry, REG_RSP).wrapping_sub(168u64) as nat) + 168)
            && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
                ==> #[trigger] s_end.mem[a] == s_entry.mem[a],
        forall|m: int|
            0 <= m < 256 ==> #[trigger] spec_mem_u16(s_end.mem, acc_ptr, m)
                == spec_basemul_target(old_acc, f_poly, g_poly)[m],
    decreases 16 - iter,
{
    let s1 = lemma_basemul_iter(code, code_base, exts, idx, s_entry, s0, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter);
    if iter == 15 {
        s1
    } else {
        let s_end = lemma_basemul_loop(code, code_base, exts, idx + 72, s_entry, s1, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s1, s_end, 72, ((15 - iter) * 72) as nat);
        s_end
    }
}

/// Top-level functional equivalence theorem for `uws_mlkem_basemul_acc_avx2`:
/// executes the exact linked 570-byte machine code (`1203` steps) over `uws-x86-ct`.
///
/// NOTE: `f_ptr` and `g_ptr` are explicitly allowed to alias (matching Rust `&Poly, &Poly`).
#[verifier::spinoff_prover]
pub proof fn theorem_uws_mlkem_basemul_acc_avx2_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_MLKEM_BASEMUL_ACC_AVX2_BYTES@,
        (code_base as nat) + 570 <= (u64::MAX as nat) + 1,
        exts.len() >= 1203,
        spec_win64_entry(s0, code_base, ret_addr, 168),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 168) as u64, 168),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RCX), 512),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 512),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), 512),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R9), 512),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, ((spec_reg64(s0, REG_RSP) as nat) - 168) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_RSP), 8),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 512, ((spec_reg64(s0, REG_RSP) as nat) - 168) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 512, ((spec_reg64(s0, REG_RSP) as nat) - 168) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_R9), 512, ((spec_reg64(s0, REG_RSP) as nat) - 168) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_RDX), 512),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_R8), 512),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_R9), 512),
        spec_poly_canon(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RCX))),
        spec_poly_canon(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RDX))),
        spec_poly_canon(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_R8))),
        forall|j: int| 0 <= j < 256 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_R9), j) == GAMMAS_R2_EVEN_HS@[j],
    ensures
        spec_exec_n(code, code_base, exts, s0, 1203) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
        spec_read_poly_u16(s_end.mem, spec_reg64(s0, REG_RCX))
            == spec_poly_add(
                spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RCX)),
                spec_multiply_ntts(
                    spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RDX)),
                    spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_R8)),
                ),
            ),
        spec_poly_canon(spec_read_poly_u16(s_end.mem, spec_reg64(s0, REG_RCX))),
        forall|a: u64|
            !((spec_reg64(s0, REG_RSP).wrapping_sub(168u64) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RSP).wrapping_sub(168u64) as nat) + 168)
            && !((spec_reg64(s0, REG_RCX) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RCX) as nat) + 512)
                ==> #[trigger] s_end.mem[a] == s0.mem[a],
{
    let acc_ptr = spec_reg64(s0, REG_RCX);
    let f_ptr = spec_reg64(s0, REG_RDX);
    let g_ptr = spec_reg64(s0, REG_R8);
    let gam_ptr = spec_reg64(s0, REG_R9);
    let old_acc = spec_read_poly_u16(s0.mem, acc_ptr);
    let f_poly = spec_read_poly_u16(s0.mem, f_ptr);
    let g_poly = spec_read_poly_u16(s0.mem, g_ptr);
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(168u64);

    // Prologue: push rsi; sub rsp, 0xa0; save xmm6..15 (12 steps, 0x0000..0x0049)
    lemma_decode_push_r64(code, 0x0000, s0.rip, REG_RSI);
    lemma_mem_range_writable_subrange(s0, rsp_save, 168, (rsp0 - 8) as u64, 8);
    let s1 = lemma_step_push_reg(code, code_base, exts[0], s0, 1usize, REG_RSI);
    lemma_exec_one(code, code_base, exts, 0, s0, s1);

    assert((5u8 & 7u8) == 5u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    assert(spec_alu_op_from_code(5u8) == AluOp::Sub);
    assert(spec_alu_op_from_code(0u8) == AluOp::Add);
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(code.subrange(0x0008, 0x0049) =~= seq![
        0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8,
        0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
    ]);
    assert(code.subrange(0x0049, 0x0081) =~= seq![
        0xb8u8, 0x01u8, 0x0du8, 0x00u8, 0x00u8,
        0xc5u8, 0x79u8, 0x6eu8, 0xe0u8,
        0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xe4u8,
        0xb8u8, 0x01u8, 0xf3u8, 0x00u8, 0x00u8,
        0xc5u8, 0x79u8, 0x6eu8, 0xe8u8,
        0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xedu8,
        0xb8u8, 0xbfu8, 0x4eu8, 0x00u8, 0x00u8,
        0xc5u8, 0x79u8, 0x6eu8, 0xf0u8,
        0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xf6u8,
        0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8,
        0xc5u8, 0x79u8, 0x6eu8, 0xf8u8,
        0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xffu8,
    ]);
    assert(code.subrange(0x01d5, 0x0231) =~= seq![
        0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8,
        0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0xf9u8, 0xefu8, 0xc0u8,
        0xc5u8, 0xf1u8, 0xefu8, 0xc9u8,
        0xc5u8, 0xe9u8, 0xefu8, 0xd2u8,
        0xc5u8, 0xe1u8, 0xefu8, 0xdbu8,
        0xc5u8, 0xd9u8, 0xefu8, 0xe4u8,
        0xc5u8, 0xd1u8, 0xefu8, 0xedu8,
        0xc5u8, 0xf8u8, 0x77u8,
    ]);
    lemma_decode_alu_r64_imm32(code, 0x0001, s1.rip, REG_RSP, 5u8, 0x00a0u32);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    let s2 = lemma_step_alu_reg_dst(code, code_base, exts[1], s1, 7usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_sub64_math_any(spec_reg64(s1, REG_RSP), 0x00a0u64, s1.flags.cf, s1.flags.df);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);

    lemma_mem_range_rws_subrange(s2, rsp_save, 168, rsp_save, 160);
    let s12 = lemma_save_xmm6_15(code, code_base, exts, 2, s2, 0x0008);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s12, 2, 10);

    // Constants: ymm12..15 (12 steps), ymm11=0xffff (3 steps), ymm10=1353 (3 steps)
    let s24 = lemma_mlkem_const_setup(code, code_base, exts, 12, s12, 0x0049);
    lemma_exec_seq(code, code_base, exts, 0, s0, s12, s24, 12, 12);

    assert(0x79u8 == (0x00u8 | 0x79u8) as u8) by (bit_vector);
    assert(0x42u8 == (0x00u8 | 0x40u8 | 0x00u8 | 2u8) as u8) by (bit_vector);
    assert(0xffu8 == (0xffffu32 & 0xffu32) as u8 && 0xffu8 == ((0xffffu32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0xffffu32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0xffffu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0082, 0xffffu32);
    lemma_decode_mov_ri32(code, 0x0081, s24.rip, REG_RAX, 0xffffu32);
    let s25 = lemma_step_mov_ri(code, code_base, exts[24], s24, 5usize, Width::W32, true, REG_RAX, 0xffffu64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s24, s25, 24);
    lemma_decode_vmovd_xmm_r32(code, 0x0086, s25.rip, 11u8, REG_RAX);
    let s26 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[25], s25, 4usize, 11u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s25, s26, 25);
    lemma_decode_vpbroadcast_reg(code, 0x008a, s26.rip, SimdElemWidth::D32, 0x58u8, 11u8, 11u8);
    let s27 = lemma_step_vpbroadcast_reg(code, code_base, exts[26], s26, 5usize, SimdElemWidth::D32, 11u8, 11u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s26, s27, 26);

    assert(0x49u8 == (0x0549u32 & 0xffu32) as u8 && 0x05u8 == ((0x0549u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0549u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0549u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0090, 0x0549u32);
    lemma_decode_mov_ri32(code, 0x008f, s27.rip, REG_RAX, 0x0549u32);
    let s28 = lemma_step_mov_ri(code, code_base, exts[27], s27, 5usize, Width::W32, true, REG_RAX, 0x0549u64);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s27, s28, 27);
    lemma_decode_vmovd_xmm_r32(code, 0x0094, s28.rip, 10u8, REG_RAX);
    let s29 = lemma_step_vmovd_to_xmm_reg(code, code_base, exts[28], s28, 4usize, 10u8, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s28, s29, 28);
    lemma_decode_vpbroadcast_reg(code, 0x0098, s29.rip, SimdElemWidth::W16, 0x79u8, 10u8, 10u8);
    let s30 = lemma_step_vpbroadcast_reg(code, code_base, exts[29], s29, 5usize, SimdElemWidth::W16, 10u8, 10u8);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s29, s30, 29);

    // Loop init: xor rsi, rsi (1 step -> 31 total)
    lemma_decode_alu_rr64(code, 0x009d, s30.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s31 = lemma_step_alu_reg_dst(code, code_base, exts[30], s30, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s30, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s30, s31, 30);

    // Explicitly establish ymm11 = 0xffff (u32x8), ymm10 = 1353 (i16x16), and stack save framing at loop entry.
    lemma_reg32_of_reg64(s25, REG_RAX);
    assert((0xffffu64 & 0xffff_ffffu64) == 0xffffu64) by (bit_vector);
    assert(spec_read_reg_concrete(s25.regs, REG_RAX, Width::W32, true) == 0xffffu64);
    assert(spec_ymm_u32(spec_read_ymm_concrete(s26.ymm, 11u8), 0) == 0xffffu32);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] spec_ymm_u32(spec_read_ymm_concrete(s31.ymm, 11u8), k) == 0xffffu32 by {
        assert(spec_read_ymm_concrete(s27.ymm, 11u8) == spec_read_ymm_concrete(s31.ymm, 11u8));
    }
    lemma_reg32_of_reg64(s28, REG_RAX);
    assert((0x0549u64 & 0xffff_ffffu64) == 0x0549u64) by (bit_vector);
    assert(spec_read_reg_concrete(s28.regs, REG_RAX, Width::W32, true) == 0x0549u64);
    assert((0x0549u64 & 0xffffu64) as u16 == 0x0549u16) by (bit_vector);
    assert(spec_ymm_u16(spec_read_ymm_concrete(s29.ymm, 10u8), 0) == 0x0549u16);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s31.ymm, 10u8), k) == 1353i16 by {
        assert(spec_read_ymm_concrete(s30.ymm, 10u8) == spec_read_ymm_concrete(s31.ymm, 10u8));
        assert(spec_ymm_u16(spec_read_ymm_concrete(s30.ymm, 10u8), k) == 0x0549u16);
        assert((0x0549u16 as i16) == 1353i16) by (bit_vector);
    }
    assert((rsp_save + 160u64) as u64 == (rsp0 - 8) as u64);
    lemma_read_write_mem64_same(s0.mem, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_RSI));
    assert(spec_read_u64_mem(s1.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RSI));
    assert(spec_read_u64_mem(s31.mem, (rsp_save + 160u64) as u64) == spec_read_u64_mem(s1.mem, (rsp0 - 8) as u64)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s31.mem[((rsp_save + 160u64) as int + k) as u64]
            == s1.mem[((rsp0 - 8) as int + k) as u64] by {
            assert(((rsp_save + 160u64) as int + k) as u64 == ((rsp0 - 8) as int + k) as u64);
        }
    };
    assert(spec_read_u64_mem(s31.mem, (rsp_save + 160u64) as u64) == spec_reg64(s0, REG_RSI));
    assert(spec_reg64(s2, REG_RSP) == rsp_save);
    assert(spec_reg64(s24, REG_RSP) == rsp_save);
    assert(spec_reg64(s24, REG_RCX) == acc_ptr && spec_reg64(s24, REG_RDX) == f_ptr
        && spec_reg64(s24, REG_R8) == g_ptr && spec_reg64(s24, REG_R9) == gam_ptr);
    assert(spec_reg64(s24, REG_RBX) == spec_reg64(s0, REG_RBX)
        && spec_reg64(s24, REG_RBP) == spec_reg64(s0, REG_RBP)
        && spec_reg64(s24, REG_RDI) == spec_reg64(s0, REG_RDI)
        && spec_reg64(s24, REG_R12) == spec_reg64(s0, REG_R12)
        && spec_reg64(s24, REG_R13) == spec_reg64(s0, REG_R13)
        && spec_reg64(s24, REG_R14) == spec_reg64(s0, REG_R14)
        && spec_reg64(s24, REG_R15) == spec_reg64(s0, REG_R15));
    assert(forall|r: u8| r < 16u8 && r != REG_RAX ==> spec_reg64(s25, r) == spec_reg64(s24, r));
    assert(forall|r: u8| r < 16u8 && r != REG_RAX ==> spec_reg64(s28, r) == spec_reg64(s25, r));
    assert(forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RSI ==> spec_reg64(s31, r) == spec_reg64(s24, r));
    assert(spec_mlkem_const_ymms(s31));
    assert(spec_reg64(s31, REG_RSI) == 0u64);
    assert(spec_reg64(s31, REG_RSP) == rsp_save);
    assert(s31.mem == s12.mem);
    assert(s2.ymm == s0.ymm);
    assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16
        implies #[trigger] s31.mem[((rsp_save as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k] by {};
    assert forall|a: u64|
        !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 168)
            && !((acc_ptr as nat) <= (a as nat) && (a as nat) < (acc_ptr as nat) + 512)
            implies #[trigger] s31.mem[a] == s0.mem[a] by {};
    assert(spec_basemul_loop_inv(code_base, s0, s31, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, 0));

    // Loop: 16 * 72 = 1152 steps -> 1183 total
    let s_loop = lemma_basemul_loop(code, code_base, exts, 31, s0, s31, acc_ptr, f_ptr, g_ptr, gam_ptr, old_acc, f_poly, g_poly, 0);
    lemma_exec_seq(code, code_base, exts, 0, s0, s31, s_loop, 31, 1152);

    // Epilogue: restore xmm6..15 + scrub + vzeroupper (17 steps), add rsp 0xa0, pop rsi, ret (3 steps) -> 1203 total
    lemma_mem_range_readable_subrange(s_loop, rsp_save, 168, rsp_save, 160);
    let s_rest = lemma_restore_scrub_vzeroupper(code, code_base, exts, 1183, s_loop, 0x01d5, s0);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_loop, s_rest, 1183, 17);

    lemma_decode_alu_r64_imm32(code, 0x0231, s_rest.rip, REG_RSP, 0u8, 0x00a0u32);
    let s_sp = lemma_step_alu_reg_dst(code, code_base, exts[1200], s_rest, 7usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_add64_math_any(spec_reg64(s_rest, REG_RSP), 0x00a0u64, s_rest.flags.cf, s_rest.flags.df);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_rest, s_sp, 1200);

    lemma_decode_pop_r64(code, 0x0238, s_sp.rip, REG_RSI);
    lemma_mem_range_readable_subrange(s_sp, rsp_save, 168, (rsp0 - 8) as u64, 8);
    let s_pop = lemma_step_pop_reg(code, code_base, exts[1201], s_sp, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_sp, s_pop, 1201);

    lemma_decode_ret(code, 0x0239, s_pop.rip);
    let s_end = lemma_step_ret(code, code_base, exts[1202], s_pop, 1usize);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_pop, s_end, 1202);
    assert(spec_read_u64_mem(s_pop.mem, rsp0) == spec_read_u64_mem(s0.mem, rsp0));

    assert(spec_read_poly_u16(s_end.mem, acc_ptr) =~= spec_poly_add(old_acc, spec_multiply_ntts(f_poly, g_poly))) by {
        reveal(spec_basemul_target);
    };
    s_end
}

} // verus!
