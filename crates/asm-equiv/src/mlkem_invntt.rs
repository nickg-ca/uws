//! Verus machine-code functional-equivalence proof for `uws_mlkem_invntt_avx2`
//! (`1,178` bytes, `261` instructions, `1,540` dynamic execution steps).
//!
//! Directly executes `UWS_MLKEM_INVNTT_AVX2_BYTES` over `uws_x86_ct`'s concrete
//! `spec_decode_x86_64`, `eval_inst_ext_spec`, and `eval_simd_inst_spec` semantics.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::*;
use crate::exec_proof::spec_ranges_disjoint;
use crate::kernel_bytes::UWS_MLKEM_INVNTT_AVX2_BYTES;
use crate::simd_exec_hs::*;
use crate::simd_exec_hs::{lemma_decode_inc_r64, lemma_step_inc_r64};
use uws_tls::mlkem::field::{spec_add_q, spec_mul_q, spec_poly_canon, spec_sub_q};
use uws_tls::mlkem::ntt::{
    spec_inv_bfly, spec_inv_blocks, spec_inv_layers, spec_inv_ntt, spec_zeta,
};
use uws_x86_ct::isa::decoder::*;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::*;

// ============================================================================
// Wide-Range Montgomery Helper & FIPS 203 INTT Layer Characterization Lemmas
// ============================================================================

/// Representation invariant between a 256-coeff `i16` buffer in memory and a canonical `Seq<u16>`.
spec fn spec_inv_repr(mem: Map<u64, u8>, f_ptr: u64, f_spec: Seq<u16>, lo: int, hi: int) -> bool {
    f_spec.len() == 256
        && (forall|m: int| 0 <= m < 256 ==> #[trigger] f_spec[m] < 3329u16)
        && (forall|m: int|
            0 <= m < 256 ==> (lo <= #[trigger] spec_mem_i16(mem, f_ptr, m) as int
                && spec_mem_i16(mem, f_ptr, m) as int <= hi))
        && (forall|m: int|
            0 <= m < 256 ==> (#[trigger] spec_mem_i16(mem, f_ptr, m) as int) % 3329 == f_spec[m] as int)
}

/// Montgomery multiply with centered twiddle `|b| <= 1664` and wider input `|a| <= 4000`.
#[verifier::spinoff_prover]
proof fn lemma_mont_i16_twiddle_wide(a: i16, z_m: i16, a_mod: int, z_mod: int)
    requires
        -4000 <= a as int && a as int <= 4000,
        -1664 <= z_m as int && z_m as int <= 1664,
        (a as int) % 3329 == a_mod % 3329,
        (z_m as int) % 3329 == (z_mod * 65536) % 3329,
    ensures
        (spec_mont_i16(a, z_m) as int) % 3329 == (a_mod * z_mod) % 3329,
        -1800 <= spec_mont_i16(a, z_m) as int && spec_mont_i16(a, z_m) as int <= 1800,
{
    let lo = a.wrapping_mul(z_m);
    let hi = spec_mulhw_i16(a, z_m);
    let t = lo.wrapping_mul(-3327i16);
    let u = spec_mulhw_i16(t, 3329i16);
    lemma_mulhw_i16_eq_div(a, z_m);
    lemma_mulhw_i16_eq_div(t, 3329i16);
    assert((lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int)) by {
        let lo_u = lo as u16;
        let t_u = t as u16;
        lemma_i16_wrapping_mul_as_u16(lo, -3327i16);
        assert((-3327i16) as u16 == 62209u16) by (bit_vector);
        let q1 = ((lo_u as int) * 62209) / 65536;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((lo_u as int) * 62209, 65536);
        assert((t_u as int) * 3329 - (lo_u as int) == (3160 * (lo_u as int) - q1 * 3329) * 65536)
            by (nonlinear_arith)
            requires t_u as int == (lo_u as int) * 62209 - q1 * 65536;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(3160 * (lo_u as int) - q1 * 3329, lo_u as int, 65536);
        lemma_i16_wrapping_mul_as_u16(t, 3329i16);
        assert((3329i16) as u16 == 3329u16) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_small_mod(lo_u as nat, 65536);
    };
    let ab = (a as int) * (z_m as int);
    let diff = (hi as int) - (u as int);
    assert(diff * 65536 == ab - (t as int) * 3329) by (nonlinear_arith)
        requires
            ab == (hi as int) * 65536 + (lo as u16 as int),
            (t as int) * 3329 == (u as int) * 65536 + (t.wrapping_mul(3329i16) as u16 as int),
            (lo as u16 as int) == (t.wrapping_mul(3329i16) as u16 as int),
            diff == (hi as int) - (u as int);
    assert(-6656000 <= ab && ab <= 6656000) by (nonlinear_arith)
        requires -4000 <= a as int && a as int <= 4000, -1664 <= z_m as int && z_m as int <= 1664, ab == (a as int) * (z_m as int);
    assert(-1800 <= diff && diff <= 1800);
    let m = hi.wrapping_sub(u);
    assert(m as int == diff);
    assert((diff * 65536) % 3329 == ab % 3329) by {
        assert(diff * 65536 == ab + (-(t as int)) * 3329) by (nonlinear_arith)
            requires diff * 65536 == ab - (t as int) * 3329;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(t as int), ab, 3329);
    };
    assert(ab % 3329 == (a_mod * z_mod * 65536) % 3329) by {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(a as int, z_m as int, 3329);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(a_mod, z_mod * 65536, 3329);
        assert(a_mod * (z_mod * 65536) == a_mod * z_mod * 65536) by (nonlinear_arith);
    };
    let lhs = diff * 65536;
    let rhs = a_mod * z_mod * 65536;
    let k = (lhs - rhs) / 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(lhs - rhs, 3329);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(lhs, rhs, 3329);
    let d = diff - a_mod * z_mod;
    assert(d == (169 * k - 3327 * d) * 3329) by (nonlinear_arith)
        requires lhs - rhs == 3329 * k, d * 65536 == lhs - rhs;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(169 * k - 3327 * d, a_mod * z_mod, 3329);
}

/// Core congruence proof for one INTT butterfly lane (`barrett(t + u)`, `mont(u - t, z_m)`).
#[verifier::spinoff_prover]
proof fn lemma_inv_bfly_lane_math(t_i16: i16, u_i16: i16, z_m: i16, t_c: u16, u_c: u16, z: int, bound_in: int)
    requires
        bound_in <= 3328 && -bound_in <= t_i16 as int && t_i16 as int <= bound_in
            && -bound_in <= u_i16 as int && u_i16 as int <= bound_in,
        bound_in <= 2000 || (0 <= t_i16 as int && 0 <= u_i16 as int),
        -1664 <= z_m as int && z_m as int <= 1664,
        t_c < 3329u16 && u_c < 3329u16,
        (t_i16 as int) % 3329 == t_c as int,
        (u_i16 as int) % 3329 == u_c as int,
        (z_m as int) % 3329 == (z * 65536) % 3329,
    ensures
        ({
            let r_lo = spec_barrett_i16(t_i16.wrapping_add(u_i16));
            let r_hi = spec_mont_i16(u_i16.wrapping_sub(t_i16), z_m);
            -1800 <= r_lo as int && r_lo as int <= 1800
                && -1800 <= r_hi as int && r_hi as int <= 1800
                && (r_lo as int) % 3329 == spec_add_q(t_c as int, u_c as int)
                && (r_hi as int) % 3329 == spec_mul_q(z, spec_sub_q(u_c as int, t_c as int))
        }),
{
    let sum = t_i16.wrapping_add(u_i16);
    let diff = u_i16.wrapping_sub(t_i16);
    assert(sum as int == (t_i16 as int) + (u_i16 as int));
    assert(diff as int == (u_i16 as int) - (t_i16 as int));
    assert(-4000 <= diff as int && diff as int <= 4000);
    let r_lo = spec_barrett_i16(sum);
    lemma_barrett_i16_math(sum);
    assert((r_lo as int) % 3329 == spec_add_q(t_c as int, u_c as int)) by {
        vstd::arithmetic::div_mod::lemma_add_mod_noop(t_i16 as int, u_i16 as int, 3329);
    };
    assert((diff as int) % 3329 == spec_sub_q(u_c as int, t_c as int) % 3329) by {
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(u_i16 as int, t_i16 as int, 3329);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(u_c as int, 3329 - t_c as int, 3329);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, (u_c as int) - (t_c as int), 3329);
    };
    lemma_mont_i16_twiddle_wide(diff, z_m, spec_sub_q(u_c as int, t_c as int), z);
    assert((spec_mont_i16(diff, z_m) as int) % 3329 == spec_mul_q(z, spec_sub_q(u_c as int, t_c as int))) by {
        assert(spec_sub_q(u_c as int, t_c as int) * z == z * spec_sub_q(u_c as int, t_c as int)) by (nonlinear_arith);
    };
}

/// Pointwise characterization of one `spec_inv_bfly(f, len, z, start, start + len)`.
#[verifier::spinoff_prover]
proof fn lemma_inv_bfly_pointwise(f: Seq<u16>, len: int, z: int, j: int, end: int, orig: Seq<u16>, start: int)
    requires
        f.len() == 256 && orig.len() == 256 && len > 0,
        0 <= start && start <= j && j <= end && end == start + len && start + 2 * len <= 256,
        forall|m: int| 0 <= m < 256 && !(start <= m < j) && !(start + len <= m < j + len) ==> f[m] == orig[m],
        forall|m: int| start <= m < j ==> f[m] == spec_add_q(orig[m] as int, orig[m + len] as int) as u16,
        forall|m: int| start <= m < j ==> #[trigger] f[m + len] == spec_mul_q(z, spec_sub_q(orig[m + len] as int, orig[m] as int)) as u16,
    ensures
        spec_inv_bfly(f, len, z, j, end).len() == 256,
        forall|m: int| 0 <= m < 256 && !(start <= m < start + 2 * len) ==> spec_inv_bfly(f, len, z, j, end)[m] == orig[m],
        forall|m: int| start <= m < end ==> spec_inv_bfly(f, len, z, j, end)[m] == spec_add_q(orig[m] as int, orig[m + len] as int) as u16,
        forall|m: int| start <= m < end ==> #[trigger] spec_inv_bfly(f, len, z, j, end)[m + len] == spec_mul_q(z, spec_sub_q(orig[m + len] as int, orig[m] as int)) as u16,
    decreases end - j,
{
    if j < end {
        let t = f[j] as int;
        let u = f[j + len] as int;
        let f2 = f.update(j, spec_add_q(t, u) as u16).update(j + len, spec_mul_q(z, spec_sub_q(u, t)) as u16);
        lemma_inv_bfly_pointwise(f2, len, z, j + 1, end, orig, start);
    }
}

/// Closed-form pointwise characterization of one full INTT layer `spec_inv_blocks(f, len, i0, start)`.
pub open spec fn spec_inv_layer_fn(f: Seq<u16>, len: int, i0: int, m: int) -> u16 {
    let blk = m / (2 * len);
    let pos = m % (2 * len);
    let z = spec_zeta(i0 - blk);
    if pos < len {
        spec_add_q(f[m] as int, f[m + len] as int) as u16
    } else {
        spec_mul_q(z, spec_sub_q(f[m] as int, f[m - len] as int)) as u16
    }
}

#[verifier::spinoff_prover]
proof fn lemma_inv_blocks_pointwise_step(f: Seq<u16>, orig: Seq<u16>, len: int, i0: int, i: int, start: int)
    requires
        f.len() == 256 && orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
        0 <= start && start < 256 && start % (2 * len) == 0,
        i == i0 - start / (2 * len),
        forall|m: int| 0 <= m < start ==> f[m] == spec_inv_layer_fn(orig, len, i0, m),
        forall|m: int| start <= m < 256 ==> f[m] == orig[m],
    ensures ({
        let d2 = 2 * len;
        let f2 = spec_inv_bfly(f, len, spec_zeta(i), start, start + len);
        start + d2 <= 256 && (start + d2) % d2 == 0
            && i - 1 == i0 - (start + d2) / d2
            && f2.len() == 256
            && (forall|m: int| 0 <= m < start + d2 ==> f2[m] == spec_inv_layer_fn(orig, len, i0, m))
            && (forall|m: int| start + d2 <= m < 256 ==> f2[m] == orig[m])
    }),
{
    let z = spec_zeta(i);
    let f2 = spec_inv_bfly(f, len, z, start, start + len);
    let d2 = 2 * len;
    let k = start / d2;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(start, d2);
    assert(start == d2 * k);
    assert(d2 == 256 || d2 == 128 || d2 == 64 || d2 == 32 || d2 == 16 || d2 == 8 || d2 == 4);
    assert(start + d2 <= 256) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(256, d2);
        let q256 = 256int / d2;
        assert(256int == d2 * q256);
        assert(k < q256) by (nonlinear_arith)
            requires d2 > 0, start < 256, start == d2 * k, 256int == d2 * q256;
        assert(start + d2 <= 256) by (nonlinear_arith)
            requires d2 > 0, start == d2 * k, 256int == d2 * q256, k + 1 <= q256;
    };
    lemma_inv_bfly_pointwise(f, len, z, start, start + len, f, start);
    assert(f2.len() == 256);
    assert forall|m: int| 0 <= m < start + d2 implies f2[m] == spec_inv_layer_fn(orig, len, i0, m) by {
        if m >= start {
            let d = m - start;
            assert(k * d2 == d2 * k) by (nonlinear_arith);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, d2, k, d);
            assert(m / d2 == k && m % d2 == d && i == i0 - k);
            if d < len {
                assert(f[m] == orig[m] && f[m + len] == orig[m + len]);
                assert(f2[m] == spec_add_q(orig[m] as int, orig[m + len] as int) as u16);
            } else {
                let j = m - len;
                assert(start <= j && j < start + len && j + len == m);
                assert(f[m] == orig[m] && f[j] == orig[j]);
                assert(f2[j + len] == spec_mul_q(z, spec_sub_q(orig[j + len] as int, orig[j] as int)) as u16);
            }
        } else {
            assert(f2[m] == f[m]);
        }
    };
    assert forall|m: int| start + d2 <= m < 256 implies f2[m] == orig[m] by {
        assert(f2[m] == f[m]);
    };
    assert(start + d2 == d2 * (k + 1)) by (nonlinear_arith) requires start == d2 * k;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(start + d2, d2, k + 1, 0);
}

#[verifier::spinoff_prover]
proof fn lemma_inv_blocks_pointwise(f: Seq<u16>, orig: Seq<u16>, len: int, i0: int, i: int, start: int)
    requires
        f.len() == 256 && orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
        0 <= start && start <= 256 && start % (2 * len) == 0,
        i == i0 - start / (2 * len),
        forall|m: int| 0 <= m < start ==> f[m] == spec_inv_layer_fn(orig, len, i0, m),
        forall|m: int| start <= m < 256 ==> f[m] == orig[m],
    ensures
        spec_inv_blocks(f, len, i, start).0.len() == 256,
        spec_inv_blocks(f, len, i, start).1 == i0 - 128int / len,
        forall|m: int| 0 <= m < 256 ==> spec_inv_blocks(f, len, i, start).0[m] == spec_inv_layer_fn(orig, len, i0, m),
    decreases (if start < 256 { 256 - start } else { 0int }),
{
    if start < 256 {
        lemma_inv_blocks_pointwise_step(f, orig, len, i0, i, start);
        let f2 = spec_inv_bfly(f, len, spec_zeta(i), start, start + len);
        lemma_inv_blocks_pointwise(f2, orig, len, i0, i - 1, start + 2 * len);
    } else {
        assert(start == 256);
        assert(256int / (2 * len) == 128int / len);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_inv_layer_spec_canon(orig: Seq<u16>, len: int, i0: int)
    requires
        orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
    ensures
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_inv_layer_fn(orig, len, i0, m) < 3329u16,
{
    assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_inv_layer_fn(orig, len, i0, m) < 3329u16 by {
        if m % (2 * len) < len {
            assert(0 <= spec_add_q(orig[m] as int, orig[m + len] as int) && spec_add_q(orig[m] as int, orig[m + len] as int) < 3329);
        } else {
            let z = spec_zeta(i0 - m / (2 * len));
            let s = spec_sub_q(orig[m] as int, orig[m - len] as int);
            assert(0 <= spec_mul_q(z, s) && spec_mul_q(z, s) < 3329);
        }
    }
}

// ============================================================================
// Address & SIMD Lane Permutation Lemmas
// ============================================================================

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_sib1_disp_inv(s: SpecConcreteState, base: u8, index: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128, base < 16u8, index < 16u8,
        0 <= disp && disp <= 256, spec_reg64(s, index) <= 512,
        (spec_reg64(s, base) as nat) + (spec_reg64(s, index) as nat) + (disp as nat) < (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 1u8)), disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (spec_reg64(s, index) as int) + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base); let iv = spec_reg64(s, index);
    assert(iv.wrapping_mul(1u64) == iv);
    assert(bv.wrapping_add(iv).wrapping_add(disp as u64) == ((bv as nat) + (iv as nat) + (disp as nat)) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_sib2_inv(s: SpecConcreteState, base: u8, index: u8, ft: u64)
    requires
        s.regs.len() == 128, base < 16u8, index < 16u8,
        spec_reg64(s, index) < 16,
        (spec_reg64(s, base) as nat) + 256 <= (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 2u8)), disp: 0i64, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (spec_reg64(s, index) as int) * 2) as u64),
{
    let bv = spec_reg64(s, base); let iv = spec_reg64(s, index);
    assert(bv.wrapping_add(iv.wrapping_mul(2u64)).wrapping_add(0u64) == ((bv as int) + (iv as int) * 2) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_base_disp_inv(s: SpecConcreteState, base: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128, base < 16u8, 0 <= disp && disp <= 256,
        (spec_reg64(s, base) as nat) + (disp as nat) < (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: None, disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base);
    assert(bv.wrapping_add(disp as u64) == ((bv as nat) + (disp as nat)) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_mem_load_i16_inv(mem: Map<u64, u8>, ea: u64, k: int)
    requires 0 <= k < 16, (ea as nat) + 32 <= (u64::MAX as nat) + 1,
    ensures spec_ymm_i16(Seq::new(32, |i: int| mem[((ea as int) + i) as u64]), k) == spec_mem_i16(mem, ea, k),
{}

#[verifier::spinoff_prover]
proof fn lemma_ymm_mem_store_i16_inv(mem: Map<u64, u8>, ea: u64, val: Seq<u8>, k: int)
    requires val.len() == 32, 0 <= k < 16, (ea as nat) + 32 <= (u64::MAX as nat) + 1,
        forall|i: int| 0 <= i < 32 ==> #[trigger] mem[((ea as int) + i) as u64] == val[i],
    ensures spec_mem_i16(mem, ea, k) == spec_ymm_i16(val, k),
{
    let a = ((ea as int) + k * 2) as u64;
    assert(mem[((ea as int) + (2 * k)) as u64] == val[2 * k] && ((ea as int) + (2 * k)) as u64 == a);
    assert(mem[((ea as int) + (2 * k + 1)) as u64] == val[2 * k + 1] && ((ea as int) + (2 * k + 1)) as u64 == (a + 1u64) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_vperm2i128_i16_inv(a: Seq<u8>, b: Seq<u8>, imm: u8, k: int)
    requires a.len() == 32, b.len() == 32, imm == 0x20u8 || imm == 0x31u8, 0 <= k < 16,
    ensures spec_ymm_i16(spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, a, b, imm), k)
        == (if imm == 0x20u8 { if k < 8 { spec_ymm_i16(a, k) } else { spec_ymm_i16(b, k - 8) } }
            else { if k < 8 { spec_ymm_i16(a, k + 8) } else { spec_ymm_i16(b, k) } }),
{
    let out = spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, a, b, imm);
    assert(out.len() == 32);
    if imm == 0x20u8 {
        assert((0x20u8 & 0x0fu8) == 0u8 && ((0x20u8 >> 4u8) & 0x0fu8) == 2u8
            && (0u8 & 0x08u8) == 0u8 && (2u8 & 0x08u8) == 0u8
            && (0u8 & 3u8) == 0u8 && (2u8 & 3u8) == 2u8) by (bit_vector);
        if k < 8 {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k) == a[2 * k]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k + 1) == a[2 * k + 1]);
            assert(out[2*k] == a[2*k] && out[2*k+1] == a[2*k+1]);
        } else {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k) == b[2 * (k - 8)]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k + 1) == b[2 * (k - 8) + 1]);
            assert(out[2*k] == b[2*(k-8)] && out[2*k+1] == b[2*(k-8)+1]);
        }
    } else {
        assert((0x31u8 & 0x0fu8) == 1u8 && ((0x31u8 >> 4u8) & 0x0fu8) == 3u8
            && (1u8 & 0x08u8) == 0u8 && (3u8 & 0x08u8) == 0u8
            && (1u8 & 3u8) == 1u8 && (3u8 & 3u8) == 3u8) by (bit_vector);
        if k < 8 {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k) == a[2 * (k + 8)]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k + 1) == a[2 * (k + 8) + 1]);
            assert(out[2*k] == a[2*(k+8)] && out[2*k+1] == a[2*(k+8)+1]);
        } else {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k) == b[2 * k]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k + 1) == b[2 * k + 1]);
            assert(out[2*k] == b[2*k] && out[2*k+1] == b[2*k+1]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_vpunpckqdq_i16_inv(is_hi: bool, a: Seq<u8>, b: Seq<u8>, k: int)
    requires a.len() == 32, b.len() == 32, 0 <= k < 16,
    ensures spec_ymm_i16(spec_eval_simd_bin(if is_hi { SimdAluOp::Vpunpckhqdq } else { SimdAluOp::Vpunpcklqdq }, a, b), k)
        == (if !is_hi {
                if k < 4 { spec_ymm_i16(a, k) } else if k < 8 { spec_ymm_i16(b, k - 4) }
                else if k < 12 { spec_ymm_i16(a, k) } else { spec_ymm_i16(b, k - 4) }
            } else {
                if k < 4 { spec_ymm_i16(a, k + 4) } else if k < 8 { spec_ymm_i16(b, k) }
                else if k < 12 { spec_ymm_i16(a, k + 4) } else { spec_ymm_i16(b, k) }
            }),
{
    let out = spec_eval_simd_bin(if is_hi { SimdAluOp::Vpunpckhqdq } else { SimdAluOp::Vpunpcklqdq }, a, b);
    assert(out.len() == 32);
    if !is_hi {
        if k < 4 { assert(out[2*k] == a[2*k] && out[2*k+1] == a[2*k+1]); }
        else if k < 8 { assert(out[2*k] == b[2*(k-4)] && out[2*k+1] == b[2*(k-4)+1]); }
        else if k < 12 { assert(out[2*k] == a[2*k] && out[2*k+1] == a[2*k+1]); }
        else { assert(out[2*k] == b[2*(k-4)] && out[2*k+1] == b[2*(k-4)+1]); }
    } else {
        if k < 4 { assert(out[2*k] == a[2*(k+4)] && out[2*k+1] == a[2*(k+4)+1]); }
        else if k < 8 { assert(out[2*k] == b[2*k] && out[2*k+1] == b[2*k+1]); }
        else if k < 12 { assert(out[2*k] == a[2*(k+4)] && out[2*k+1] == a[2*(k+4)+1]); }
        else { assert(out[2*k] == b[2*k] && out[2*k+1] == b[2*k+1]); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_vpshufd_d8_i16_inv(a: Seq<u8>, k: int)
    requires a.len() == 32, 0 <= k < 16,
    ensures spec_ymm_i16(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0xd8u8), k)
        == spec_ymm_i16(a, {
            let base = if k < 8 { 0int } else { 8int };
            let r = k - base;
            let d = r / 2;
            let sd = if d == 0 { 0int } else if d == 1 { 2int } else if d == 2 { 1int } else { 3int };
            base + sd * 2 + (r % 2)
        }),
{
    let out = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0xd8u8);
    assert(out.len() == 32);
    assert(((0xd8u8 >> 0u8) & 3u8) == 0u8 && ((0xd8u8 >> 2u8) & 3u8) == 2u8 && ((0xd8u8 >> 4u8) & 3u8) == 1u8 && ((0xd8u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    let base = if k < 8 { 0int } else { 8int };
    let r = k - base;
    let d = r / 2;
    let sd = if d == 0 { 0int } else if d == 1 { 2int } else if d == 2 { 1int } else { 3int };
    let src_k = base + sd * 2 + (r % 2);
    assert(spec_eval_simd_shuffle_imm_byte(SimdShuffleImmOp::Vpshufd, a, 0xd8u8, 2 * k) == a[2 * src_k]);
    assert(spec_eval_simd_shuffle_imm_byte(SimdShuffleImmOp::Vpshufd, a, 0xd8u8, 2 * k + 1) == a[2 * src_k + 1]);
    assert(out[2*k] == a[2*src_k] && out[2*k+1] == a[2*src_k+1]);
}

#[verifier::spinoff_prover]
proof fn lemma_decode_vex2_vmovdqu_sib_disp32_inv(
    code: Seq<u8>, off: int, rip: u64, is_store: bool, reg: u8, base: u8, index: u8, disp32: u32,
)
    requires
        0 <= off && off + 9 <= code.len(), code.len() <= usize::MAX as int,
        reg < 16u8, base < 8u8, index < 8u8, index != 4u8,
        code[off] == 0xc5u8,
        code[off + 1] == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8,
        code[off + 2] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 3] == spec_modrm_byte(2u8, reg, 4u8),
        code[off + 4] == spec_sib_byte(0u8, index, base),
        code[off + 5] == (disp32 & 0xffu32) as u8,
        code[off + 6] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[off + 7] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[off + 8] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(if is_store {
                SimdInst::VmovdquStore { is_256: true, dst: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false }, src: reg }
            } else {
                SimdInst::VmovdquLoad { is_256: true, dst: reg, src: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false } }
            }),
            9usize,
        )),
{
    let b1 = code[off + 1]; let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    assert(b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 2u8)) as u8) by (bit_vector)
        requires b1 == (((if reg >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8;
    lemma_vex2_header(b1, reg >= 8u8, 0u8, true, 2u8);
    assert((1u8 << 0u8) == 1u8) by (bit_vector);
    lemma_decode_modrm_sib_disp32(code, off + 3, reg >= 8u8, false, false, reg, base, index, 0u8, disp32);
    assert(spec_read_u8(code, off + 2) == Some((op_b, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false };
    let inst = X86Inst::Simd(if is_store { SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg } } else { SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem } });
    assert(spec_finish_decode(inst, off, (off + 9) as usize, code.len() as int) == Some((inst, 9usize)));
    lemma_decode_vex2(code, off, rip, b1, inst, 9usize);
}

// ============================================================================

#[verifier::opaque]
spec fn spec_inv_code() -> Seq<u8> {
    UWS_MLKEM_INVNTT_AVX2_BYTES@
}

#[verifier::spinoff_prover]
proof fn lemma_inv_bfly_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code.subrange(0x00b8, 0x00ea) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x00b8] == 0xc5u8 && code[0x00b9] == 0x7du8 && code[0x00ba] == 0xfdu8 && code[0x00bb] == 0xc1u8 && code[0x00bc] == 0xc5u8 && code[0x00bd] == 0x75u8 && code[0x00be] == 0xf9u8 && code[0x00bf] == 0xc8u8,
        code[0x00c0] == 0xc4u8 && code[0x00c1] == 0xc1u8 && code[0x00c2] == 0x3du8 && code[0x00c3] == 0xe5u8 && code[0x00c4] == 0xdeu8 && code[0x00c5] == 0xc5u8 && code[0x00c6] == 0x85u8 && code[0x00c7] == 0xfdu8,
        code[0x00c8] == 0xdbu8 && code[0x00c9] == 0xc5u8 && code[0x00ca] == 0xe5u8 && code[0x00cb] == 0x71u8 && code[0x00cc] == 0xe3u8 && code[0x00cd] == 0x0au8 && code[0x00ce] == 0xc5u8 && code[0x00cf] == 0x9du8,
        code[0x00d0] == 0xd5u8 && code[0x00d1] == 0xdbu8 && code[0x00d2] == 0xc5u8 && code[0x00d3] == 0x3du8 && code[0x00d4] == 0xf9u8 && code[0x00d5] == 0xc3u8 && code[0x00d6] == 0xc5u8 && code[0x00d7] == 0xb5u8,
        code[0x00d8] == 0xd5u8 && code[0x00d9] == 0xdau8 && code[0x00da] == 0xc5u8 && code[0x00db] == 0xb5u8 && code[0x00dc] == 0xe5u8 && code[0x00dd] == 0xe2u8 && code[0x00de] == 0xc5u8 && code[0x00df] == 0x95u8,
        code[0x00e0] == 0xd5u8 && code[0x00e1] == 0xdbu8 && code[0x00e2] == 0xc5u8 && code[0x00e3] == 0x9du8 && code[0x00e4] == 0xe5u8 && code[0x00e5] == 0xdbu8 && code[0x00e6] == 0xc5u8 && code[0x00e7] == 0x5du8,
        code[0x00e8] == 0xf9u8 && code[0x00e9] == 0xcbu8,
        code.subrange(0x013d, 0x016f) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x013d] == 0xc5u8 && code[0x013e] == 0x7du8 && code[0x013f] == 0xfdu8 && code[0x0140] == 0xc1u8 && code[0x0141] == 0xc5u8 && code[0x0142] == 0x75u8 && code[0x0143] == 0xf9u8 && code[0x0144] == 0xc8u8,
        code[0x0145] == 0xc4u8 && code[0x0146] == 0xc1u8 && code[0x0147] == 0x3du8 && code[0x0148] == 0xe5u8 && code[0x0149] == 0xdeu8 && code[0x014a] == 0xc5u8 && code[0x014b] == 0x85u8 && code[0x014c] == 0xfdu8,
        code[0x014d] == 0xdbu8 && code[0x014e] == 0xc5u8 && code[0x014f] == 0xe5u8 && code[0x0150] == 0x71u8 && code[0x0151] == 0xe3u8 && code[0x0152] == 0x0au8 && code[0x0153] == 0xc5u8 && code[0x0154] == 0x9du8,
        code[0x0155] == 0xd5u8 && code[0x0156] == 0xdbu8 && code[0x0157] == 0xc5u8 && code[0x0158] == 0x3du8 && code[0x0159] == 0xf9u8 && code[0x015a] == 0xc3u8 && code[0x015b] == 0xc5u8 && code[0x015c] == 0xb5u8,
        code[0x015d] == 0xd5u8 && code[0x015e] == 0xdau8 && code[0x015f] == 0xc5u8 && code[0x0160] == 0xb5u8 && code[0x0161] == 0xe5u8 && code[0x0162] == 0xe2u8 && code[0x0163] == 0xc5u8 && code[0x0164] == 0x95u8,
        code[0x0165] == 0xd5u8 && code[0x0166] == 0xdbu8 && code[0x0167] == 0xc5u8 && code[0x0168] == 0x9du8 && code[0x0169] == 0xe5u8 && code[0x016a] == 0xdbu8 && code[0x016b] == 0xc5u8 && code[0x016c] == 0x5du8,
        code[0x016d] == 0xf9u8 && code[0x016e] == 0xcbu8,
        code.subrange(0x01b8, 0x01ea) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x01b8] == 0xc5u8 && code[0x01b9] == 0x7du8 && code[0x01ba] == 0xfdu8 && code[0x01bb] == 0xc1u8 && code[0x01bc] == 0xc5u8 && code[0x01bd] == 0x75u8 && code[0x01be] == 0xf9u8 && code[0x01bf] == 0xc8u8,
        code[0x01c0] == 0xc4u8 && code[0x01c1] == 0xc1u8 && code[0x01c2] == 0x3du8 && code[0x01c3] == 0xe5u8 && code[0x01c4] == 0xdeu8 && code[0x01c5] == 0xc5u8 && code[0x01c6] == 0x85u8 && code[0x01c7] == 0xfdu8,
        code[0x01c8] == 0xdbu8 && code[0x01c9] == 0xc5u8 && code[0x01ca] == 0xe5u8 && code[0x01cb] == 0x71u8 && code[0x01cc] == 0xe3u8 && code[0x01cd] == 0x0au8 && code[0x01ce] == 0xc5u8 && code[0x01cf] == 0x9du8,
        code[0x01d0] == 0xd5u8 && code[0x01d1] == 0xdbu8 && code[0x01d2] == 0xc5u8 && code[0x01d3] == 0x3du8 && code[0x01d4] == 0xf9u8 && code[0x01d5] == 0xc3u8 && code[0x01d6] == 0xc5u8 && code[0x01d7] == 0xb5u8,
        code[0x01d8] == 0xd5u8 && code[0x01d9] == 0xdau8 && code[0x01da] == 0xc5u8 && code[0x01db] == 0xb5u8 && code[0x01dc] == 0xe5u8 && code[0x01dd] == 0xe2u8 && code[0x01de] == 0xc5u8 && code[0x01df] == 0x95u8,
        code[0x01e0] == 0xd5u8 && code[0x01e1] == 0xdbu8 && code[0x01e2] == 0xc5u8 && code[0x01e3] == 0x9du8 && code[0x01e4] == 0xe5u8 && code[0x01e5] == 0xdbu8 && code[0x01e6] == 0xc5u8 && code[0x01e7] == 0x5du8,
        code[0x01e8] == 0xf9u8 && code[0x01e9] == 0xcbu8,
        code.subrange(0x0238, 0x026a) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x0238] == 0xc5u8 && code[0x0239] == 0x7du8 && code[0x023a] == 0xfdu8 && code[0x023b] == 0xc1u8 && code[0x023c] == 0xc5u8 && code[0x023d] == 0x75u8 && code[0x023e] == 0xf9u8 && code[0x023f] == 0xc8u8,
        code[0x0240] == 0xc4u8 && code[0x0241] == 0xc1u8 && code[0x0242] == 0x3du8 && code[0x0243] == 0xe5u8 && code[0x0244] == 0xdeu8 && code[0x0245] == 0xc5u8 && code[0x0246] == 0x85u8 && code[0x0247] == 0xfdu8,
        code[0x0248] == 0xdbu8 && code[0x0249] == 0xc5u8 && code[0x024a] == 0xe5u8 && code[0x024b] == 0x71u8 && code[0x024c] == 0xe3u8 && code[0x024d] == 0x0au8 && code[0x024e] == 0xc5u8 && code[0x024f] == 0x9du8,
        code[0x0250] == 0xd5u8 && code[0x0251] == 0xdbu8 && code[0x0252] == 0xc5u8 && code[0x0253] == 0x3du8 && code[0x0254] == 0xf9u8 && code[0x0255] == 0xc3u8 && code[0x0256] == 0xc5u8 && code[0x0257] == 0xb5u8,
        code[0x0258] == 0xd5u8 && code[0x0259] == 0xdau8 && code[0x025a] == 0xc5u8 && code[0x025b] == 0xb5u8 && code[0x025c] == 0xe5u8 && code[0x025d] == 0xe2u8 && code[0x025e] == 0xc5u8 && code[0x025f] == 0x95u8,
        code[0x0260] == 0xd5u8 && code[0x0261] == 0xdbu8 && code[0x0262] == 0xc5u8 && code[0x0263] == 0x9du8 && code[0x0264] == 0xe5u8 && code[0x0265] == 0xdbu8 && code[0x0266] == 0xc5u8 && code[0x0267] == 0x5du8,
        code[0x0268] == 0xf9u8 && code[0x0269] == 0xcbu8,
        code.subrange(0x02a7, 0x02d9) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x02a7] == 0xc5u8 && code[0x02a8] == 0x7du8 && code[0x02a9] == 0xfdu8 && code[0x02aa] == 0xc1u8 && code[0x02ab] == 0xc5u8 && code[0x02ac] == 0x75u8 && code[0x02ad] == 0xf9u8 && code[0x02ae] == 0xc8u8,
        code[0x02af] == 0xc4u8 && code[0x02b0] == 0xc1u8 && code[0x02b1] == 0x3du8 && code[0x02b2] == 0xe5u8 && code[0x02b3] == 0xdeu8 && code[0x02b4] == 0xc5u8 && code[0x02b5] == 0x85u8 && code[0x02b6] == 0xfdu8,
        code[0x02b7] == 0xdbu8 && code[0x02b8] == 0xc5u8 && code[0x02b9] == 0xe5u8 && code[0x02ba] == 0x71u8 && code[0x02bb] == 0xe3u8 && code[0x02bc] == 0x0au8 && code[0x02bd] == 0xc5u8 && code[0x02be] == 0x9du8,
        code[0x02bf] == 0xd5u8 && code[0x02c0] == 0xdbu8 && code[0x02c1] == 0xc5u8 && code[0x02c2] == 0x3du8 && code[0x02c3] == 0xf9u8 && code[0x02c4] == 0xc3u8 && code[0x02c5] == 0xc5u8 && code[0x02c6] == 0xb5u8,
        code[0x02c7] == 0xd5u8 && code[0x02c8] == 0xdau8 && code[0x02c9] == 0xc5u8 && code[0x02ca] == 0xb5u8 && code[0x02cb] == 0xe5u8 && code[0x02cc] == 0xe2u8 && code[0x02cd] == 0xc5u8 && code[0x02ce] == 0x95u8,
        code[0x02cf] == 0xd5u8 && code[0x02d0] == 0xdbu8 && code[0x02d1] == 0xc5u8 && code[0x02d2] == 0x9du8 && code[0x02d3] == 0xe5u8 && code[0x02d4] == 0xdbu8 && code[0x02d5] == 0xc5u8 && code[0x02d6] == 0x5du8,
        code[0x02d7] == 0xf9u8 && code[0x02d8] == 0xcbu8,
        code.subrange(0x0325, 0x0357) == seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8],
        code[0x0325] == 0xc5u8 && code[0x0326] == 0x7du8 && code[0x0327] == 0xfdu8 && code[0x0328] == 0xc1u8 && code[0x0329] == 0xc5u8 && code[0x032a] == 0x75u8 && code[0x032b] == 0xf9u8 && code[0x032c] == 0xc8u8,
        code[0x032d] == 0xc4u8 && code[0x032e] == 0xc1u8 && code[0x032f] == 0x3du8 && code[0x0330] == 0xe5u8 && code[0x0331] == 0xdeu8 && code[0x0332] == 0xc5u8 && code[0x0333] == 0x85u8 && code[0x0334] == 0xfdu8,
        code[0x0335] == 0xdbu8 && code[0x0336] == 0xc5u8 && code[0x0337] == 0xe5u8 && code[0x0338] == 0x71u8 && code[0x0339] == 0xe3u8 && code[0x033a] == 0x0au8 && code[0x033b] == 0xc5u8 && code[0x033c] == 0x9du8,
        code[0x033d] == 0xd5u8 && code[0x033e] == 0xdbu8 && code[0x033f] == 0xc5u8 && code[0x0340] == 0x3du8 && code[0x0341] == 0xf9u8 && code[0x0342] == 0xc3u8 && code[0x0343] == 0xc5u8 && code[0x0344] == 0xb5u8,
        code[0x0345] == 0xd5u8 && code[0x0346] == 0xdau8 && code[0x0347] == 0xc5u8 && code[0x0348] == 0xb5u8 && code[0x0349] == 0xe5u8 && code[0x034a] == 0xe2u8 && code[0x034b] == 0xc5u8 && code[0x034c] == 0x95u8,
        code[0x034d] == 0xd5u8 && code[0x034e] == 0xdbu8 && code[0x034f] == 0xc5u8 && code[0x0350] == 0x9du8 && code[0x0351] == 0xe5u8 && code[0x0352] == 0xdbu8 && code[0x0353] == 0xc5u8 && code[0x0354] == 0x5du8,
        code[0x0355] == 0xf9u8 && code[0x0356] == 0xcbu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x00b8, 0x00ea) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x013d, 0x016f) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x01b8, 0x01ea) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0238, 0x026a) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x02a7, 0x02d9) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0325, 0x0357) =~= seq![0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l6_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0095] == 0xc5u8 && code[0x0096] == 0xfeu8 && code[0x0097] == 0x6fu8 && code[0x0098] == 0x34u8 && code[0x0099] == 0x31u8 && code[0x009a] == 0xc5u8 && code[0x009b] == 0xfeu8 && code[0x009c] == 0x6fu8,
        code[0x009d] == 0x7cu8 && code[0x009e] == 0x31u8 && code[0x009f] == 0x20u8 && code[0x00a0] == 0xc5u8 && code[0x00a1] == 0xfdu8 && code[0x00a2] == 0x70u8 && code[0x00a3] == 0xf6u8 && code[0x00a4] == 0xd8u8,
        code[0x00a5] == 0xc5u8 && code[0x00a6] == 0xfdu8 && code[0x00a7] == 0x70u8 && code[0x00a8] == 0xffu8 && code[0x00a9] == 0xd8u8 && code[0x00aa] == 0xc5u8 && code[0x00ab] == 0xcdu8 && code[0x00ac] == 0x6cu8,
        code[0x00ad] == 0xc7u8 && code[0x00ae] == 0xc5u8 && code[0x00af] == 0xcdu8 && code[0x00b0] == 0x6du8 && code[0x00b1] == 0xcfu8 && code[0x00b2] == 0xc4u8 && code[0x00b3] == 0xc1u8 && code[0x00b4] == 0x7eu8,
        code[0x00b5] == 0x6fu8 && code[0x00b6] == 0x14u8 && code[0x00b7] == 0x3cu8,
        code[0x00ea] == 0xc4u8 && code[0x00eb] == 0xc1u8 && code[0x00ec] == 0x3du8 && code[0x00ed] == 0x6cu8 && code[0x00ee] == 0xf1u8 && code[0x00ef] == 0xc4u8 && code[0x00f0] == 0xc1u8 && code[0x00f1] == 0x3du8,
        code[0x00f2] == 0x6du8 && code[0x00f3] == 0xf9u8 && code[0x00f4] == 0xc5u8 && code[0x00f5] == 0xfdu8 && code[0x00f6] == 0x70u8 && code[0x00f7] == 0xf6u8 && code[0x00f8] == 0xd8u8 && code[0x00f9] == 0xc5u8,
        code[0x00fa] == 0xfdu8 && code[0x00fb] == 0x70u8 && code[0x00fc] == 0xffu8 && code[0x00fd] == 0xd8u8 && code[0x00fe] == 0xc5u8 && code[0x00ff] == 0xfeu8 && code[0x0100] == 0x7fu8 && code[0x0101] == 0x34u8,
        code[0x0102] == 0x31u8 && code[0x0103] == 0xc5u8 && code[0x0104] == 0xfeu8 && code[0x0105] == 0x7fu8 && code[0x0106] == 0x7cu8 && code[0x0107] == 0x31u8 && code[0x0108] == 0x20u8 && code[0x0109] == 0x48u8,
        code[0x010a] == 0x83u8 && code[0x010b] == 0xc7u8 && code[0x010c] == 0x20u8 && code[0x010d] == 0x48u8 && code[0x010e] == 0x83u8 && code[0x010f] == 0xc6u8 && code[0x0110] == 0x40u8 && code[0x0111] == 0x48u8,
        code[0x0112] == 0x81u8 && code[0x0113] == 0xfeu8 && code[0x0114] == 0x00u8 && code[0x0115] == 0x02u8 && code[0x0116] == 0x00u8 && code[0x0117] == 0x00u8 && code[0x0118] == 0x0fu8 && code[0x0119] == 0x82u8,
        code[0x011a] == 0x77u8 && code[0x011b] == 0xffu8 && code[0x011c] == 0xffu8 && code[0x011d] == 0xffu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0095, 0x00b8) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc5u8, 0xfdu8, 0x70u8, 0xf6u8, 0xd8u8, 0xc5u8, 0xfdu8, 0x70u8, 0xffu8, 0xd8u8, 0xc5u8, 0xcdu8, 0x6cu8, 0xc7u8, 0xc5u8, 0xcdu8, 0x6du8, 0xcfu8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x3cu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x00ea, 0x011e) =~= seq![0xc4u8, 0xc1u8, 0x3du8, 0x6cu8, 0xf1u8, 0xc4u8, 0xc1u8, 0x3du8, 0x6du8, 0xf9u8, 0xc5u8, 0xfdu8, 0x70u8, 0xf6u8, 0xd8u8, 0xc5u8, 0xfdu8, 0x70u8, 0xffu8, 0xd8u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x0fu8, 0x82u8, 0x77u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l5_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0124] == 0xc5u8 && code[0x0125] == 0xfeu8 && code[0x0126] == 0x6fu8 && code[0x0127] == 0x34u8 && code[0x0128] == 0x31u8 && code[0x0129] == 0xc5u8 && code[0x012a] == 0xfeu8 && code[0x012b] == 0x6fu8,
        code[0x012c] == 0x7cu8 && code[0x012d] == 0x31u8 && code[0x012e] == 0x20u8 && code[0x012f] == 0xc5u8 && code[0x0130] == 0xcdu8 && code[0x0131] == 0x6cu8 && code[0x0132] == 0xc7u8 && code[0x0133] == 0xc5u8,
        code[0x0134] == 0xcdu8 && code[0x0135] == 0x6du8 && code[0x0136] == 0xcfu8 && code[0x0137] == 0xc4u8 && code[0x0138] == 0xc1u8 && code[0x0139] == 0x7eu8 && code[0x013a] == 0x6fu8 && code[0x013b] == 0x14u8,
        code[0x013c] == 0x39u8,
        code[0x016f] == 0xc4u8 && code[0x0170] == 0xc1u8 && code[0x0171] == 0x3du8 && code[0x0172] == 0x6cu8 && code[0x0173] == 0xf1u8 && code[0x0174] == 0xc4u8 && code[0x0175] == 0xc1u8 && code[0x0176] == 0x3du8,
        code[0x0177] == 0x6du8 && code[0x0178] == 0xf9u8 && code[0x0179] == 0xc5u8 && code[0x017a] == 0xfeu8 && code[0x017b] == 0x7fu8 && code[0x017c] == 0x34u8 && code[0x017d] == 0x31u8 && code[0x017e] == 0xc5u8,
        code[0x017f] == 0xfeu8 && code[0x0180] == 0x7fu8 && code[0x0181] == 0x7cu8 && code[0x0182] == 0x31u8 && code[0x0183] == 0x20u8 && code[0x0184] == 0x48u8 && code[0x0185] == 0x83u8 && code[0x0186] == 0xc7u8,
        code[0x0187] == 0x20u8 && code[0x0188] == 0x48u8 && code[0x0189] == 0x83u8 && code[0x018a] == 0xc6u8 && code[0x018b] == 0x40u8 && code[0x018c] == 0x48u8 && code[0x018d] == 0x81u8 && code[0x018e] == 0xfeu8,
        code[0x018f] == 0x00u8 && code[0x0190] == 0x02u8 && code[0x0191] == 0x00u8 && code[0x0192] == 0x00u8 && code[0x0193] == 0x72u8 && code[0x0194] == 0x8fu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0124, 0x013d) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc5u8, 0xcdu8, 0x6cu8, 0xc7u8, 0xc5u8, 0xcdu8, 0x6du8, 0xcfu8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x39u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x016f, 0x0195) =~= seq![0xc4u8, 0xc1u8, 0x3du8, 0x6cu8, 0xf1u8, 0xc4u8, 0xc1u8, 0x3du8, 0x6du8, 0xf9u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x72u8, 0x8fu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l4_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x019b] == 0xc5u8 && code[0x019c] == 0xfeu8 && code[0x019d] == 0x6fu8 && code[0x019e] == 0x34u8 && code[0x019f] == 0x31u8 && code[0x01a0] == 0xc5u8 && code[0x01a1] == 0xfeu8 && code[0x01a2] == 0x6fu8,
        code[0x01a3] == 0x7cu8 && code[0x01a4] == 0x31u8 && code[0x01a5] == 0x20u8 && code[0x01a6] == 0xc4u8 && code[0x01a7] == 0xe3u8 && code[0x01a8] == 0x4du8 && code[0x01a9] == 0x46u8 && code[0x01aa] == 0xc7u8,
        code[0x01ab] == 0x20u8 && code[0x01ac] == 0xc4u8 && code[0x01ad] == 0xe3u8 && code[0x01ae] == 0x4du8 && code[0x01af] == 0x46u8 && code[0x01b0] == 0xcfu8 && code[0x01b1] == 0x31u8 && code[0x01b2] == 0xc4u8,
        code[0x01b3] == 0xc1u8 && code[0x01b4] == 0x7eu8 && code[0x01b5] == 0x6fu8 && code[0x01b6] == 0x14u8 && code[0x01b7] == 0x38u8,
        code[0x01ea] == 0xc4u8 && code[0x01eb] == 0xc3u8 && code[0x01ec] == 0x3du8 && code[0x01ed] == 0x46u8 && code[0x01ee] == 0xf1u8 && code[0x01ef] == 0x20u8 && code[0x01f0] == 0xc4u8 && code[0x01f1] == 0xc3u8,
        code[0x01f2] == 0x3du8 && code[0x01f3] == 0x46u8 && code[0x01f4] == 0xf9u8 && code[0x01f5] == 0x31u8 && code[0x01f6] == 0xc5u8 && code[0x01f7] == 0xfeu8 && code[0x01f8] == 0x7fu8 && code[0x01f9] == 0x34u8,
        code[0x01fa] == 0x31u8 && code[0x01fb] == 0xc5u8 && code[0x01fc] == 0xfeu8 && code[0x01fd] == 0x7fu8 && code[0x01fe] == 0x7cu8 && code[0x01ff] == 0x31u8 && code[0x0200] == 0x20u8 && code[0x0201] == 0x48u8,
        code[0x0202] == 0x83u8 && code[0x0203] == 0xc7u8 && code[0x0204] == 0x20u8 && code[0x0205] == 0x48u8 && code[0x0206] == 0x83u8 && code[0x0207] == 0xc6u8 && code[0x0208] == 0x40u8 && code[0x0209] == 0x48u8,
        code[0x020a] == 0x81u8 && code[0x020b] == 0xfeu8 && code[0x020c] == 0x00u8 && code[0x020d] == 0x02u8 && code[0x020e] == 0x00u8 && code[0x020f] == 0x00u8 && code[0x0210] == 0x72u8 && code[0x0211] == 0x89u8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x019b, 0x01b8) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc4u8, 0xe3u8, 0x4du8, 0x46u8, 0xc7u8, 0x20u8, 0xc4u8, 0xe3u8, 0x4du8, 0x46u8, 0xcfu8, 0x31u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x38u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x01ea, 0x0212) =~= seq![0xc4u8, 0xc3u8, 0x3du8, 0x46u8, 0xf1u8, 0x20u8, 0xc4u8, 0xc3u8, 0x3du8, 0x46u8, 0xf9u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x72u8, 0x89u8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l3_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0215] == 0x48u8 && code[0x0216] == 0xc7u8 && code[0x0217] == 0xc0u8 && code[0x0218] == 0x0fu8 && code[0x0219] == 0x00u8 && code[0x021a] == 0x00u8 && code[0x021b] == 0x00u8 && code[0x021c] == 0x48u8,
        code[0x021d] == 0x29u8 && code[0x021e] == 0xf8u8 && code[0x021f] == 0xc4u8 && code[0x0220] == 0xe2u8 && code[0x0221] == 0x7du8 && code[0x0222] == 0x79u8 && code[0x0223] == 0x14u8 && code[0x0224] == 0x42u8,
        code[0x0225] == 0x48u8 && code[0x0226] == 0x89u8 && code[0x0227] == 0xf8u8 && code[0x0228] == 0x48u8 && code[0x0229] == 0xc1u8 && code[0x022a] == 0xe0u8 && code[0x022b] == 0x06u8 && code[0x022c] == 0x48u8,
        code[0x022d] == 0x01u8 && code[0x022e] == 0xc8u8 && code[0x022f] == 0xc5u8 && code[0x0230] == 0xfeu8 && code[0x0231] == 0x6fu8 && code[0x0232] == 0x00u8 && code[0x0233] == 0xc5u8 && code[0x0234] == 0xfeu8,
        code[0x0235] == 0x6fu8 && code[0x0236] == 0x48u8 && code[0x0237] == 0x20u8,
        code[0x026a] == 0xc5u8 && code[0x026b] == 0x7eu8 && code[0x026c] == 0x7fu8 && code[0x026d] == 0x00u8 && code[0x026e] == 0xc5u8 && code[0x026f] == 0x7eu8 && code[0x0270] == 0x7fu8 && code[0x0271] == 0x48u8,
        code[0x0272] == 0x20u8 && code[0x0273] == 0x48u8 && code[0x0274] == 0xffu8 && code[0x0275] == 0xc7u8 && code[0x0276] == 0x48u8 && code[0x0277] == 0x83u8 && code[0x0278] == 0xffu8 && code[0x0279] == 0x08u8,
        code[0x027a] == 0x72u8 && code[0x027b] == 0x99u8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0215, 0x0238) =~= seq![0x48u8, 0xc7u8, 0xc0u8, 0x0fu8, 0x00u8, 0x00u8, 0x00u8, 0x48u8, 0x29u8, 0xf8u8, 0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x14u8, 0x42u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x06u8, 0x48u8, 0x01u8, 0xc8u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x00u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x48u8, 0x20u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x026a, 0x027c) =~= seq![0xc5u8, 0x7eu8, 0x7fu8, 0x00u8, 0xc5u8, 0x7eu8, 0x7fu8, 0x48u8, 0x20u8, 0x48u8, 0xffu8, 0xc7u8, 0x48u8, 0x83u8, 0xffu8, 0x08u8, 0x72u8, 0x99u8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l2_inner_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x029c] == 0xc5u8 && code[0x029d] == 0xfeu8 && code[0x029e] == 0x6fu8 && code[0x029f] == 0x04u8 && code[0x02a0] == 0x30u8 && code[0x02a1] == 0xc5u8 && code[0x02a2] == 0xfeu8 && code[0x02a3] == 0x6fu8,
        code[0x02a4] == 0x4cu8 && code[0x02a5] == 0x30u8 && code[0x02a6] == 0x40u8,
        code[0x02d9] == 0xc5u8 && code[0x02da] == 0x7eu8 && code[0x02db] == 0x7fu8 && code[0x02dc] == 0x04u8 && code[0x02dd] == 0x30u8 && code[0x02de] == 0xc5u8 && code[0x02df] == 0x7eu8 && code[0x02e0] == 0x7fu8,
        code[0x02e1] == 0x4cu8 && code[0x02e2] == 0x30u8 && code[0x02e3] == 0x40u8 && code[0x02e4] == 0x48u8 && code[0x02e5] == 0x83u8 && code[0x02e6] == 0xc6u8 && code[0x02e7] == 0x20u8 && code[0x02e8] == 0x48u8,
        code[0x02e9] == 0x83u8 && code[0x02ea] == 0xfeu8 && code[0x02eb] == 0x40u8 && code[0x02ec] == 0x72u8 && code[0x02ed] == 0xaeu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x029c, 0x02a7) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x30u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x4cu8, 0x30u8, 0x40u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x02d9, 0x02ee) =~= seq![0xc5u8, 0x7eu8, 0x7fu8, 0x04u8, 0x30u8, 0xc5u8, 0x7eu8, 0x7fu8, 0x4cu8, 0x30u8, 0x40u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x83u8, 0xfeu8, 0x40u8, 0x72u8, 0xaeu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l2_outer_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x027f] == 0x48u8 && code[0x0280] == 0xc7u8 && code[0x0281] == 0xc0u8 && code[0x0282] == 0x07u8 && code[0x0283] == 0x00u8 && code[0x0284] == 0x00u8 && code[0x0285] == 0x00u8 && code[0x0286] == 0x48u8,
        code[0x0287] == 0x29u8 && code[0x0288] == 0xf8u8 && code[0x0289] == 0xc4u8 && code[0x028a] == 0xe2u8 && code[0x028b] == 0x7du8 && code[0x028c] == 0x79u8 && code[0x028d] == 0x14u8 && code[0x028e] == 0x42u8,
        code[0x028f] == 0x48u8 && code[0x0290] == 0x89u8 && code[0x0291] == 0xf8u8 && code[0x0292] == 0x48u8 && code[0x0293] == 0xc1u8 && code[0x0294] == 0xe0u8 && code[0x0295] == 0x07u8 && code[0x0296] == 0x48u8,
        code[0x0297] == 0x01u8 && code[0x0298] == 0xc8u8 && code[0x0299] == 0x48u8 && code[0x029a] == 0x31u8 && code[0x029b] == 0xf6u8,
        code[0x02ee] == 0x48u8 && code[0x02ef] == 0xffu8 && code[0x02f0] == 0xc7u8 && code[0x02f1] == 0x48u8 && code[0x02f2] == 0x83u8 && code[0x02f3] == 0xffu8 && code[0x02f4] == 0x04u8 && code[0x02f5] == 0x72u8,
        code[0x02f6] == 0x88u8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x027f, 0x029c) =~= seq![0x48u8, 0xc7u8, 0xc0u8, 0x07u8, 0x00u8, 0x00u8, 0x00u8, 0x48u8, 0x29u8, 0xf8u8, 0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x14u8, 0x42u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x07u8, 0x48u8, 0x01u8, 0xc8u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x02ee, 0x02f7) =~= seq![0x48u8, 0xffu8, 0xc7u8, 0x48u8, 0x83u8, 0xffu8, 0x04u8, 0x72u8, 0x88u8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l1_inner_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0317] == 0xc5u8 && code[0x0318] == 0xfeu8 && code[0x0319] == 0x6fu8 && code[0x031a] == 0x04u8 && code[0x031b] == 0x30u8 && code[0x031c] == 0xc5u8 && code[0x031d] == 0xfeu8 && code[0x031e] == 0x6fu8,
        code[0x031f] == 0x8cu8 && code[0x0320] == 0x30u8 && code[0x0321] == 0x80u8 && code[0x0322] == 0x00u8 && code[0x0323] == 0x00u8 && code[0x0324] == 0x00u8,
        code[0x0357] == 0xc5u8 && code[0x0358] == 0x7eu8 && code[0x0359] == 0x7fu8 && code[0x035a] == 0x04u8 && code[0x035b] == 0x30u8 && code[0x035c] == 0xc5u8 && code[0x035d] == 0x7eu8 && code[0x035e] == 0x7fu8,
        code[0x035f] == 0x8cu8 && code[0x0360] == 0x30u8 && code[0x0361] == 0x80u8 && code[0x0362] == 0x00u8 && code[0x0363] == 0x00u8 && code[0x0364] == 0x00u8 && code[0x0365] == 0x48u8 && code[0x0366] == 0x83u8,
        code[0x0367] == 0xc6u8 && code[0x0368] == 0x20u8 && code[0x0369] == 0x48u8 && code[0x036a] == 0x81u8 && code[0x036b] == 0xfeu8 && code[0x036c] == 0x80u8 && code[0x036d] == 0x00u8 && code[0x036e] == 0x00u8,
        code[0x036f] == 0x00u8 && code[0x0370] == 0x72u8 && code[0x0371] == 0xa5u8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0317, 0x0325) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x30u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x8cu8, 0x30u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0357, 0x0372) =~= seq![0xc5u8, 0x7eu8, 0x7fu8, 0x04u8, 0x30u8, 0xc5u8, 0x7eu8, 0x7fu8, 0x8cu8, 0x30u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x81u8, 0xfeu8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0x72u8, 0xa5u8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l1_outer_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x02fa] == 0x48u8 && code[0x02fb] == 0xc7u8 && code[0x02fc] == 0xc0u8 && code[0x02fd] == 0x03u8 && code[0x02fe] == 0x00u8 && code[0x02ff] == 0x00u8 && code[0x0300] == 0x00u8 && code[0x0301] == 0x48u8,
        code[0x0302] == 0x29u8 && code[0x0303] == 0xf8u8 && code[0x0304] == 0xc4u8 && code[0x0305] == 0xe2u8 && code[0x0306] == 0x7du8 && code[0x0307] == 0x79u8 && code[0x0308] == 0x14u8 && code[0x0309] == 0x42u8,
        code[0x030a] == 0x48u8 && code[0x030b] == 0x89u8 && code[0x030c] == 0xf8u8 && code[0x030d] == 0x48u8 && code[0x030e] == 0xc1u8 && code[0x030f] == 0xe0u8 && code[0x0310] == 0x08u8 && code[0x0311] == 0x48u8,
        code[0x0312] == 0x01u8 && code[0x0313] == 0xc8u8 && code[0x0314] == 0x48u8 && code[0x0315] == 0x31u8 && code[0x0316] == 0xf6u8,
        code[0x0372] == 0x48u8 && code[0x0373] == 0xffu8 && code[0x0374] == 0xc7u8 && code[0x0375] == 0x48u8 && code[0x0376] == 0x83u8 && code[0x0377] == 0xffu8 && code[0x0378] == 0x02u8 && code[0x0379] == 0x0fu8,
        code[0x037a] == 0x82u8 && code[0x037b] == 0x7bu8 && code[0x037c] == 0xffu8 && code[0x037d] == 0xffu8 && code[0x037e] == 0xffu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x02fa, 0x0317) =~= seq![0x48u8, 0xc7u8, 0xc0u8, 0x03u8, 0x00u8, 0x00u8, 0x00u8, 0x48u8, 0x29u8, 0xf8u8, 0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x14u8, 0x42u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x08u8, 0x48u8, 0x01u8, 0xc8u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0372, 0x037f) =~= seq![0x48u8, 0xffu8, 0xc7u8, 0x48u8, 0x83u8, 0xffu8, 0x02u8, 0x0fu8, 0x82u8, 0x7bu8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l0_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0388] == 0xc5u8 && code[0x0389] == 0xfeu8 && code[0x038a] == 0x6fu8 && code[0x038b] == 0x04u8 && code[0x038c] == 0x31u8 && code[0x038d] == 0xc5u8 && code[0x038e] == 0xfeu8 && code[0x038f] == 0x6fu8,
        code[0x0390] == 0x8cu8 && code[0x0391] == 0x31u8 && code[0x0392] == 0x00u8 && code[0x0393] == 0x01u8 && code[0x0394] == 0x00u8 && code[0x0395] == 0x00u8 && code[0x0396] == 0xc5u8 && code[0x0397] == 0x7du8,
        code[0x0398] == 0xfdu8 && code[0x0399] == 0xc1u8 && code[0x039a] == 0xc5u8 && code[0x039b] == 0x75u8 && code[0x039c] == 0xf9u8 && code[0x039d] == 0xc8u8 && code[0x039e] == 0xc4u8 && code[0x039f] == 0xc1u8,
        code[0x03a0] == 0x3du8 && code[0x03a1] == 0xe5u8 && code[0x03a2] == 0xdeu8 && code[0x03a3] == 0xc5u8 && code[0x03a4] == 0x85u8 && code[0x03a5] == 0xfdu8 && code[0x03a6] == 0xdbu8 && code[0x03a7] == 0xc5u8,
        code[0x03a8] == 0xe5u8 && code[0x03a9] == 0x71u8 && code[0x03aa] == 0xe3u8 && code[0x03ab] == 0x0au8 && code[0x03ac] == 0xc5u8 && code[0x03ad] == 0x9du8 && code[0x03ae] == 0xd5u8 && code[0x03af] == 0xdbu8,
        code[0x03b0] == 0xc5u8 && code[0x03b1] == 0x3du8 && code[0x03b2] == 0xf9u8 && code[0x03b3] == 0xc3u8 && code[0x03b4] == 0xc4u8 && code[0x03b5] == 0xc1u8 && code[0x03b6] == 0x3du8 && code[0x03b7] == 0xd5u8,
        code[0x03b8] == 0xdfu8 && code[0x03b9] == 0xc4u8 && code[0x03ba] == 0xc1u8 && code[0x03bb] == 0x3du8 && code[0x03bc] == 0xe5u8 && code[0x03bd] == 0xe7u8 && code[0x03be] == 0xc5u8 && code[0x03bf] == 0x95u8,
        code[0x03c0] == 0xd5u8 && code[0x03c1] == 0xdbu8 && code[0x03c2] == 0xc5u8 && code[0x03c3] == 0x9du8 && code[0x03c4] == 0xe5u8 && code[0x03c5] == 0xdbu8 && code[0x03c6] == 0xc5u8 && code[0x03c7] == 0x5du8,
        code[0x03c8] == 0xf9u8 && code[0x03c9] == 0xc3u8 && code[0x03ca] == 0xc4u8 && code[0x03cb] == 0xc1u8 && code[0x03cc] == 0x65u8 && code[0x03cd] == 0x71u8 && code[0x03ce] == 0xe0u8 && code[0x03cf] == 0x0fu8,
        code[0x03d0] == 0xc5u8 && code[0x03d1] == 0x9du8 && code[0x03d2] == 0xdbu8 && code[0x03d3] == 0xdbu8 && code[0x03d4] == 0xc5u8 && code[0x03d5] == 0x3du8 && code[0x03d6] == 0xfdu8 && code[0x03d7] == 0xc3u8,
        code[0x03d8] == 0xc5u8 && code[0x03d9] == 0xb5u8 && code[0x03da] == 0xd5u8 && code[0x03db] == 0xdau8 && code[0x03dc] == 0xc5u8 && code[0x03dd] == 0xb5u8 && code[0x03de] == 0xe5u8 && code[0x03df] == 0xe2u8,
        code[0x03e0] == 0xc5u8 && code[0x03e1] == 0x95u8 && code[0x03e2] == 0xd5u8 && code[0x03e3] == 0xdbu8 && code[0x03e4] == 0xc5u8 && code[0x03e5] == 0x9du8 && code[0x03e6] == 0xe5u8 && code[0x03e7] == 0xdbu8,
        code[0x03e8] == 0xc5u8 && code[0x03e9] == 0x5du8 && code[0x03ea] == 0xf9u8 && code[0x03eb] == 0xcbu8 && code[0x03ec] == 0xc4u8 && code[0x03ed] == 0xc1u8 && code[0x03ee] == 0x35u8 && code[0x03ef] == 0xd5u8,
        code[0x03f0] == 0xdfu8 && code[0x03f1] == 0xc4u8 && code[0x03f2] == 0xc1u8 && code[0x03f3] == 0x35u8 && code[0x03f4] == 0xe5u8 && code[0x03f5] == 0xe7u8 && code[0x03f6] == 0xc5u8 && code[0x03f7] == 0x95u8,
        code[0x03f8] == 0xd5u8 && code[0x03f9] == 0xdbu8 && code[0x03fa] == 0xc5u8 && code[0x03fb] == 0x9du8 && code[0x03fc] == 0xe5u8 && code[0x03fd] == 0xdbu8 && code[0x03fe] == 0xc5u8 && code[0x03ff] == 0x5du8,
        code[0x0400] == 0xf9u8 && code[0x0401] == 0xcbu8 && code[0x0402] == 0xc4u8 && code[0x0403] == 0xc1u8 && code[0x0404] == 0x65u8 && code[0x0405] == 0x71u8 && code[0x0406] == 0xe1u8 && code[0x0407] == 0x0fu8,
        code[0x0408] == 0xc5u8 && code[0x0409] == 0x9du8 && code[0x040a] == 0xdbu8 && code[0x040b] == 0xdbu8 && code[0x040c] == 0xc5u8 && code[0x040d] == 0x35u8 && code[0x040e] == 0xfdu8 && code[0x040f] == 0xcbu8,
        code[0x0410] == 0xc5u8 && code[0x0411] == 0x7eu8 && code[0x0412] == 0x7fu8 && code[0x0413] == 0x04u8 && code[0x0414] == 0x31u8 && code[0x0415] == 0xc5u8 && code[0x0416] == 0x7eu8 && code[0x0417] == 0x7fu8,
        code[0x0418] == 0x8cu8 && code[0x0419] == 0x31u8 && code[0x041a] == 0x00u8 && code[0x041b] == 0x01u8 && code[0x041c] == 0x00u8 && code[0x041d] == 0x00u8 && code[0x041e] == 0x48u8 && code[0x041f] == 0x83u8,
        code[0x0420] == 0xc6u8 && code[0x0421] == 0x20u8 && code[0x0422] == 0x48u8 && code[0x0423] == 0x81u8 && code[0x0424] == 0xfeu8 && code[0x0425] == 0x00u8 && code[0x0426] == 0x01u8 && code[0x0427] == 0x00u8,
        code[0x0428] == 0x00u8 && code[0x0429] == 0x0fu8 && code[0x042a] == 0x82u8 && code[0x042b] == 0x59u8 && code[0x042c] == 0xffu8 && code[0x042d] == 0xffu8 && code[0x042e] == 0xffu8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0388, 0x042f) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x8cu8, 0x31u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0xc5u8, 0x7du8, 0xfdu8, 0xc1u8, 0xc5u8, 0x75u8, 0xf9u8, 0xc8u8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8, 0xc4u8, 0xc1u8, 0x3du8, 0xd5u8, 0xdfu8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xe7u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xc3u8, 0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe0u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0x3du8, 0xfdu8, 0xc3u8, 0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8, 0xc4u8, 0xc1u8, 0x35u8, 0xd5u8, 0xdfu8, 0xc4u8, 0xc1u8, 0x35u8, 0xe5u8, 0xe7u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8, 0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe1u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0x35u8, 0xfdu8, 0xcbu8, 0xc5u8, 0x7eu8, 0x7fu8, 0x04u8, 0x31u8, 0xc5u8, 0x7eu8, 0x7fu8, 0x8cu8, 0x31u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x0fu8, 0x82u8, 0x59u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_inv_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_inv_thm_code(code: Seq<u8>)
    requires code == spec_inv_code(),
    ensures
        code.len() == 1178,
        code[0x0000] == 0x53u8 && code[0x0001] == 0x57u8 && code[0x0002] == 0x56u8 && code[0x0003] == 0x41u8 && code[0x0004] == 0x54u8 && code[0x0005] == 0x41u8 && code[0x0006] == 0x55u8 && code[0x0007] == 0x48u8,
        code[0x0008] == 0x81u8 && code[0x0009] == 0xecu8 && code[0x000a] == 0xa0u8 && code[0x000b] == 0x00u8 && code[0x000c] == 0x00u8 && code[0x000d] == 0x00u8 && code[0x000e] == 0x4cu8 && code[0x000f] == 0x8bu8,
        code[0x0010] == 0xa4u8 && code[0x0011] == 0x24u8 && code[0x0012] == 0xf0u8 && code[0x0013] == 0x00u8 && code[0x0014] == 0x00u8 && code[0x0015] == 0x00u8 && code[0x0016] == 0xc5u8 && code[0x0017] == 0xfau8,
        code[0x0018] == 0x7fu8 && code[0x0019] == 0x34u8 && code[0x001a] == 0x24u8 && code[0x001b] == 0xc5u8 && code[0x001c] == 0xfau8 && code[0x001d] == 0x7fu8 && code[0x001e] == 0x7cu8 && code[0x001f] == 0x24u8,
        code[0x0020] == 0x10u8 && code[0x0021] == 0xc5u8 && code[0x0022] == 0x7au8 && code[0x0023] == 0x7fu8 && code[0x0024] == 0x44u8 && code[0x0025] == 0x24u8 && code[0x0026] == 0x20u8 && code[0x0027] == 0xc5u8,
        code[0x0028] == 0x7au8 && code[0x0029] == 0x7fu8 && code[0x002a] == 0x4cu8 && code[0x002b] == 0x24u8 && code[0x002c] == 0x30u8 && code[0x002d] == 0xc5u8 && code[0x002e] == 0x7au8 && code[0x002f] == 0x7fu8,
        code[0x0030] == 0x54u8 && code[0x0031] == 0x24u8 && code[0x0032] == 0x40u8 && code[0x0033] == 0xc5u8 && code[0x0034] == 0x7au8 && code[0x0035] == 0x7fu8 && code[0x0036] == 0x5cu8 && code[0x0037] == 0x24u8,
        code[0x0038] == 0x50u8 && code[0x0039] == 0xc5u8 && code[0x003a] == 0x7au8 && code[0x003b] == 0x7fu8 && code[0x003c] == 0x64u8 && code[0x003d] == 0x24u8 && code[0x003e] == 0x60u8 && code[0x003f] == 0xc5u8,
        code[0x0040] == 0x7au8 && code[0x0041] == 0x7fu8 && code[0x0042] == 0x6cu8 && code[0x0043] == 0x24u8 && code[0x0044] == 0x70u8 && code[0x0045] == 0xc5u8 && code[0x0046] == 0x7au8 && code[0x0047] == 0x7fu8,
        code[0x0048] == 0xb4u8 && code[0x0049] == 0x24u8 && code[0x004a] == 0x80u8 && code[0x004b] == 0x00u8 && code[0x004c] == 0x00u8 && code[0x004d] == 0x00u8 && code[0x004e] == 0xc5u8 && code[0x004f] == 0x7au8,
        code[0x0050] == 0x7fu8 && code[0x0051] == 0xbcu8 && code[0x0052] == 0x24u8 && code[0x0053] == 0x90u8 && code[0x0054] == 0x00u8 && code[0x0055] == 0x00u8 && code[0x0056] == 0x00u8 && code[0x0057] == 0xb8u8,
        code[0x0058] == 0x01u8 && code[0x0059] == 0x0du8 && code[0x005a] == 0x00u8 && code[0x005b] == 0x00u8 && code[0x005c] == 0xc5u8 && code[0x005d] == 0x79u8 && code[0x005e] == 0x6eu8 && code[0x005f] == 0xe0u8,
        code[0x0060] == 0xc4u8 && code[0x0061] == 0x42u8 && code[0x0062] == 0x7du8 && code[0x0063] == 0x79u8 && code[0x0064] == 0xe4u8 && code[0x0065] == 0xb8u8 && code[0x0066] == 0x01u8 && code[0x0067] == 0xf3u8,
        code[0x0068] == 0x00u8 && code[0x0069] == 0x00u8 && code[0x006a] == 0xc5u8 && code[0x006b] == 0x79u8 && code[0x006c] == 0x6eu8 && code[0x006d] == 0xe8u8 && code[0x006e] == 0xc4u8 && code[0x006f] == 0x42u8,
        code[0x0070] == 0x7du8 && code[0x0071] == 0x79u8 && code[0x0072] == 0xedu8 && code[0x0073] == 0xb8u8 && code[0x0074] == 0xbfu8 && code[0x0075] == 0x4eu8 && code[0x0076] == 0x00u8 && code[0x0077] == 0x00u8,
        code[0x0078] == 0xc5u8 && code[0x0079] == 0x79u8 && code[0x007a] == 0x6eu8 && code[0x007b] == 0xf0u8 && code[0x007c] == 0xc4u8 && code[0x007d] == 0x42u8 && code[0x007e] == 0x7du8 && code[0x007f] == 0x79u8,
        code[0x0080] == 0xf6u8 && code[0x0081] == 0xb8u8 && code[0x0082] == 0x00u8 && code[0x0083] == 0x02u8 && code[0x0084] == 0x00u8 && code[0x0085] == 0x00u8 && code[0x0086] == 0xc5u8 && code[0x0087] == 0x79u8,
        code[0x0088] == 0x6eu8 && code[0x0089] == 0xf8u8 && code[0x008a] == 0xc4u8 && code[0x008b] == 0x42u8 && code[0x008c] == 0x7du8 && code[0x008d] == 0x79u8 && code[0x008e] == 0xffu8 && code[0x008f] == 0x48u8,
        code[0x0090] == 0x31u8 && code[0x0091] == 0xf6u8 && code[0x0092] == 0x48u8 && code[0x0093] == 0x31u8 && code[0x0094] == 0xffu8,
        code[0x011e] == 0x48u8 && code[0x011f] == 0x31u8 && code[0x0120] == 0xf6u8 && code[0x0121] == 0x48u8 && code[0x0122] == 0x31u8 && code[0x0123] == 0xffu8,
        code[0x0195] == 0x48u8 && code[0x0196] == 0x31u8 && code[0x0197] == 0xf6u8 && code[0x0198] == 0x48u8 && code[0x0199] == 0x31u8 && code[0x019a] == 0xffu8,
        code[0x0212] == 0x48u8 && code[0x0213] == 0x31u8 && code[0x0214] == 0xffu8,
        code[0x027c] == 0x48u8 && code[0x027d] == 0x31u8 && code[0x027e] == 0xffu8,
        code[0x02f7] == 0x48u8 && code[0x02f8] == 0x31u8 && code[0x02f9] == 0xffu8,
        code[0x037f] == 0xc4u8 && code[0x0380] == 0xe2u8 && code[0x0381] == 0x7du8 && code[0x0382] == 0x79u8 && code[0x0383] == 0x52u8 && code[0x0384] == 0x02u8 && code[0x0385] == 0x48u8 && code[0x0386] == 0x31u8,
        code[0x0387] == 0xf6u8,
        code[0x042f] == 0xc5u8 && code[0x0430] == 0xfau8 && code[0x0431] == 0x6fu8 && code[0x0432] == 0x34u8 && code[0x0433] == 0x24u8 && code[0x0434] == 0xc5u8 && code[0x0435] == 0xfau8 && code[0x0436] == 0x6fu8,
        code[0x0437] == 0x7cu8 && code[0x0438] == 0x24u8 && code[0x0439] == 0x10u8 && code[0x043a] == 0xc5u8 && code[0x043b] == 0x7au8 && code[0x043c] == 0x6fu8 && code[0x043d] == 0x44u8 && code[0x043e] == 0x24u8,
        code[0x043f] == 0x20u8 && code[0x0440] == 0xc5u8 && code[0x0441] == 0x7au8 && code[0x0442] == 0x6fu8 && code[0x0443] == 0x4cu8 && code[0x0444] == 0x24u8 && code[0x0445] == 0x30u8 && code[0x0446] == 0xc5u8,
        code[0x0447] == 0x7au8 && code[0x0448] == 0x6fu8 && code[0x0449] == 0x54u8 && code[0x044a] == 0x24u8 && code[0x044b] == 0x40u8 && code[0x044c] == 0xc5u8 && code[0x044d] == 0x7au8 && code[0x044e] == 0x6fu8,
        code[0x044f] == 0x5cu8 && code[0x0450] == 0x24u8 && code[0x0451] == 0x50u8 && code[0x0452] == 0xc5u8 && code[0x0453] == 0x7au8 && code[0x0454] == 0x6fu8 && code[0x0455] == 0x64u8 && code[0x0456] == 0x24u8,
        code[0x0457] == 0x60u8 && code[0x0458] == 0xc5u8 && code[0x0459] == 0x7au8 && code[0x045a] == 0x6fu8 && code[0x045b] == 0x6cu8 && code[0x045c] == 0x24u8 && code[0x045d] == 0x70u8 && code[0x045e] == 0xc5u8,
        code[0x045f] == 0x7au8 && code[0x0460] == 0x6fu8 && code[0x0461] == 0xb4u8 && code[0x0462] == 0x24u8 && code[0x0463] == 0x80u8 && code[0x0464] == 0x00u8 && code[0x0465] == 0x00u8 && code[0x0466] == 0x00u8,
        code[0x0467] == 0xc5u8 && code[0x0468] == 0x7au8 && code[0x0469] == 0x6fu8 && code[0x046a] == 0xbcu8 && code[0x046b] == 0x24u8 && code[0x046c] == 0x90u8 && code[0x046d] == 0x00u8 && code[0x046e] == 0x00u8,
        code[0x046f] == 0x00u8 && code[0x0470] == 0xc5u8 && code[0x0471] == 0xf9u8 && code[0x0472] == 0xefu8 && code[0x0473] == 0xc0u8 && code[0x0474] == 0xc5u8 && code[0x0475] == 0xf1u8 && code[0x0476] == 0xefu8,
        code[0x0477] == 0xc9u8 && code[0x0478] == 0xc5u8 && code[0x0479] == 0xe9u8 && code[0x047a] == 0xefu8 && code[0x047b] == 0xd2u8 && code[0x047c] == 0xc5u8 && code[0x047d] == 0xe1u8 && code[0x047e] == 0xefu8,
        code[0x047f] == 0xdbu8 && code[0x0480] == 0xc5u8 && code[0x0481] == 0xd9u8 && code[0x0482] == 0xefu8 && code[0x0483] == 0xe4u8 && code[0x0484] == 0xc5u8 && code[0x0485] == 0xd1u8 && code[0x0486] == 0xefu8,
        code[0x0487] == 0xedu8 && code[0x0488] == 0xc5u8 && code[0x0489] == 0xf8u8 && code[0x048a] == 0x77u8 && code[0x048b] == 0x48u8 && code[0x048c] == 0x81u8 && code[0x048d] == 0xc4u8 && code[0x048e] == 0xa0u8,
        code[0x048f] == 0x00u8 && code[0x0490] == 0x00u8 && code[0x0491] == 0x00u8 && code[0x0492] == 0x41u8 && code[0x0493] == 0x5du8 && code[0x0494] == 0x41u8 && code[0x0495] == 0x5cu8 && code[0x0496] == 0x5eu8,
        code[0x0497] == 0x5fu8 && code[0x0498] == 0x5bu8 && code[0x0499] == 0xc3u8,
{
    assert(code.len() == 1178) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0000, 0x0095) =~= seq![0x53u8, 0x57u8, 0x56u8, 0x41u8, 0x54u8, 0x41u8, 0x55u8, 0x48u8, 0x81u8, 0xecu8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0x4cu8, 0x8bu8, 0xa4u8, 0x24u8, 0xf0u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8, 0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8, 0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8, 0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8, 0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8, 0xb8u8, 0x01u8, 0x0du8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xe4u8, 0xb8u8, 0x01u8, 0xf3u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xedu8, 0xb8u8, 0xbfu8, 0x4eu8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xf6u8, 0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xffu8, 0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x011e, 0x0124) =~= seq![0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0195, 0x019b) =~= seq![0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x0212, 0x0215) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x027c, 0x027f) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x02f7, 0x02fa) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x037f, 0x0388) =~= seq![0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x52u8, 0x02u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_inv_code); };
    assert(code.subrange(0x042f, 0x049a) =~= seq![0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8, 0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8, 0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8, 0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8, 0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0xf9u8, 0xefu8, 0xc0u8, 0xc5u8, 0xf1u8, 0xefu8, 0xc9u8, 0xc5u8, 0xe9u8, 0xefu8, 0xd2u8, 0xc5u8, 0xe1u8, 0xefu8, 0xdbu8, 0xc5u8, 0xd9u8, 0xefu8, 0xe4u8, 0xc5u8, 0xd1u8, 0xefu8, 0xedu8, 0xc5u8, 0xf8u8, 0x77u8, 0x48u8, 0x81u8, 0xc4u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0x41u8, 0x5du8, 0x41u8, 0x5cu8, 0x5eu8, 0x5fu8, 0x5bu8, 0xc3u8]) by { reveal(spec_inv_code); };
}

// Shared 12-Instruction INTT Butterfly Core (50 bytes, identical in L6..L1)
// ============================================================================

/// Executes `vpaddw ymm8, ymm0, ymm1; vpsubw ymm9, ymm1, ymm0; barrett(ymm8); mont(ymm9, ymm2)`.
#[verifier::spinoff_prover]
proof fn lemma_step_invntt_bfly_ymm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState, off: nat,
) -> (s_end: SpecConcreteState)
    requires
        code == spec_inv_code(),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        off + 50 <= 1178, idx + 12 <= exts.len(),
        s0.regs.len() == 128, spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        off == 0x00b8 || off == 0x013d || off == 0x01b8 || off == 0x0238 || off == 0x02a7 || off == 0x0325,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s_end),
        s_end.regs == s0.regs, s_end.mem == s0.mem, s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end), s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 50) as u64),
        spec_mlkem_const_ymms(s_end),
        forall|r: u8| r < 16u8 && r != 8u8 && r != 9u8 && r != 3u8 && r != 4u8
            ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k))),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k)),
{
    lemma_inv_bfly_code(code);
    let y0 = spec_read_ymm_concrete(s0.ymm, 0u8);
    let y1 = spec_read_ymm_concrete(s0.ymm, 1u8);
    let y2 = spec_read_ymm_concrete(s0.ymm, 2u8);
    assert(code.subrange(0x00b8, 0x00ea) =~= seq![
        0xc5u8, 0x7du8, 0xfdu8, 0xc1u8,
        0xc5u8, 0x75u8, 0xf9u8, 0xc8u8,
        0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8,
        0xc5u8, 0x85u8, 0xfdu8, 0xdbu8,
        0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8,
        0xc5u8, 0x9du8, 0xd5u8, 0xdbu8,
        0xc5u8, 0x3du8, 0xf9u8, 0xc3u8,
        0xc5u8, 0xb5u8, 0xd5u8, 0xdau8,
        0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8,
        0xc5u8, 0x95u8, 0xd5u8, 0xdbu8,
        0xc5u8, 0x9du8, 0xe5u8, 0xdbu8,
        0xc5u8, 0x5du8, 0xf9u8, 0xcbu8,
    ]);
    assert(forall|j: int| 0 <= j < 50 ==> #[trigger] code[off as int + j] == code[0x00b8 + j]);
    assert(code.subrange((off + 8) as int, (off + 30) as int) =~= seq![
        0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8,
    ]);
    assert(code.subrange((off + 30) as int, (off + 50) as int) =~= seq![
        0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8,
    ]);
    assert(0x7du8 == (0x00u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x75u8 == (0x00u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, (off + 0) as int, s0.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 8u8, 0u8, 1u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s0, 4usize, SimdAluOp::Vpaddw, true, 8u8, 0u8, 1u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_bin_rr(code, (off + 4) as int, s1.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 9u8, 1u8, 0u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpsubw, true, 9u8, 1u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let s7 = lemma_step_barrett_ymm8(code, code_base, exts, idx + 2, s2, off + 8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s7, 2, 5);
    let s12 = lemma_step_mont_mul_ymm9_src2(code, code_base, exts, idx + 7, s7, off + 30);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s12, 7, 5);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 8u8), k)
        == spec_barrett_i16(spec_ymm_i16(y0, k).wrapping_add(spec_ymm_i16(y1, k))) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, y0, y1, k);
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s12.ymm, 9u8), k)
        == spec_mont_i16(spec_ymm_i16(y1, k).wrapping_sub(spec_ymm_i16(y0, k)), spec_ymm_i16(y2, k)) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, y1, y0, k);
    }
    s12
}

// ============================================================================
// Layers 6..0
// ============================================================================

/// Layer 6 helper (steps 0..7): load `f[ea0..ea0+64]`, unshuffle into `ymm0`/`ymm1`, load twiddles `ymm2`.
spec fn spec_inv_gprs_eq(a: SpecConcreteState, b: SpecConcreteState) -> bool {
    spec_reg64(b, REG_RBP) == spec_reg64(a, REG_RBP)
        && spec_reg64(b, REG_RBX) == spec_reg64(a, REG_RBX)
        && spec_reg64(b, REG_R14) == spec_reg64(a, REG_R14)
        && spec_reg64(b, REG_R15) == spec_reg64(a, REG_R15)
}

proof fn lemma_inv_restore_saved_mem(s0: SpecConcreteState, s29: SpecConcreteState, s_l0: SpecConcreteState, rsp0: u64, f_ptr: u64)
    requires
        (rsp0 as nat) >= 200,
        (rsp0 as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(f_ptr, 512, rsp0.wrapping_sub(200u64), 200),
        spec_ranges_disjoint(f_ptr, 512, rsp0, 8),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp0.wrapping_sub(200u64), 200),
        spec_mem_eq_outside(s29.mem, s_l0.mem, f_ptr, 512),
        spec_read_u64_mem(s0.mem, rsp0) == spec_read_u64_mem(s0.mem, rsp0),
        spec_read_u64_mem(s29.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s29.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s29.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s29.mem, (rsp0 - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s29.mem, (rsp0 - 40) as u64) == spec_reg64(s0, REG_R13),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s29.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
    ensures
        spec_read_u64_mem(s_l0.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_l0.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_l0.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_l0.mem, (rsp0 - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_l0.mem, (rsp0 - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_l0.mem, rsp0) == spec_read_u64_mem(s0.mem, rsp0),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_l0.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
        forall|a: u64|
            !((rsp0.wrapping_sub(200u64) as nat) <= (a as nat) && (a as nat) < (rsp0.wrapping_sub(200u64) as nat) + 200)
            && !((f_ptr as nat) <= (a as nat) && (a as nat) < (f_ptr as nat) + 512)
                ==> #[trigger] s_l0.mem[a] == s0.mem[a],
{
    assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 implies #[trigger] s_l0.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k] by {
        let a = ((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64;
        assert(s_l0.mem[a] == s29.mem[a]);
    };
    assert forall|a: u64|
        !((rsp0.wrapping_sub(200u64) as nat) <= (a as nat) && (a as nat) < (rsp0.wrapping_sub(200u64) as nat) + 200)
        && !((f_ptr as nat) <= (a as nat) && (a as nat) < (f_ptr as nat) + 512)
            implies #[trigger] s_l0.mem[a] == s0.mem[a] by {
        assert(s_l0.mem[a] == s29.mem[a] && s29.mem[a] == s0.mem[a]);
    };
}

proof fn lemma_mem_i16_eq_outside_inv(m1: Map<u64, u8>, m2: Map<u64, u8>, base: u64, len: nat, ptr: u64, idx: int)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        0 <= idx,
        (ptr as nat) + ((idx as nat) + 1) * 2 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(((ptr as int) + idx * 2) as u64, 2, base, len),
    ensures
        spec_mem_i16(m2, ptr, idx) == spec_mem_i16(m1, ptr, idx),
{
    let a = ((ptr as int) + idx * 2) as u64;
    assert(m2[a] == m1[a] && m2[(a + 1) as u64] == m1[(a + 1) as u64]);
}

proof fn lemma_mem_i16_table_eq_outside(m1: Map<u64, u8>, m2: Map<u64, u8>, base: u64, len: nat, ptr: u64, tbl: Seq<i16>)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        tbl.len() == 128,
        (ptr as nat) + 256 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(ptr, 256, base, len),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(m1, ptr, k) == tbl[k],
    ensures
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(m2, ptr, k) == tbl[k],
{
    assert forall|k: int| 0 <= k < 128 implies #[trigger] spec_mem_i16(m2, ptr, k) == tbl[k] by {
        lemma_mem_i16_eq_outside_inv(m1, m2, base, len, ptr, k);
    };
}

proof fn lemma_mem_eq_outside_trans(m1: Map<u64, u8>, m2: Map<u64, u8>, m3: Map<u64, u8>, base: u64, len: nat)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        spec_mem_eq_outside(m2, m3, base, len),
    ensures
        spec_mem_eq_outside(m1, m3, base, len),
{
    assert forall|a: u64| !((base as nat) <= (a as nat) && (a as nat) < (base as nat) + len)
        implies #[trigger] m3[a] == m1[a] by {
        assert(m3[a] == m2[a] && m2[a] == m1[a]);
    };
}

proof fn lemma_l6_gather_lane(a: Seq<u8>, b: Seq<u8>, k: int)
    requires a.len() == 32, b.len() == 32, 0 <= k < 16,
    ensures ({
        let sa = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0xd8u8);
        let sb = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, b, 0xd8u8);
        let lo = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, sa, sb);
        let hi = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, sa, sb);
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        spec_ymm_i16(lo, k) == (if p < 16 { spec_ymm_i16(a, p) } else { spec_ymm_i16(b, p - 16) })
        && spec_ymm_i16(hi, k) == (if p + 2 < 16 { spec_ymm_i16(a, p + 2) } else { spec_ymm_i16(b, p + 2 - 16) })
    }),
{
    let sa = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0xd8u8);
    let sb = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, b, 0xd8u8);
    lemma_vpunpckqdq_i16_inv(false, sa, sb, k);
    lemma_vpunpckqdq_i16_inv(true, sa, sb, k);
    let src_lo = if k < 4 { k } else if k < 8 { k - 4 } else if k < 12 { k } else { k - 4 };
    let src_hi = if k < 4 { k + 4 } else if k < 8 { k } else if k < 12 { k + 4 } else { k };
    lemma_vpshufd_d8_i16_inv(a, src_lo);
    lemma_vpshufd_d8_i16_inv(b, src_lo);
    lemma_vpshufd_d8_i16_inv(a, src_hi);
    lemma_vpshufd_d8_i16_inv(b, src_hi);
}

proof fn lemma_l6_scatter_lane(lo: Seq<u8>, hi: Seq<u8>, k: int)
    requires lo.len() == 32, hi.len() == 32, 0 <= k < 16,
    ensures ({
        let u0 = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, lo, hi);
        let u1 = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, lo, hi);
        let r0 = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, u0, 0xd8u8);
        let r1 = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, u1, 0xd8u8);
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        (if p < 16 { spec_ymm_i16(r0, p) } else { spec_ymm_i16(r1, p - 16) }) == spec_ymm_i16(lo, k)
        && (if p + 2 < 16 { spec_ymm_i16(r0, p + 2) } else { spec_ymm_i16(r1, p + 2 - 16) }) == spec_ymm_i16(hi, k)
    }),
{
    let u0 = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, lo, hi);
    let u1 = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, lo, hi);
    let p = spec_l6_perm(k / 2) * 4 + (k % 2);
    let d0 = if p < 16 { p } else { p - 16 };
    let base0 = if d0 < 8 { 0int } else { 8int };
    let r0 = d0 - base0;
    let q0 = r0 / 2;
    let sd0 = if q0 == 0 { 0int } else if q0 == 1 { 2int } else if q0 == 2 { 1int } else { 3int };
    let s0 = base0 + sd0 * 2 + (r0 % 2);
    let d1 = if p + 2 < 16 { p + 2 } else { p + 2 - 16 };
    let base1 = if d1 < 8 { 0int } else { 8int };
    let r1 = d1 - base1;
    let q1 = r1 / 2;
    let sd1 = if q1 == 0 { 0int } else if q1 == 1 { 2int } else if q1 == 2 { 1int } else { 3int };
    let s1 = base1 + sd1 * 2 + (r1 % 2);
    lemma_vpshufd_d8_i16_inv(u0, d0);
    lemma_vpshufd_d8_i16_inv(u1, d0);
    lemma_vpshufd_d8_i16_inv(u0, d1);
    lemma_vpshufd_d8_i16_inv(u1, d1);
    lemma_vpunpckqdq_i16_inv(false, lo, hi, s0);
    lemma_vpunpckqdq_i16_inv(true, lo, hi, s0);
    lemma_vpunpckqdq_i16_inv(false, lo, hi, s1);
    lemma_vpunpckqdq_i16_inv(true, lo, hi, s1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_inv_l6_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r12_ptr: u64, iter: nat,
) -> (s7: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 7 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0095u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R12) == r12_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r12_ptr, k) == ZETAS_INV_L6_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s7),
        s7.regs == s0.regs, s7.mem == s0.mem, s7.flags == s0.flags,
        s7.ymm.len() == 512, s7.rip == code_base.wrapping_add(0x00b8u64),
        spec_perms_eq(s_entry, s7),
        spec_mlkem_const_ymms(s7),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)
                == ZETAS_MONT_HS@[127 - (8 * (iter as int) + spec_l6_perm(k / 2))]
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r12_ptr + (iter * 32) as u64) as u64;
    lemma_inv_l6_code(code);
    assert(code[0x0095] == 0xc5u8 && code[0x0096] == 0xfeu8 && code[0x0097] == 0x6fu8 && code[0x0098] == 0x34u8 && code[0x0099] == 0x31u8);
    assert(code[0x009a] == 0xc5u8 && code[0x009b] == 0xfeu8 && code[0x009c] == 0x6fu8 && code[0x009d] == 0x7cu8 && code[0x009e] == 0x31u8 && code[0x009f] == 0x20u8);
    assert(code[0x00a0] == 0xc5u8 && code[0x00a1] == 0xfdu8 && code[0x00a2] == 0x70u8 && code[0x00a3] == 0xf6u8 && code[0x00a4] == 0xd8u8);
    assert(code[0x00a5] == 0xc5u8 && code[0x00a6] == 0xfdu8 && code[0x00a7] == 0x70u8 && code[0x00a8] == 0xffu8 && code[0x00a9] == 0xd8u8);
    assert(code[0x00aa] == 0xc5u8 && code[0x00ab] == 0xcdu8 && code[0x00ac] == 0x6cu8 && code[0x00ad] == 0xc7u8);
    assert(code[0x00ae] == 0xc5u8 && code[0x00af] == 0xcdu8 && code[0x00b0] == 0x6du8 && code[0x00b1] == 0xcfu8);
    assert(code[0x00b2] == 0xc4u8 && code[0x00b3] == 0xc1u8 && code[0x00b4] == 0x7eu8 && code[0x00b5] == 0x6fu8 && code[0x00b6] == 0x14u8 && code[0x00b7] == 0x3cu8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r12_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by {
        assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by {
            assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64);
        }
    };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xcdu8 == (0x80u8 | ((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);

    lemma_decode_vex2_vmovdqu_sib(code, 0x0095, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x009a, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vpshufd_rr(code, 0x00a0, s2.rip, 6u8, 6u8, 0xd8u8);
    let s3 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 2) as int], s2, 5usize, 6u8, 6u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vpshufd_rr(code, 0x00a5, s3.rip, 7u8, 7u8, 0xd8u8);
    let s4 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, 7u8, 7u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex2_bin_rr(code, 0x00aa, s4.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 0u8, 6u8, 7u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpunpcklqdq, true, 0u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_vex2_bin_rr(code, 0x00ae, s5.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 1u8, 6u8, 7u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpunpckhqdq, true, 1u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_inv_gprs_eq(s0, s6)) by {
        assert(spec_inv_gprs_eq(s0, s1) && spec_inv_gprs_eq(s1, s2) && spec_inv_gprs_eq(s2, s3)
            && spec_inv_gprs_eq(s3, s4) && spec_inv_gprs_eq(s4, s5) && spec_inv_gprs_eq(s5, s6));
    };
    lemma_decode_vex3_vmovdqu_sib(code, 0x00b2, s6.rip, false, 2u8, REG_R12, REG_RDI);
    lemma_eval_addr_sib1_disp_inv(s6, REG_R12, REG_RDI, 0i64, s6.rip.wrapping_add(6u64));
    let s7 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 6) as int], s6, 6usize, true, 2u8, MemAddr { base: Some(REG_R12), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    assert(spec_read_ymm_concrete(s7.ymm, 0u8) == spec_read_ymm_concrete(s5.ymm, 0u8));
    assert(spec_read_ymm_concrete(s7.ymm, 1u8) == spec_read_ymm_concrete(s6.ymm, 1u8));
    assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_read_ymm_concrete(s1.ymm, 6u8), 0xd8u8));
    assert(spec_read_ymm_concrete(s4.ymm, 6u8) == spec_read_ymm_concrete(s3.ymm, 6u8));
    assert(spec_read_ymm_concrete(s4.ymm, 7u8) == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_read_ymm_concrete(s2.ymm, 7u8), 0xd8u8));
    assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
    assert(spec_read_ymm_concrete(s5.ymm, 0u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_read_ymm_concrete(s4.ymm, 6u8), spec_read_ymm_concrete(s4.ymm, 7u8)));
    assert(spec_read_ymm_concrete(s6.ymm, 1u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_read_ymm_concrete(s4.ymm, 6u8), spec_read_ymm_concrete(s4.ymm, 7u8)));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)
            == ZETAS_MONT_HS@[127 - (8 * (iter as int) + spec_l6_perm(k / 2))]
    ) by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_l6_gather_lane(spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        if p < 16 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, p);
            assert(spec_mem_i16(s0.mem, ea0, p) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, p - 16);
            assert(spec_mem_i16(s0.mem, ea1, p - 16) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        }
        if p + 2 < 16 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, p + 2);
            assert(spec_mem_i16(s0.mem, ea0, p + 2) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 2));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, p + 2 - 16);
            assert(spec_mem_i16(s0.mem, ea1, p + 2 - 16) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 2));
        }
        lemma_ymm_mem_load_i16_inv(s0.mem, ea_z, k);
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s0.mem, r12_ptr, (iter * 16) as int + k));
        let az = ((r12_ptr as int) + ((iter * 16) as int + k) * 2) as u64;
        assert(s0.mem[az] == s_entry.mem[az] && s0.mem[(az + 1u64) as u64] == s_entry.mem[(az + 1u64) as u64]);
        assert(spec_mem_i16(s0.mem, r12_ptr, (iter * 16) as int + k) == spec_mem_i16(s_entry.mem, r12_ptr, (iter * 16) as int + k));
        lemma_layer_tables_prop((iter * 16) as int + k);
    };
    s7
}

/// Layer 6 helper (steps 19..29): reshuffle `ymm8`/`ymm9`, store, advance `rdi`/`rsi`, `cmp`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l6_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s19: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s29: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 10 <= exts.len(),
        s19.regs.len() == 128 && s19.ymm.len() == 512, s19.rip == code_base.wrapping_add(0x00eau64),
        spec_perms_eq(s_entry, s19),
        spec_reg64(s19, REG_RCX) == f_ptr,
        spec_reg64(s19, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s19, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s19),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s19, 10) == Some(s29),
        s29.regs.len() == 128 && s29.ymm.len() == 512,
        s29.rip == if iter < 7 { code_base.wrapping_add(0x0095u64) } else { code_base.wrapping_add(0x011eu64) },
        spec_perms_eq(s_entry, s29),
        spec_reg64(s29, REG_RCX) == f_ptr,
        spec_reg64(s29, REG_RDX) == spec_reg64(s19, REG_RDX),
        spec_reg64(s29, REG_R8) == spec_reg64(s19, REG_R8),
        spec_reg64(s29, REG_R9) == spec_reg64(s19, REG_R9),
        spec_reg64(s29, REG_R12) == spec_reg64(s19, REG_R12),
        spec_reg64(s29, REG_RSP) == spec_reg64(s19, REG_RSP),
        spec_inv_gprs_eq(s19, s29),
        spec_reg64(s29, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s29, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_mlkem_const_ymms(s29),
        spec_mem_eq_outside(s19.mem, s29.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 8u8), k)
            && spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 9u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_inv_l6_code(code);
    assert(code[0x00ea] == 0xc4u8 && code[0x00eb] == 0xc1u8 && code[0x00ec] == 0x3du8 && code[0x00ed] == 0x6cu8 && code[0x00ee] == 0xf1u8);
    assert(code[0x00ef] == 0xc4u8 && code[0x00f0] == 0xc1u8 && code[0x00f1] == 0x3du8 && code[0x00f2] == 0x6du8 && code[0x00f3] == 0xf9u8);
    assert(code[0x00f4] == 0xc5u8 && code[0x00f5] == 0xfdu8 && code[0x00f6] == 0x70u8 && code[0x00f7] == 0xf6u8 && code[0x00f8] == 0xd8u8);
    assert(code[0x00f9] == 0xc5u8 && code[0x00fa] == 0xfdu8 && code[0x00fb] == 0x70u8 && code[0x00fc] == 0xffu8 && code[0x00fd] == 0xd8u8);
    assert(code[0x00fe] == 0xc5u8 && code[0x00ff] == 0xfeu8 && code[0x0100] == 0x7fu8 && code[0x0101] == 0x34u8 && code[0x0102] == 0x31u8);
    assert(code[0x0103] == 0xc5u8 && code[0x0104] == 0xfeu8 && code[0x0105] == 0x7fu8 && code[0x0106] == 0x7cu8 && code[0x0107] == 0x31u8 && code[0x0108] == 0x20u8);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == (((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vex3_bin_rr(code, 0x00ea, s19.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 6u8, 8u8, 9u8);
    let s20 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s19, 5usize, SimdAluOp::Vpunpcklqdq, true, 6u8, 8u8, 9u8);
    lemma_exec_one(code, code_base, exts, idx, s19, s20);
    lemma_decode_vex3_bin_rr(code, 0x00ef, s20.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 7u8, 8u8, 9u8);
    let s21 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s20, 5usize, SimdAluOp::Vpunpckhqdq, true, 7u8, 8u8, 9u8);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s20, s21, 1);
    lemma_decode_vpshufd_rr(code, 0x00f4, s21.rip, 6u8, 6u8, 0xd8u8);
    let s22 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 2) as int], s21, 5usize, 6u8, 6u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s21, s22, 2);
    lemma_decode_vpshufd_rr(code, 0x00f9, s22.rip, 7u8, 7u8, 0xd8u8);
    let s23 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 3) as int], s22, 5usize, 7u8, 7u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s22, s23, 3);
    lemma_decode_vex2_vmovdqu_sib(code, 0x00fe, s23.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s23, REG_RCX, REG_RSI, 0i64, s23.rip.wrapping_add(5u64));
    let s24 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s23, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s23, s24, 4);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0103, s24.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s24, REG_RCX, REG_RSI, 32i64, s24.rip.wrapping_add(6u64));
    let s25 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 5) as int], s24, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s24, s25, 5);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0109, s25.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s26 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s25, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s26, REG_RDI) == ((iter + 1) * 32) as u64) by {
        assert((spec_reg64(s26, REG_RDI) as nat) + b2n(s26.flags.cf) * p64() == (spec_reg64(s25, REG_RDI) as nat) + 32);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s26, REG_RSI) == (iter * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s25, s26, 6);
    lemma_decode_alu_ri64_s8(code, 0x010d, s26.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s27 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s26, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_reg64(s27, REG_RSI) == ((iter + 1) * 64) as u64) by {
        assert((spec_reg64(s27, REG_RSI) as nat) + b2n(s27.flags.cf) * p64() == (spec_reg64(s26, REG_RSI) as nat) + 64);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s27, REG_RCX) == f_ptr && spec_reg64(s27, REG_RDX) == spec_reg64(s19, REG_RDX)
        && spec_reg64(s27, REG_R8) == spec_reg64(s19, REG_R8) && spec_reg64(s27, REG_R9) == spec_reg64(s19, REG_R9)
        && spec_reg64(s27, REG_R12) == spec_reg64(s19, REG_R12) && spec_reg64(s27, REG_RSP) == spec_reg64(s19, REG_RSP)
        && spec_reg64(s27, REG_RDI) == ((iter + 1) * 32) as u64);
    assert(spec_inv_gprs_eq(s19, s27)) by {
        assert(spec_inv_gprs_eq(s19, s25) && spec_inv_gprs_eq(s25, s26) && spec_inv_gprs_eq(s26, s27));
    };
    lemma_exec_snoc(code, code_base, exts, idx, s19, s26, s27, 7);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0111, s27.rip, REG_RSI, 7u8, 0x0200u32);
    let s28 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 8) as int], s27, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s28.flags.cf == (spec_reg64(s27, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s27, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s19, s27, s28, 8);
    assert(0x77u8 == (0xffff_ff77u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff77u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff77u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff77u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x011a, 0xffff_ff77u32);
    lemma_decode_jb_rel32(code, 0x0118, s28.rip, 0xffff_ff77u32);
    assert(spec_sext_u32_to_u64(0xffff_ff77u32) == 0xffff_ffff_ffff_ff77u64) by (bit_vector);
    assert(s28.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff77u64) == code_base.wrapping_add(0x0095u64));
    let s29 = lemma_step_jb(code, code_base, exts[(idx + 9) as int], s28, 6usize, code_base.wrapping_add(0x0095u64));
    lemma_exec_snoc(code, code_base, exts, idx, s19, s28, s29, 9);

    assert(spec_read_ymm_concrete(s20.ymm, 6u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_read_ymm_concrete(s19.ymm, 8u8), spec_read_ymm_concrete(s19.ymm, 9u8)));
    assert(spec_read_ymm_concrete(s21.ymm, 6u8) == spec_read_ymm_concrete(s20.ymm, 6u8));
    assert(spec_read_ymm_concrete(s21.ymm, 7u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_read_ymm_concrete(s19.ymm, 8u8), spec_read_ymm_concrete(s19.ymm, 9u8)));
    assert(spec_read_ymm_concrete(s22.ymm, 6u8) == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_read_ymm_concrete(s20.ymm, 6u8), 0xd8u8));
    assert(spec_read_ymm_concrete(s23.ymm, 6u8) == spec_read_ymm_concrete(s22.ymm, 6u8));
    assert(spec_read_ymm_concrete(s23.ymm, 7u8) == spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_read_ymm_concrete(s21.ymm, 7u8), 0xd8u8));
    assert(s29.mem == s25.mem);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 8u8), k)
    by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_l6_scatter_lane(spec_read_ymm_concrete(s19.ymm, 8u8), spec_read_ymm_concrete(s19.ymm, 9u8), k);
        if p < 16 {
            lemma_ymm_mem_store_i16_inv(s24.mem, ea0, spec_read_ymm_concrete(s22.ymm, 6u8), p);
            assert(spec_mem_i16(s24.mem, ea0, p) == spec_mem_i16(s24.mem, f_ptr, (iter * 32) as int + p));
            lemma_mem_i16_eq_outside_inv(s24.mem, s25.mem, ea1, 32, f_ptr, (iter * 32) as int + p);
        } else {
            lemma_ymm_mem_store_i16_inv(s25.mem, ea1, spec_read_ymm_concrete(s23.ymm, 7u8), p - 16);
            assert(spec_mem_i16(s25.mem, ea1, p - 16) == spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + p));
        }
    };
    assert forall|k: int| 0 <= k < 16 implies
        spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 9u8), k)
    by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_l6_scatter_lane(spec_read_ymm_concrete(s19.ymm, 8u8), spec_read_ymm_concrete(s19.ymm, 9u8), k);
        if p + 2 < 16 {
            lemma_ymm_mem_store_i16_inv(s24.mem, ea0, spec_read_ymm_concrete(s22.ymm, 6u8), p + 2);
            assert(spec_mem_i16(s24.mem, ea0, p + 2) == spec_mem_i16(s24.mem, f_ptr, (iter * 32) as int + p + 2));
            lemma_mem_i16_eq_outside_inv(s24.mem, s25.mem, ea1, 32, f_ptr, (iter * 32) as int + p + 2);
        } else {
            lemma_ymm_mem_store_i16_inv(s25.mem, ea1, spec_read_ymm_concrete(s23.ymm, 7u8), p + 2 - 16);
            assert(spec_mem_i16(s25.mem, ea1, p + 2 - 16) == spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + p + 2));
        }
    };
    s29
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l6_math_lane(mem0: Map<u64, u8>, mem29: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat, k: int)
    requires
        iter < 8, 0 <= k < 16,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            == f_in[(iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)] as i16,
        spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            == f_in[(iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2] as i16,
        spec_mem_i16(mem29, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2))),
        spec_mem_i16(mem29, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))), ZETAS_MONT_HS@[127 - (8 * (iter as int) + spec_l6_perm(k / 2))]),
    ensures ({
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        let m0 = (iter * 32) as int + p;
        let m1 = m0 + 2;
        -1800 <= spec_mem_i16(mem29, f_ptr, m0) as int && spec_mem_i16(mem29, f_ptr, m0) as int <= 1800
        && (spec_mem_i16(mem29, f_ptr, m0) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m0) as int
        && -1800 <= spec_mem_i16(mem29, f_ptr, m1) as int && spec_mem_i16(mem29, f_ptr, m1) as int <= 1800
        && (spec_mem_i16(mem29, f_ptr, m1) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m1) as int
    }),
{
    let base = (iter * 32) as int;
    let pp = k / 2; let rem = k % 2;
    let blk = spec_l6_perm(pp);
    let p = blk * 4 + rem;
    let m0 = base + p;
    let m1 = m0 + 2;
    let q = 8 * (iter as int) + blk;
    let z_idx = 127 - q;
    assert(0 <= blk < 8 && (rem == 0 || rem == 1));
    assert(m0 == q * 4 + rem && m1 == q * 4 + (rem + 2));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m0, 4, q, rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m1, 4, q, rem + 2);
    assert(m0 / 4 == q && m0 % 4 == rem && m1 / 4 == q && m1 % 4 == rem + 2);
    lemma_zetas_mont_prop(z_idx);
    vstd::arithmetic::div_mod::lemma_small_mod(f_in[m0] as nat, 3329);
    vstd::arithmetic::div_mod::lemma_small_mod(f_in[m1] as nat, 3329);
    lemma_inv_bfly_lane_math(f_in[m0] as i16, f_in[m1] as i16, ZETAS_MONT_HS@[z_idx], f_in[m0], f_in[m1], spec_zeta(z_idx), 3328);
}

pub open spec fn spec_l6_inv_pp(blk: int) -> int {
    if blk == 0 { 0 } else if blk == 1 { 1 } else if blk == 2 { 4 } else if blk == 3 { 5 }
    else if blk == 4 { 2 } else if blk == 5 { 3 } else if blk == 6 { 6 } else { 7 }
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l6_math(mem0: Map<u64, u8>, mem29: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> #[trigger] spec_mem_i16(mem0, f_ptr, m) == f_in[m] as i16,
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem29, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)))
            && spec_mem_i16(mem29, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
                == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))), ZETAS_MONT_HS@[127 - (8 * (iter as int) + spec_l6_perm(k / 2))])
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem29, f_ptr, m) as int && spec_mem_i16(mem29, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem29, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m) as int
        ),
{
    assert forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int implies (
        -1800 <= #[trigger] spec_mem_i16(mem29, f_ptr, m) as int && spec_mem_i16(mem29, f_ptr, m) as int <= 1800
        && (spec_mem_i16(mem29, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m) as int
    ) by {
        let d = m - (iter * 32) as int;
        let blk = d / 4;
        let rem = d % 2;
        let k = spec_l6_inv_pp(blk) * 2 + rem;
        assert(spec_l6_perm(k / 2) == blk && k % 2 == rem);
        lemma_inv_l6_math_lane(mem0, mem29, f_ptr, f_in, iter, k);
    };
}

/// Layer 6 (`len=2`, `i=127..64`, `8 * 29 = 232` steps after `xor rsi; xor rdi`, `0x0095..0x011e`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l6_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r12_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + (8 - iter) * 29 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0095u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R12) == r12_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_R8) == spec_reg64(s_entry, REG_R8),
        spec_reg64(s0, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r12_ptr, k) == ZETAS_INV_L6_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            if m < (iter * 32) as int {
                -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m) as int
            } else { #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == f_in[m] as i16 }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 29) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x011eu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s_out, REG_R8) == spec_reg64(s_entry, REG_R8),
        spec_reg64(s_out, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 2, 127, 0).0, -1800, 1800),
    decreases 8 - iter,
{
    let s7 = lemma_inv_l6_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r12_ptr, iter);
    let s19 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 7, s7, 0x00b8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s19, 7, 12);
    let s29 = lemma_inv_l6_p2(code, code_base, exts, idx + 19, s_entry, s19, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s19, s29, 19, 10);
    assert(s7.mem == s0.mem && s19.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)))
        && spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            == spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))), ZETAS_MONT_HS@[127 - (8 * (iter as int) + spec_l6_perm(k / 2))])
    ) by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        let z_idx = 127 - (8 * (iter as int) + spec_l6_perm(k / 2));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 2));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k) == ZETAS_MONT_HS@[z_idx]);
        assert(spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)));
        assert(spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + p) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 8u8), k));
        assert(spec_mem_i16(s29.mem, f_ptr, (iter * 32) as int + p + 2) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 9u8), k));
    };
    lemma_inv_l6_math(s0.mem, s29.mem, f_ptr, f_in, iter);
    assert forall|m: int| 0 <= m < 256 implies (
        if m < ((iter + 1) * 32) as int {
            -1800 <= #[trigger] spec_mem_i16(s29.mem, f_ptr, m) as int && spec_mem_i16(s29.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s29.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 2, 127, m) as int
        } else { #[trigger] spec_mem_i16(s29.mem, f_ptr, m) == f_in[m] as i16 }
    ) by {
        if m < (iter * 32) as int || m >= ((iter + 1) * 32) as int {
            lemma_mem_i16_eq_outside_inv(s0.mem, s29.mem, (f_ptr + (iter * 64) as u64) as u64, 64, f_ptr, m);
        }
    };
    if iter == 7 {
        lemma_inv_blocks_pointwise(f_in, f_in, 2, 127, 127, 0);
        lemma_inv_layer_spec_canon(f_in, 2, 127);
        let f_res = spec_inv_blocks(f_in, 2, 127, 0).0;
        assert(spec_inv_repr(s29.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 2, 127, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s29.mem, f_ptr, m) as int && spec_mem_i16(s29.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s29.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 2, 127, m));
            };
        };
        s29
    } else {
        let s_end = lemma_inv_l6_loop(code, code_base, exts, idx + 29, s_entry, s29, f_ptr, r12_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s29, s_end, 29, ((7 - iter) * 29) as nat);
        s_end
    }
}

/// Layer 5 helper (steps 0..5): load `f[ea0..ea0+64]`, unshuffle into `ymm0`/`ymm1`, load twiddles `ymm2`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_inv_l5_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r9_ptr: u64, iter: nat,
) -> (s5: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0124u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R9) == r9_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r9_ptr, k) == ZETAS_INV_L5_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s5),
        s5.regs == s0.regs, s5.mem == s0.mem, s5.flags == s0.flags,
        s5.ymm.len() == 512, s5.rip == code_base.wrapping_add(0x013du64),
        spec_perms_eq(s_entry, s5),
        spec_mlkem_const_ymms(s5),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
                == ZETAS_MONT_HS@[63 - (4 * (iter as int) + spec_l5_perm(k / 4))]
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r9_ptr + (iter * 32) as u64) as u64;
    lemma_inv_l5_code(code);
    assert(code[0x0124] == 0xc5u8 && code[0x0125] == 0xfeu8 && code[0x0126] == 0x6fu8 && code[0x0127] == 0x34u8 && code[0x0128] == 0x31u8);
    assert(code[0x0129] == 0xc5u8 && code[0x012a] == 0xfeu8 && code[0x012b] == 0x6fu8 && code[0x012c] == 0x7cu8 && code[0x012d] == 0x31u8 && code[0x012e] == 0x20u8);
    assert(code[0x012f] == 0xc5u8 && code[0x0130] == 0xcdu8 && code[0x0131] == 0x6cu8 && code[0x0132] == 0xc7u8);
    assert(code[0x0133] == 0xc5u8 && code[0x0134] == 0xcdu8 && code[0x0135] == 0x6du8 && code[0x0136] == 0xcfu8);
    assert(code[0x0137] == 0xc4u8 && code[0x0138] == 0xc1u8 && code[0x0139] == 0x7eu8 && code[0x013a] == 0x6fu8 && code[0x013b] == 0x14u8 && code[0x013c] == 0x39u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r9_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by {
        assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by {
            assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64);
        }
    };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xcdu8 == (0x80u8 | ((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);

    lemma_decode_vex2_vmovdqu_sib(code, 0x0124, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0129, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vex2_bin_rr(code, 0x012f, s2.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 0u8, 6u8, 7u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpunpcklqdq, true, 0u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, 0x0133, s3.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 1u8, 6u8, 7u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpunpckhqdq, true, 1u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_sib(code, 0x0137, s4.rip, false, 2u8, REG_R9, REG_RDI);
    lemma_eval_addr_sib1_disp_inv(s4, REG_R9, REG_RDI, 0i64, s4.rip.wrapping_add(6u64));
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s4, 6usize, true, 2u8, MemAddr { base: Some(REG_R9), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert(spec_read_ymm_concrete(s5.ymm, 0u8) == spec_read_ymm_concrete(s3.ymm, 0u8));
    assert(spec_read_ymm_concrete(s5.ymm, 1u8) == spec_read_ymm_concrete(s4.ymm, 1u8));
    assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
    assert(spec_read_ymm_concrete(s3.ymm, 0u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8)));
    assert(spec_read_ymm_concrete(s4.ymm, 1u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8)));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
        && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
        && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
            == ZETAS_MONT_HS@[63 - (4 * (iter as int) + spec_l5_perm(k / 4))]
    ) by {
        let p = spec_l5_perm(k / 4) * 8 + (k % 4);
        lemma_vpunpckqdq_i16_inv(false, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        lemma_vpunpckqdq_i16_inv(true, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        if p < 16 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, p);
            assert(spec_mem_i16(s0.mem, ea0, p) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, p - 16);
            assert(spec_mem_i16(s0.mem, ea1, p - 16) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        }
        if p + 4 < 16 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, p + 4);
            assert(spec_mem_i16(s0.mem, ea0, p + 4) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 4));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, p + 4 - 16);
            assert(spec_mem_i16(s0.mem, ea1, p + 4 - 16) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 4));
        }
        lemma_ymm_mem_load_i16_inv(s0.mem, ea_z, k);
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s0.mem, r9_ptr, (iter * 16) as int + k));
        let az = ((r9_ptr as int) + ((iter * 16) as int + k) * 2) as u64;
        assert(s0.mem[az] == s_entry.mem[az] && s0.mem[(az + 1u64) as u64] == s_entry.mem[(az + 1u64) as u64]);
        assert(spec_mem_i16(s0.mem, r9_ptr, (iter * 16) as int + k) == spec_mem_i16(s_entry.mem, r9_ptr, (iter * 16) as int + k));
        lemma_layer_tables_prop((iter * 16) as int + k);
    };
    s5
}

/// Layer 5 helper (steps 17..25): reshuffle `ymm8`/`ymm9`, store, advance `rdi`/`rsi`, `cmp`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l5_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s17: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s25: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 8 <= exts.len(),
        s17.regs.len() == 128 && s17.ymm.len() == 512, s17.rip == code_base.wrapping_add(0x016fu64),
        spec_perms_eq(s_entry, s17),
        spec_reg64(s17, REG_RCX) == f_ptr,
        spec_reg64(s17, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s17, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s17),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s17, 8) == Some(s25),
        s25.regs.len() == 128 && s25.ymm.len() == 512,
        s25.rip == if iter < 7 { code_base.wrapping_add(0x0124u64) } else { code_base.wrapping_add(0x0195u64) },
        spec_perms_eq(s_entry, s25),
        spec_reg64(s25, REG_RCX) == f_ptr,
        spec_reg64(s25, REG_RDX) == spec_reg64(s17, REG_RDX),
        spec_reg64(s25, REG_R8) == spec_reg64(s17, REG_R8),
        spec_reg64(s25, REG_R9) == spec_reg64(s17, REG_R9),
        spec_reg64(s25, REG_RSP) == spec_reg64(s17, REG_RSP),
        spec_inv_gprs_eq(s17, s25),
        spec_reg64(s25, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s25, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_mlkem_const_ymms(s25),
        spec_mem_eq_outside(s17.mem, s25.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_inv_l5_code(code);
    assert(code[0x016f] == 0xc4u8 && code[0x0170] == 0xc1u8 && code[0x0171] == 0x3du8 && code[0x0172] == 0x6cu8 && code[0x0173] == 0xf1u8);
    assert(code[0x0174] == 0xc4u8 && code[0x0175] == 0xc1u8 && code[0x0176] == 0x3du8 && code[0x0177] == 0x6du8 && code[0x0178] == 0xf9u8);
    assert(code[0x0179] == 0xc5u8 && code[0x017a] == 0xfeu8 && code[0x017b] == 0x7fu8 && code[0x017c] == 0x34u8 && code[0x017d] == 0x31u8);
    assert(code[0x017e] == 0xc5u8 && code[0x017f] == 0xfeu8 && code[0x0180] == 0x7fu8 && code[0x0181] == 0x7cu8 && code[0x0182] == 0x31u8 && code[0x0183] == 0x20u8);
    lemma_mem_range_rws_subrange(s17, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s17, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x3du8 == (((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vex3_bin_rr(code, 0x016f, s17.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 6u8, 8u8, 9u8);
    let s18 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s17, 5usize, SimdAluOp::Vpunpcklqdq, true, 6u8, 8u8, 9u8);
    lemma_exec_one(code, code_base, exts, idx, s17, s18);
    lemma_decode_vex3_bin_rr(code, 0x0174, s18.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 7u8, 8u8, 9u8);
    let s19 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s18, 5usize, SimdAluOp::Vpunpckhqdq, true, 7u8, 8u8, 9u8);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s18, s19, 1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0179, s19.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s19, REG_RCX, REG_RSI, 0i64, s19.rip.wrapping_add(5u64));
    let s20 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s19, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s19, s20, 2);
    lemma_decode_vex2_vmovdqu_sib(code, 0x017e, s20.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s20, REG_RCX, REG_RSI, 32i64, s20.rip.wrapping_add(6u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s20, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s20, s21, 3);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0184, s21.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s22 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s21, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s22, REG_RDI) == ((iter + 1) * 32) as u64) by {
        assert((spec_reg64(s22, REG_RDI) as nat) + b2n(s22.flags.cf) * p64() == (spec_reg64(s21, REG_RDI) as nat) + 32);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s22, REG_RSI) == (iter * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s21, s22, 4);
    lemma_decode_alu_ri64_s8(code, 0x0188, s22.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s23 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s22, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_inv_gprs_eq(s17, s23)) by {
        assert(spec_inv_gprs_eq(s17, s21) && spec_inv_gprs_eq(s21, s22) && spec_inv_gprs_eq(s22, s23));
    };
    assert(spec_reg64(s23, REG_RSI) == ((iter + 1) * 64) as u64) by {
        assert((spec_reg64(s23, REG_RSI) as nat) + b2n(s23.flags.cf) * p64() == (spec_reg64(s22, REG_RSI) as nat) + 64);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s23, REG_RCX) == f_ptr && spec_reg64(s23, REG_RDX) == spec_reg64(s17, REG_RDX)
        && spec_reg64(s23, REG_R8) == spec_reg64(s17, REG_R8) && spec_reg64(s23, REG_R9) == spec_reg64(s17, REG_R9)
        && spec_reg64(s23, REG_RSP) == spec_reg64(s17, REG_RSP) && spec_reg64(s23, REG_RDI) == ((iter + 1) * 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s22, s23, 5);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x018c, s23.rip, REG_RSI, 7u8, 0x0200u32);
    let s24 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 6) as int], s23, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s24.flags.cf == (spec_reg64(s23, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s23, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s17, s23, s24, 6);
    lemma_decode_jb_rel8(code, 0x0193, s24.rip, 0x8fu8);
    assert(spec_sext_u8_to_u64(0x8fu8) == 0xffff_ffff_ffff_ff8fu64) by (bit_vector);
    assert(s24.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff8fu64) == code_base.wrapping_add(0x0124u64));
    let s25 = lemma_step_jb(code, code_base, exts[(idx + 7) as int], s24, 2usize, code_base.wrapping_add(0x0124u64));
    lemma_exec_snoc(code, code_base, exts, idx, s17, s24, s25, 7);

    assert(spec_read_ymm_concrete(s18.ymm, 6u8) == spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8)));
    assert(spec_read_ymm_concrete(s19.ymm, 6u8) == spec_read_ymm_concrete(s18.ymm, 6u8));
    assert(spec_read_ymm_concrete(s19.ymm, 7u8) == spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8)));
    assert(s25.mem == s21.mem);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
    by {
        let p = spec_l5_perm(k / 4) * 8 + (k % 4);
        let d = if p < 16 { p } else { p - 16 };
        lemma_vpunpckqdq_i16_inv(false, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), d);
        lemma_vpunpckqdq_i16_inv(true, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), d);
        if p < 16 {
            lemma_ymm_mem_store_i16_inv(s20.mem, ea0, spec_read_ymm_concrete(s18.ymm, 6u8), p);
            assert(spec_mem_i16(s20.mem, ea0, p) == spec_mem_i16(s20.mem, f_ptr, (iter * 32) as int + p));
            lemma_mem_i16_eq_outside_inv(s20.mem, s21.mem, ea1, 32, f_ptr, (iter * 32) as int + p);
        } else {
            lemma_ymm_mem_store_i16_inv(s21.mem, ea1, spec_read_ymm_concrete(s19.ymm, 7u8), p - 16);
            assert(spec_mem_i16(s21.mem, ea1, p - 16) == spec_mem_i16(s21.mem, f_ptr, (iter * 32) as int + p));
        }
    };
    assert forall|k: int| 0 <= k < 16 implies
        spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
    by {
        let p = spec_l5_perm(k / 4) * 8 + (k % 4);
        let d = if p + 4 < 16 { p + 4 } else { p + 4 - 16 };
        lemma_vpunpckqdq_i16_inv(false, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), d);
        lemma_vpunpckqdq_i16_inv(true, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), d);
        if p + 4 < 16 {
            lemma_ymm_mem_store_i16_inv(s20.mem, ea0, spec_read_ymm_concrete(s18.ymm, 6u8), p + 4);
            assert(spec_mem_i16(s20.mem, ea0, p + 4) == spec_mem_i16(s20.mem, f_ptr, (iter * 32) as int + p + 4));
            lemma_mem_i16_eq_outside_inv(s20.mem, s21.mem, ea1, 32, f_ptr, (iter * 32) as int + p + 4);
        } else {
            lemma_ymm_mem_store_i16_inv(s21.mem, ea1, spec_read_ymm_concrete(s19.ymm, 7u8), p + 4 - 16);
            assert(spec_mem_i16(s21.mem, ea1, p + 4 - 16) == spec_mem_i16(s21.mem, f_ptr, (iter * 32) as int + p + 4));
        }
    };
    s25
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l5_math_lane(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat, k: int)
    requires
        iter < 8, 0 <= k < 16,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        -1800 <= spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) as int
            && spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) as int) % 3329 == f_in[(iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)] as int,
        -1800 <= spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) as int
            && spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) as int) % 3329 == f_in[(iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4] as int,
        spec_mem_i16(mem25, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
            == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4))),
        spec_mem_i16(mem25, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
            == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))), ZETAS_MONT_HS@[63 - (4 * (iter as int) + spec_l5_perm(k / 4))]),
    ensures ({
        let m0 = (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4);
        let m1 = m0 + 4;
        -1800 <= spec_mem_i16(mem25, f_ptr, m0) as int && spec_mem_i16(mem25, f_ptr, m0) as int <= 1800
        && (spec_mem_i16(mem25, f_ptr, m0) as int) % 3329 == spec_inv_layer_fn(f_in, 4, 63, m0) as int
        && -1800 <= spec_mem_i16(mem25, f_ptr, m1) as int && spec_mem_i16(mem25, f_ptr, m1) as int <= 1800
        && (spec_mem_i16(mem25, f_ptr, m1) as int) % 3329 == spec_inv_layer_fn(f_in, 4, 63, m1) as int
    }),
{
    let base = (iter * 32) as int;
    let pp = k / 4; let rem = k % 4;
    let blk = spec_l5_perm(pp);
    let p = blk * 8 + rem;
    let m0 = base + p;
    let m1 = m0 + 4;
    let q = 4 * (iter as int) + blk;
    let z_idx = 63 - q;
    assert(0 <= blk < 4 && 0 <= rem < 4);
    assert(m0 == q * 8 + rem && m1 == q * 8 + (rem + 4));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m0, 8, q, rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m1, 8, q, rem + 4);
    assert(m0 / 8 == q && m0 % 8 == rem && m1 / 8 == q && m1 % 8 == rem + 4);
    lemma_zetas_mont_prop(z_idx);
    lemma_inv_bfly_lane_math(spec_mem_i16(mem0, f_ptr, m0), spec_mem_i16(mem0, f_ptr, m1), ZETAS_MONT_HS@[z_idx], f_in[m0], f_in[m1], spec_zeta(z_idx), 1800);
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l5_math(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem25, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)))
            && spec_mem_i16(mem25, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
                == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))), ZETAS_MONT_HS@[63 - (4 * (iter as int) + spec_l5_perm(k / 4))])
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 4, 63, m) as int
        ),
{
    assert forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int implies (
        -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
        && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 4, 63, m) as int
    ) by {
        let d = m - (iter * 32) as int;
        let blk = d / 8;
        let rem = d % 4;
        let q = if blk == 0 { 0int } else if blk == 1 { 2int } else if blk == 2 { 1int } else { 3int };
        let k = q * 4 + rem;
        assert(spec_l5_perm(k / 4) == blk && k % 4 == rem);
        lemma_inv_l5_math_lane(mem0, mem25, f_ptr, f_in, iter, k);
    };
}

/// Layer 5 (`len=4`, `i=63..32`, `8 * 25 = 200` steps after `xor rsi; xor rdi`, `0x0124..0x0195`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l5_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r9_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + (8 - iter) * 25 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0124u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R9) == r9_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_R8) == spec_reg64(s_entry, REG_R8),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r9_ptr, k) == ZETAS_INV_L5_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == (if m < (iter * 32) as int { spec_inv_layer_fn(f_in, 4, 63, m) } else { f_in[m] }) as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 25) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x0195u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s_out, REG_R8) == spec_reg64(s_entry, REG_R8),
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 4, 63, 0).0, -1800, 1800),
    decreases 8 - iter,
{
    let s5 = lemma_inv_l5_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r9_ptr, iter);
    let s17 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 5, s5, 0x013d);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s17, 5, 12);
    let s25 = lemma_inv_l5_p2(code, code_base, exts, idx + 17, s_entry, s17, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s17, s25, 17, 8);
    assert(s5.mem == s0.mem && s17.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)))
        && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
            == spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))), ZETAS_MONT_HS@[63 - (4 * (iter as int) + spec_l5_perm(k / 4))])
    ) by {
        let p = spec_l5_perm(k / 4) * 8 + (k % 4);
        let z_idx = 63 - (4 * (iter as int) + spec_l5_perm(k / 4));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 4));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k) == ZETAS_MONT_HS@[z_idx]);
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + p) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + p + 4) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k));
    };
    lemma_inv_l5_math(s0.mem, s25.mem, f_ptr, f_in, iter);
    assert forall|m: int| 0 <= m < 256 implies (
        -1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == (if m < ((iter + 1) * 32) as int { spec_inv_layer_fn(f_in, 4, 63, m) } else { f_in[m] }) as int
    ) by {
        if m < (iter * 32) as int || m >= ((iter + 1) * 32) as int {
            lemma_mem_i16_eq_outside_inv(s0.mem, s25.mem, (f_ptr + (iter * 64) as u64) as u64, 64, f_ptr, m);
        }
    };
    if iter == 7 {
        lemma_inv_blocks_pointwise(f_in, f_in, 4, 63, 63, 0);
        lemma_inv_layer_spec_canon(f_in, 4, 63);
        let f_res = spec_inv_blocks(f_in, 4, 63, 0).0;
        assert(spec_inv_repr(s25.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 4, 63, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 4, 63, m));
            };
        };
        s25
    } else {
        let s_end = lemma_inv_l5_loop(code, code_base, exts, idx + 25, s_entry, s25, f_ptr, r9_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s25, s_end, 25, ((7 - iter) * 25) as nat);
        s_end
    }
}

/// Layer 4 helper (steps 0..5): load `f[ea0..ea0+64]`, `vperm2i128` into `ymm0`/`ymm1`, load twiddles `ymm2`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l4_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, iter: nat,
) -> (s5: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x019bu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_INV_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s5),
        s5.regs == s0.regs, s5.mem == s0.mem, s5.flags == s0.flags,
        s5.ymm.len() == 512, s5.rip == code_base.wrapping_add(0x01b8u64),
        spec_perms_eq(s_entry, s5),
        spec_mlkem_const_ymms(s5),
        forall|k: int| 0 <= k < 16 ==> ({
            let p = if k < 8 { k } else { k + 8 };
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p)
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + p + 8)
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
                == ZETAS_MONT_HS@[31 - (2 * (iter as int) + (if k < 8 { 0int } else { 1int }))]
        }),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r8_ptr + (iter * 32) as u64) as u64;
    lemma_inv_l4_code(code);
    assert(code[0x019b] == 0xc5u8 && code[0x019c] == 0xfeu8 && code[0x019d] == 0x6fu8 && code[0x019e] == 0x34u8 && code[0x019f] == 0x31u8);
    assert(code[0x01a0] == 0xc5u8 && code[0x01a1] == 0xfeu8 && code[0x01a2] == 0x6fu8 && code[0x01a3] == 0x7cu8 && code[0x01a4] == 0x31u8 && code[0x01a5] == 0x20u8);
    assert(code[0x01a6] == 0xc4u8 && code[0x01a7] == 0xe3u8 && code[0x01a8] == 0x4du8 && code[0x01a9] == 0x46u8 && code[0x01aa] == 0xc7u8 && code[0x01ab] == 0x20u8);
    assert(code[0x01ac] == 0xc4u8 && code[0x01ad] == 0xe3u8 && code[0x01ae] == 0x4du8 && code[0x01af] == 0x46u8 && code[0x01b0] == 0xcfu8 && code[0x01b1] == 0x31u8);
    assert(code[0x01b2] == 0xc4u8 && code[0x01b3] == 0xc1u8 && code[0x01b4] == 0x7eu8 && code[0x01b5] == 0x6fu8 && code[0x01b6] == 0x14u8 && code[0x01b7] == 0x38u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r8_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by {
        assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by {
            assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64);
        }
    };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x4du8 == (((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 8u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);

    lemma_decode_vex2_vmovdqu_sib(code, 0x019b, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x01a0, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vperm2i128_rr(code, 0x01a6, s2.rip, 0u8, 6u8, 7u8, 0x20u8);
    let s3 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 2) as int], s2, 6usize, 0u8, 6u8, 7u8, 0x20u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vperm2i128_rr(code, 0x01ac, s3.rip, 1u8, 6u8, 7u8, 0x31u8);
    let s4 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 3) as int], s3, 6usize, 1u8, 6u8, 7u8, 0x31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_sib(code, 0x01b2, s4.rip, false, 2u8, REG_R8, REG_RDI);
    lemma_eval_addr_sib1_disp_inv(s4, REG_R8, REG_RDI, 0i64, s4.rip.wrapping_add(6u64));
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s4, 6usize, true, 2u8, MemAddr { base: Some(REG_R8), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert(spec_read_ymm_concrete(s5.ymm, 0u8) == spec_read_ymm_concrete(s3.ymm, 0u8));
    assert(spec_read_ymm_concrete(s5.ymm, 1u8) == spec_read_ymm_concrete(s4.ymm, 1u8));
    assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_read_ymm_concrete(s2.ymm, 6u8));
    assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
    assert(spec_read_ymm_concrete(s3.ymm, 0u8) == spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x20u8));
    assert(spec_read_ymm_concrete(s4.ymm, 1u8) == spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x31u8));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }))
    ) by {
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x20u8, k);
        if k < 8 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k);
            assert(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 6u8), k) == spec_mem_i16(s0.mem, ea0, k));
            assert(spec_mem_i16(s0.mem, ea0, k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k - 8);
            assert(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 7u8), k - 8) == spec_mem_i16(s0.mem, ea1, k - 8));
            assert(spec_mem_i16(s0.mem, ea1, k - 8) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8));
        }
    };
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }) + 8)
    ) by {
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s2.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x31u8, k);
        if k < 8 {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k + 8);
            assert(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 6u8), k + 8) == spec_mem_i16(s0.mem, ea0, k + 8));
            assert(spec_mem_i16(s0.mem, ea0, k + 8) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8));
        } else {
            lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k);
            assert(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 7u8), k) == spec_mem_i16(s0.mem, ea1, k));
            assert(spec_mem_i16(s0.mem, ea1, k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16));
        }
    };
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
            == ZETAS_MONT_HS@[31 - (2 * (iter as int) + (if k < 8 { 0int } else { 1int }))]
    ) by {
        lemma_ymm_mem_load_i16_inv(s0.mem, ea_z, k);
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s0.mem, r8_ptr, (iter * 16) as int + k));
        let az = ((r8_ptr as int) + ((iter * 16) as int + k) * 2) as u64;
        assert(s0.mem[az] == s_entry.mem[az] && s0.mem[(az + 1u64) as u64] == s_entry.mem[(az + 1u64) as u64]);
        assert(spec_mem_i16(s0.mem, r8_ptr, (iter * 16) as int + k) == spec_mem_i16(s_entry.mem, r8_ptr, (iter * 16) as int + k));
        lemma_layer_tables_prop((iter * 16) as int + k);
    };
    s5
}

/// Layer 4 helper (steps 17..25): `vperm2i128`, store, advance `rdi`/`rsi`, `cmp`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l4_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s17: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s25: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 8 <= exts.len(),
        s17.regs.len() == 128 && s17.ymm.len() == 512, s17.rip == code_base.wrapping_add(0x01eau64),
        spec_perms_eq(s_entry, s17),
        spec_reg64(s17, REG_RCX) == f_ptr,
        spec_reg64(s17, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s17, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s17),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s17, 8) == Some(s25),
        s25.regs.len() == 128 && s25.ymm.len() == 512,
        s25.rip == if iter < 7 { code_base.wrapping_add(0x019bu64) } else { code_base.wrapping_add(0x0212u64) },
        spec_perms_eq(s_entry, s25),
        spec_reg64(s25, REG_RCX) == f_ptr,
        spec_reg64(s25, REG_RDX) == spec_reg64(s17, REG_RDX),
        spec_reg64(s25, REG_R8) == spec_reg64(s17, REG_R8),
        spec_reg64(s25, REG_RSP) == spec_reg64(s17, REG_RSP),
        spec_inv_gprs_eq(s17, s25),
        spec_reg64(s25, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s25, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_mlkem_const_ymms(s25),
        spec_mem_eq_outside(s17.mem, s25.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
        ),
        forall|k: int| 8 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 16) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_inv_l4_code(code);
    assert(code[0x01ea] == 0xc4u8 && code[0x01eb] == 0xc3u8 && code[0x01ec] == 0x3du8 && code[0x01ed] == 0x46u8 && code[0x01ee] == 0xf1u8 && code[0x01ef] == 0x20u8);
    assert(code[0x01f0] == 0xc4u8 && code[0x01f1] == 0xc3u8 && code[0x01f2] == 0x3du8 && code[0x01f3] == 0x46u8 && code[0x01f4] == 0xf9u8 && code[0x01f5] == 0x31u8);
    assert(code[0x01f6] == 0xc5u8 && code[0x01f7] == 0xfeu8 && code[0x01f8] == 0x7fu8 && code[0x01f9] == 0x34u8 && code[0x01fa] == 0x31u8);
    assert(code[0x01fb] == 0xc5u8 && code[0x01fc] == 0xfeu8 && code[0x01fd] == 0x7fu8 && code[0x01fe] == 0x7cu8 && code[0x01ff] == 0x31u8 && code[0x0200] == 0x20u8);
    lemma_mem_range_rws_subrange(s17, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s17, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x3du8 == (((8u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    lemma_decode_vperm2i128_rr(code, 0x01ea, s17.rip, 6u8, 8u8, 9u8, 0x20u8);
    let s18 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 0) as int], s17, 6usize, 6u8, 8u8, 9u8, 0x20u8);
    lemma_exec_one(code, code_base, exts, idx, s17, s18);
    lemma_decode_vperm2i128_rr(code, 0x01f0, s18.rip, 7u8, 8u8, 9u8, 0x31u8);
    let s19 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 1) as int], s18, 6usize, 7u8, 8u8, 9u8, 0x31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s18, s19, 1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x01f6, s19.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s19, REG_RCX, REG_RSI, 0i64, s19.rip.wrapping_add(5u64));
    let s20 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s19, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s19, s20, 2);
    lemma_decode_vex2_vmovdqu_sib(code, 0x01fb, s20.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp_inv(s20, REG_RCX, REG_RSI, 32i64, s20.rip.wrapping_add(6u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s20, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s20, s21, 3);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0201, s21.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s22 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s21, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s22, REG_RDI) == ((iter + 1) * 32) as u64) by {
        assert((spec_reg64(s22, REG_RDI) as nat) + b2n(s22.flags.cf) * p64() == (spec_reg64(s21, REG_RDI) as nat) + 32);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s22, REG_RSI) == (iter * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s21, s22, 4);
    lemma_decode_alu_ri64_s8(code, 0x0205, s22.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s23 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s22, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_inv_gprs_eq(s17, s23)) by {
        assert(spec_inv_gprs_eq(s17, s21) && spec_inv_gprs_eq(s21, s22) && spec_inv_gprs_eq(s22, s23));
    };
    assert(spec_reg64(s23, REG_RSI) == ((iter + 1) * 64) as u64) by {
        assert((spec_reg64(s23, REG_RSI) as nat) + b2n(s23.flags.cf) * p64() == (spec_reg64(s22, REG_RSI) as nat) + 64);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
    };
    assert(spec_reg64(s23, REG_RCX) == f_ptr && spec_reg64(s23, REG_RDX) == spec_reg64(s17, REG_RDX)
        && spec_reg64(s23, REG_R8) == spec_reg64(s17, REG_R8) && spec_reg64(s23, REG_RSP) == spec_reg64(s17, REG_RSP)
        && spec_reg64(s23, REG_RDI) == ((iter + 1) * 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s17, s22, s23, 5);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0209, s23.rip, REG_RSI, 7u8, 0x0200u32);
    let s24 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 6) as int], s23, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s24.flags.cf == (spec_reg64(s23, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s23, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s17, s23, s24, 6);
    lemma_decode_jb_rel8(code, 0x0210, s24.rip, 0x89u8);
    assert(spec_sext_u8_to_u64(0x89u8) == 0xffff_ffff_ffff_ff89u64) by (bit_vector);
    assert(s24.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff89u64) == code_base.wrapping_add(0x019bu64));
    let s25 = lemma_step_jb(code, code_base, exts[(idx + 7) as int], s24, 2usize, code_base.wrapping_add(0x019bu64));
    lemma_exec_snoc(code, code_base, exts, idx, s17, s24, s25, 7);

    assert(spec_read_ymm_concrete(s18.ymm, 6u8) == spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x20u8));
    assert(spec_read_ymm_concrete(s19.ymm, 6u8) == spec_read_ymm_concrete(s18.ymm, 6u8));
    assert(spec_read_ymm_concrete(s19.ymm, 7u8) == spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x31u8));
    assert(spec_read_ymm_concrete(s20.ymm, 7u8) == spec_read_ymm_concrete(s19.ymm, 7u8));
    assert(s25.mem == s21.mem);
    assert forall|k: int| 0 <= k < 8 implies (
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
        && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
    ) by {
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x20u8, k);
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x20u8, k + 8);
        lemma_ymm_mem_store_i16_inv(s20.mem, ea0, spec_read_ymm_concrete(s19.ymm, 6u8), k);
        lemma_ymm_mem_store_i16_inv(s20.mem, ea0, spec_read_ymm_concrete(s19.ymm, 6u8), k + 8);
        assert(spec_mem_i16(s20.mem, ea0, k) == spec_mem_i16(s20.mem, f_ptr, (iter * 32) as int + k));
        assert(spec_mem_i16(s20.mem, ea0, k + 8) == spec_mem_i16(s20.mem, f_ptr, (iter * 32) as int + k + 8));
        lemma_mem_i16_eq_outside_inv(s20.mem, s21.mem, ea1, 32, f_ptr, (iter * 32) as int + k);
        lemma_mem_i16_eq_outside_inv(s20.mem, s21.mem, ea1, 32, f_ptr, (iter * 32) as int + k + 8);
    };
    assert forall|k: int| 8 <= k < 16 implies
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
    by {
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x31u8, k - 8);
        lemma_ymm_mem_store_i16_inv(s21.mem, ea1, spec_read_ymm_concrete(s20.ymm, 7u8), k - 8);
        assert(spec_mem_i16(s21.mem, ea1, k - 8) == spec_mem_i16(s21.mem, f_ptr, (iter * 32) as int + k + 8));
    };
    assert forall|k: int| 8 <= k < 16 implies
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 16) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
    by {
        lemma_vperm2i128_i16_inv(spec_read_ymm_concrete(s17.ymm, 8u8), spec_read_ymm_concrete(s17.ymm, 9u8), 0x31u8, k);
        lemma_ymm_mem_store_i16_inv(s21.mem, ea1, spec_read_ymm_concrete(s20.ymm, 7u8), k);
        assert(spec_mem_i16(s21.mem, ea1, k) == spec_mem_i16(s21.mem, f_ptr, (iter * 32) as int + k + 16));
    };
    s25
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l4_math_lane(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, q: int, r: int)
    requires
        0 <= q < 16, 0 <= r < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        -1800 <= spec_mem_i16(mem0, f_ptr, q * 16 + r) as int && spec_mem_i16(mem0, f_ptr, q * 16 + r) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, q * 16 + r) as int) % 3329 == f_in[q * 16 + r] as int,
        -1800 <= spec_mem_i16(mem0, f_ptr, q * 16 + r + 8) as int && spec_mem_i16(mem0, f_ptr, q * 16 + r + 8) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, q * 16 + r + 8) as int) % 3329 == f_in[q * 16 + r + 8] as int,
        spec_mem_i16(mem25, f_ptr, q * 16 + r) == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, q * 16 + r).wrapping_add(spec_mem_i16(mem0, f_ptr, q * 16 + r + 8))),
        spec_mem_i16(mem25, f_ptr, q * 16 + r + 8) == spec_mont_i16(spec_mem_i16(mem0, f_ptr, q * 16 + r + 8).wrapping_sub(spec_mem_i16(mem0, f_ptr, q * 16 + r)), ZETAS_MONT_HS@[31 - q]),
    ensures
        -1800 <= spec_mem_i16(mem25, f_ptr, q * 16 + r) as int && spec_mem_i16(mem25, f_ptr, q * 16 + r) as int <= 1800,
        (spec_mem_i16(mem25, f_ptr, q * 16 + r) as int) % 3329 == spec_inv_layer_fn(f_in, 8, 31, q * 16 + r) as int,
        -1800 <= spec_mem_i16(mem25, f_ptr, q * 16 + r + 8) as int && spec_mem_i16(mem25, f_ptr, q * 16 + r + 8) as int <= 1800,
        (spec_mem_i16(mem25, f_ptr, q * 16 + r + 8) as int) % 3329 == spec_inv_layer_fn(f_in, 8, 31, q * 16 + r + 8) as int,
{
    let m0 = q * 16 + r;
    let m1 = m0 + 8;
    let z_idx = 31 - q;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m0, 16, q, r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m1, 16, q, r + 8);
    lemma_zetas_mont_prop(z_idx);
    lemma_inv_bfly_lane_math(spec_mem_i16(mem0, f_ptr, m0), spec_mem_i16(mem0, f_ptr, m1), ZETAS_MONT_HS@[z_idx], f_in[m0], f_in[m1], spec_zeta(z_idx), 1800);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_inv_l4_math(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] spec_mem_i16(mem25, f_ptr, (iter * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8)))
            && spec_mem_i16(mem25, f_ptr, (iter * 32) as int + k + 8)
                == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k)), ZETAS_MONT_HS@[31 - 2 * (iter as int)])
        ),
        forall|k: int| 8 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem25, f_ptr, (iter * 32) as int + k + 8)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 16)))
            && spec_mem_i16(mem25, f_ptr, (iter * 32) as int + k + 16)
                == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 16).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8)), ZETAS_MONT_HS@[31 - (2 * (iter as int) + 1)])
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 8, 31, m) as int
        ),
{
    assert forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int implies (
        -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
        && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 8, 31, m) as int
    ) by {
        let d = m - (iter * 32) as int;
        if d < 16 {
            let r = d % 8;
            let _ = spec_mem_i16(mem25, f_ptr, (iter * 32) as int + r);
            lemma_inv_l4_math_lane(mem0, mem25, f_ptr, f_in, 2 * (iter as int), r);
        } else {
            let r = (d - 16) % 8;
            let _ = spec_mem_i16(mem25, f_ptr, (iter * 32) as int + (r + 8) + 8);
            lemma_inv_l4_math_lane(mem0, mem25, f_ptr, f_in, 2 * (iter as int) + 1, r);
        }
    };
}

/// Layer 4 (`len=8`, `i=31..16`, `8 * 25 = 200` steps after `xor rsi; xor rdi`, `0x019b..0x0212`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l4_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + (8 - iter) * 25 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x019bu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_INV_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == (if m < (iter * 32) as int { spec_inv_layer_fn(f_in, 8, 31, m) } else { f_in[m] }) as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 25) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x0212u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 8, 31, 0).0, -1800, 1800),
    decreases 8 - iter,
{
    let s5 = lemma_inv_l4_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r8_ptr, iter);
    let s17 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 5, s5, 0x01b8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s17, 5, 12);
    let s25 = lemma_inv_l4_p2(code, code_base, exts, idx + 17, s_entry, s17, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s17, s25, 17, 8);
    assert(s5.mem == s0.mem && s17.mem == s0.mem);
    assert forall|k: int| 0 <= k < 8 implies (
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8)))
        && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8)
            == spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k)), ZETAS_MONT_HS@[31 - 2 * (iter as int)])
    ) by {
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k) == ZETAS_MONT_HS@[31 - 2 * (iter as int)]);
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k));
    };
    assert forall|k: int| 8 <= k < 16 implies (
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16)))
        && spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 16)
            == spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8)), ZETAS_MONT_HS@[31 - (2 * (iter as int) + 1)])
    ) by {
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k) == ZETAS_MONT_HS@[31 - (2 * (iter as int) + 1)]);
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 8u8), k));
        assert(spec_mem_i16(s25.mem, f_ptr, (iter * 32) as int + k + 16) == spec_ymm_i16(spec_read_ymm_concrete(s17.ymm, 9u8), k));
    };
    lemma_inv_l4_math(s0.mem, s25.mem, f_ptr, f_in, iter);
    assert forall|m: int| 0 <= m < 256 implies (
        -1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == (if m < ((iter + 1) * 32) as int { spec_inv_layer_fn(f_in, 8, 31, m) } else { f_in[m] }) as int
    ) by {
        if m < (iter * 32) as int || m >= ((iter + 1) * 32) as int {
            lemma_mem_i16_eq_outside_inv(s0.mem, s25.mem, (f_ptr + (iter * 64) as u64) as u64, 64, f_ptr, m);
        }
    };
    if iter == 7 {
        lemma_inv_blocks_pointwise(f_in, f_in, 8, 31, 31, 0);
        lemma_inv_layer_spec_canon(f_in, 8, 31);
        let f_res = spec_inv_blocks(f_in, 8, 31, 0).0;
        assert(spec_inv_repr(s25.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 8, 31, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 8, 31, m));
            };
        };
        s25
    } else {
        let s_end = lemma_inv_l4_loop(code, code_base, exts, idx + 25, s_entry, s25, f_ptr, r8_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s25, s_end, 25, ((7 - iter) * 25) as nat);
        s_end
    }
}

/// Layer 3 helper (steps 0..8): broadcast twiddle `ymm2`, compute `rax = f_ptr + rdi*64`, load `ymm0`/`ymm1`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l3_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, rdi: nat,
) -> (s8: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 8, idx + 8 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0215u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s8),
        s8.regs.len() == 128 && s8.ymm.len() == 512, s8.rip == code_base.wrapping_add(0x0238u64),
        s8.mem == s0.mem, spec_perms_eq(s_entry, s8),
        spec_reg64(s8, REG_RCX) == f_ptr, spec_reg64(s8, REG_RDX) == z_ptr,
        spec_reg64(s8, REG_RDI) == rdi as u64,
        spec_reg64(s8, REG_RAX) == (f_ptr + (rdi * 64) as u64) as u64,
        spec_reg64(s8, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s8),
        spec_mlkem_const_ymms(s8),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + 16 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 2u8), k) == ZETAS_MONT_HS@[15 - rdi as int]
        ),
{
    let zi = 15 - rdi as int;
    let ea_z = (z_ptr + (zi * 2) as u64) as u64;
    let ea0 = (f_ptr + (rdi * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_inv_l3_code(code);
    assert(code[0x021f] == 0xc4u8 && code[0x0220] == 0xe2u8 && code[0x0221] == 0x7du8 && code[0x0222] == 0x79u8 && code[0x0223] == 0x14u8 && code[0x0224] == 0x42u8);
    assert(code[0x022f] == 0xc5u8 && code[0x0230] == 0xfeu8 && code[0x0231] == 0x6fu8 && code[0x0232] == 0x00u8);
    assert(code[0x0233] == 0xc5u8 && code[0x0234] == 0xfeu8 && code[0x0235] == 0x6fu8 && code[0x0236] == 0x48u8 && code[0x0237] == 0x20u8);
    assert(0x0fu8 == (0x000fu32 & 0xffu32) as u8 && 0x00u8 == ((0x000fu32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x000fu32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x000fu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x000fu32) == 15i64 && spec_sext_u32_to_u64(0x000fu32) == 15u64) by (bit_vector);
    lemma_decode_mov_r64_imm32_s(code, 0x0215, s0.rip, REG_RAX, 15u32);
    let s1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 7usize, Width::W64, true, REG_RAX, 15u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_alu_rr64(code, 0x021c, s1.rip, 0x29u8, AluOp::Sub, REG_RAX, REG_RDI);
    let s2 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s1, 3usize, AluOp::Sub, Width::W64, true, REG_RAX, Operand::Reg(REG_RDI), rdi as u64, None);
    assert(spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s2, REG_RDX) == z_ptr && spec_reg64(s2, REG_RDI) == rdi as u64 && spec_reg64(s2, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x021f, s2.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RAX, 1u8, 0i8, false);
    lemma_eval_addr_sib2_inv(s2, REG_RDX, REG_RAX, s2.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s2, z_ptr, 256, ea_z, 2);
    let s3 = lemma_step_vpbroadcastw_mem(code, code_base, exts[(idx + 2) as int], s2, 6usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RAX, 2u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_mov_rr64(code, 0x0225, s3.rip, REG_RAX, REG_RDI);
    let s4 = lemma_step_mov_rr64(code, code_base, exts[(idx + 3) as int], s3, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_shift_ri64(code, 0x0228, s4.rip, ShiftOp::Shl, 4u8, REG_RAX, 6u8, false);
    let s5 = lemma_step_shift_imm64(code, code_base, exts[(idx + 4) as int], s4, 4usize, ShiftOp::Shl, REG_RAX, 6u8);
    assert((rdi as u64) << 6u64 == (rdi * 64) as u64) by {
        let rv = rdi as u64;
        assert((rv << 6u64) == rv * 64u64) by (bit_vector) requires rv < 8u64;
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_alu_rr64(code, 0x022c, s5.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s5, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s5.regs, REG_RCX, Width::W64, true) == f_ptr);
    let s6 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s5, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s6, REG_RCX) == f_ptr && spec_reg64(s6, REG_RDX) == z_ptr && spec_reg64(s6, REG_RDI) == rdi as u64 && spec_reg64(s6, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_inv_gprs_eq(s0, s6)) by {
        assert(spec_inv_gprs_eq(s0, s1) && spec_inv_gprs_eq(s1, s2) && spec_inv_gprs_eq(s2, s3)
            && spec_inv_gprs_eq(s3, s4) && spec_inv_gprs_eq(s4, s5) && spec_inv_gprs_eq(s5, s6));
    };
    lemma_mem_range_rws_subrange(s6, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s6, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x022f, s6.rip, false, 0u8, REG_RAX, 0i8, false);
    lemma_eval_addr_base_disp_inv(s6, REG_RAX, 0i64, s6.rip.wrapping_add(4u64));
    let s7 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 6) as int], s6, 4usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: None, disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x0233, s7.rip, false, 1u8, REG_RAX, 32i8, true);
    lemma_eval_addr_base_disp_inv(s7, REG_RAX, 32i64, s7.rip.wrapping_add(5u64));
    let s8 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 7) as int], s7, 5usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: None, disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);

    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + 16 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 2u8), k) == ZETAS_MONT_HS@[zi]
    ) by {
        lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k);
        assert(spec_read_ymm_concrete(s8.ymm, 0u8) == spec_read_ymm_concrete(s7.ymm, 0u8));
        assert(spec_read_ymm_concrete(s8.ymm, 2u8) == spec_read_ymm_concrete(s3.ymm, 2u8));
        assert(spec_mem_i16(s2.mem, z_ptr, zi) == spec_mem_i16(s_entry.mem, z_ptr, zi));
    };
    s8
}

/// Layer 3 helper (steps 20..25): store `ymm8`/`ymm9`, `inc rdi`, `cmp rdi, 8`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l3_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s20: SpecConcreteState, f_ptr: u64, rdi: nat,
) -> (s25: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 8, idx + 5 <= exts.len(),
        s20.regs.len() == 128 && s20.ymm.len() == 512, s20.rip == code_base.wrapping_add(0x026au64),
        spec_perms_eq(s_entry, s20),
        spec_reg64(s20, REG_RCX) == f_ptr,
        spec_reg64(s20, REG_RDI) == rdi as u64,
        spec_reg64(s20, REG_RAX) == (f_ptr + (rdi * 64) as u64) as u64,
        spec_mlkem_const_ymms(s20),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s20, 5) == Some(s25),
        s25.regs.len() == 128 && s25.ymm.len() == 512,
        s25.rip == if rdi < 7 { code_base.wrapping_add(0x0215u64) } else { code_base.wrapping_add(0x027cu64) },
        spec_perms_eq(s_entry, s25),
        spec_reg64(s25, REG_RCX) == f_ptr,
        spec_reg64(s25, REG_RDX) == spec_reg64(s20, REG_RDX),
        spec_reg64(s25, REG_RSP) == spec_reg64(s20, REG_RSP),
        spec_inv_gprs_eq(s20, s25),
        spec_reg64(s25, REG_RDI) == (rdi + 1) as u64,
        spec_mlkem_const_ymms(s25),
        spec_mem_eq_outside(s20.mem, s25.mem, (f_ptr + (rdi * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 8u8), k)
            && spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + 16 + k) == spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 9u8), k)
        ),
{
    let ea0 = (f_ptr + (rdi * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_inv_l3_code(code);
    assert(code[0x026a] == 0xc5u8 && code[0x026b] == 0x7eu8 && code[0x026c] == 0x7fu8 && code[0x026d] == 0x00u8);
    assert(code[0x026e] == 0xc5u8 && code[0x026f] == 0x7eu8 && code[0x0270] == 0x7fu8 && code[0x0271] == 0x48u8 && code[0x0272] == 0x20u8);
    lemma_mem_range_rws_subrange(s20, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s20, f_ptr, 512, ea1, 32);
    assert(0x7eu8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);

    lemma_decode_vex2_vmovdqu_base_disp(code, 0x026a, s20.rip, true, 8u8, REG_RAX, 0i8, false);
    lemma_eval_addr_base_disp_inv(s20, REG_RAX, 0i64, s20.rip.wrapping_add(4u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s20, 4usize, true, MemAddr { base: Some(REG_RAX), index: None, disp: 0i64, rip_rel: false }, 8u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s20, s21);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x026e, s21.rip, true, 9u8, REG_RAX, 32i8, true);
    lemma_eval_addr_base_disp_inv(s21, REG_RAX, 32i64, s21.rip.wrapping_add(5u64));
    let s22 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s21, 5usize, true, MemAddr { base: Some(REG_RAX), index: None, disp: 32i64, rip_rel: false }, 9u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s20, s21, s22, 1);
    lemma_decode_inc_r64(code, 0x0273, s22.rip, REG_RDI);
    let s23 = lemma_step_inc_r64(code, code_base, exts[(idx + 2) as int], s22, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s22.regs, REG_RDI, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s22.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s22, REG_RDI).wrapping_add(1u64));
    assert(spec_reg64(s23, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s23, REG_RCX) == f_ptr
        && spec_reg64(s23, REG_RDX) == spec_reg64(s20, REG_RDX)
        && spec_reg64(s23, REG_RSP) == spec_reg64(s20, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s20, s22, s23, 2);
    assert((7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0276, s23.rip, 7u8, AluOp::Cmp, REG_RDI, 8u8);
    assert(spec_sign_extend(8u64, Width::W8, Width::W64) == 8u64 && (8u64 & 0xffff_ffff_ffff_ffffu64) == 8u64) by (bit_vector);
    let s24 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s23, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(8u64), 8u64);
    assert(s24.flags.cf == (spec_reg64(s23, REG_RDI) < 8u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s23, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (8u64 & 0xffff_ffff_ffff_ffffu64) == 8u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s20, s23, s24, 3);
    lemma_decode_jb_rel8(code, 0x027a, s24.rip, 0x99u8);
    assert(spec_sext_u8_to_u64(0x99u8) == 0xffff_ffff_ffff_ff99u64) by (bit_vector);
    assert(s24.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff99u64) == code_base.wrapping_add(0x0215u64));
    let s25 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s24, 2usize, code_base.wrapping_add(0x0215u64));
    lemma_exec_snoc(code, code_base, exts, idx, s20, s24, s25, 4);

    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 8u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s21.mem, ea0, spec_read_ymm_concrete(s20.ymm, 8u8), k);
        lemma_mem_i16_eq_outside_inv(s21.mem, s22.mem, ea1, 32, f_ptr, (rdi * 32) as int + k);
        assert(s25.mem == s22.mem);
        assert(spec_mem_i16(s21.mem, ea0, k) == spec_mem_i16(s21.mem, f_ptr, (rdi * 32) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + 16 + k) == spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 9u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s22.mem, ea1, spec_read_ymm_concrete(s21.ymm, 9u8), k);
        assert(spec_read_ymm_concrete(s21.ymm, 9u8) == spec_read_ymm_concrete(s20.ymm, 9u8));
        assert(s25.mem == s22.mem);
        assert(spec_mem_i16(s22.mem, ea1, k) == spec_mem_i16(s22.mem, f_ptr, (rdi * 32) as int + 16 + k));
    };
    s25
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l3_math_lane(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat, k: int)
    requires
        rdi < 8, 0 <= k < 16,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        -1800 <= spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k) as int && spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k) as int) % 3329 == f_in[(rdi * 32) as int + k] as int,
        -1800 <= spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16) as int && spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16) as int) % 3329 == f_in[(rdi * 32) as int + k + 16] as int,
        spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k)
            == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16))),
        spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k + 16)
            == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16).wrapping_sub(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k)), ZETAS_MONT_HS@[15 - rdi as int]),
    ensures
        -1800 <= spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k) as int && spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k) as int <= 1800,
        (spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k) as int) % 3329 == spec_inv_layer_fn(f_in, 16, 15, (rdi * 32) as int + k) as int,
        -1800 <= spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k + 16) as int && spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k + 16) as int <= 1800,
        (spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k + 16) as int) % 3329 == spec_inv_layer_fn(f_in, 16, 15, (rdi * 32) as int + k + 16) as int,
{
    let zi = 15 - rdi as int;
    let m = (rdi * 32) as int + k;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 32, rdi as int, k);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 16, 32, rdi as int, k + 16);
    lemma_zetas_mont_prop(zi);
    lemma_inv_bfly_lane_math(spec_mem_i16(mem0, f_ptr, m), spec_mem_i16(mem0, f_ptr, m + 16), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 16], spec_zeta(zi), 1800);
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l3_math(mem0: Map<u64, u8>, mem25: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat)
    requires
        rdi < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16)))
            && spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k + 16)
                == spec_mont_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16).wrapping_sub(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k)), ZETAS_MONT_HS@[15 - rdi as int])
        ),
    ensures
        forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 16, 15, m) as int
        ),
{
    assert forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int implies (
        -1800 <= #[trigger] spec_mem_i16(mem25, f_ptr, m) as int && spec_mem_i16(mem25, f_ptr, m) as int <= 1800
        && (spec_mem_i16(mem25, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 16, 15, m) as int
    ) by {
        let d = m - (rdi * 32) as int;
        let k = if d < 16 { d } else { d - 16 };
        let _ = spec_mem_i16(mem25, f_ptr, (rdi * 32) as int + k);
        lemma_inv_l3_math_lane(mem0, mem25, f_ptr, f_in, rdi, k);
    };
}

/// Layer 3 (`len=16`, `i=15..8`, `8 * 25 = 200` steps after `xor rdi, rdi`, `0x0215..0x027c`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l3_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 8, idx + (8 - rdi) * 25 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0215u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == (if m < (rdi * 32) as int { spec_inv_layer_fn(f_in, 16, 15, m) } else { f_in[m] }) as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - rdi) * 25) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x027cu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr, spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 16, 15, 0).0, -1800, 1800),
    decreases 8 - rdi,
{
    let s8 = lemma_inv_l3_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, rdi);
    let s20 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 8, s8, 0x0238);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s20, 8, 12);
    let s25 = lemma_inv_l3_p2(code, code_base, exts, idx + 20, s_entry, s20, f_ptr, rdi);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + k)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16)))
        && spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + k + 16)
            == spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k)), ZETAS_MONT_HS@[15 - rdi as int])
    ) by {
        assert(spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s20.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s8.ymm, 2u8), k)));
    };
    lemma_inv_l3_math(s0.mem, s25.mem, f_ptr, f_in, rdi);
    assert forall|m: int| 0 <= m < 256 implies (
        -1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == (if m < ((rdi + 1) * 32) as int { spec_inv_layer_fn(f_in, 16, 15, m) } else { f_in[m] }) as int
    ) by {
        if m < (rdi * 32) as int || m >= ((rdi + 1) * 32) as int {
            lemma_mem_i16_eq_outside_inv(s0.mem, s25.mem, (f_ptr + (rdi * 64) as u64) as u64, 64, f_ptr, m);
        }
    };
    if rdi == 7 {
        lemma_inv_blocks_pointwise(f_in, f_in, 16, 15, 15, 0);
        lemma_inv_layer_spec_canon(f_in, 16, 15);
        let f_res = spec_inv_blocks(f_in, 16, 15, 0).0;
        assert(spec_inv_repr(s25.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 16, 15, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int && spec_mem_i16(s25.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s25.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 16, 15, m));
            };
        };
        s25
    } else {
        let s_end = lemma_inv_l3_loop(code, code_base, exts, idx + 25, s_entry, s25, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s25, s_end, 25, ((7 - rdi) * 25) as nat);
        s_end
    }
}

/// Layer 2 inner helper (steps 0..2): load `ymm0`/`ymm1` from `[rax+rsi]` and `[rax+rsi+64]`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l2_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2, idx + 2 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x029cu64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.mem == s0.mem, s2.flags == s0.flags,
        s2.ymm.len() == 512, s2.rip == code_base.wrapping_add(0x02a7u64),
        spec_perms_eq(s_blk, s2),
        spec_mlkem_const_ymms(s2),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int]
        ),
{
    let blk_base = (f_ptr + (rdi * 128) as u64) as u64;
    let ea0 = (blk_base + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 64) as u64;
    lemma_inv_l2_inner_code(code);
    assert(code[0x029c] == 0xc5u8 && code[0x029d] == 0xfeu8 && code[0x029e] == 0x6fu8 && code[0x029f] == 0x04u8 && code[0x02a0] == 0x30u8);
    assert(code[0x02a1] == 0xc5u8 && code[0x02a2] == 0xfeu8 && code[0x02a3] == 0x6fu8 && code[0x02a4] == 0x4cu8 && code[0x02a5] == 0x30u8 && code[0x02a6] == 0x40u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x029c, s0.rip, false, 0u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RAX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x02a1, s1.rip, false, 1u8, REG_RAX, REG_RSI, 64i8, true);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RAX, REG_RSI, 64i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 64i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int]
    ) by {
        lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k);
    };
    s2
}

/// Layer 2 inner helper (steps 14..19): store `ymm8`/`ymm9`, `add rsi, 32`, `cmp rsi, 64`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l2_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s14: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s19: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2, idx + 5 <= exts.len(),
        s14.regs.len() == 128 && s14.ymm.len() == 512, s14.rip == code_base.wrapping_add(0x02d9u64),
        spec_perms_eq(s_blk, s14),
        spec_reg64(s14, REG_RCX) == f_ptr,
        spec_reg64(s14, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s14, REG_RDI) == rdi as u64,
        spec_reg64(s14, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s14, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s14, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s14),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s14, 5) == Some(s19),
        s19.regs.len() == 128 && s19.ymm.len() == 512,
        s19.rip == if iter < 1 { code_base.wrapping_add(0x029cu64) } else { code_base.wrapping_add(0x02eeu64) },
        spec_perms_eq(s_blk, s19),
        spec_reg64(s19, REG_RCX) == f_ptr,
        spec_reg64(s19, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s19, REG_RDI) == rdi as u64,
        spec_reg64(s19, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s19, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s19, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_inv_gprs_eq(s14, s19),
        spec_mlkem_const_ymms(s19),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int],
        forall|a: u64|
            !(((f_ptr + (rdi * 128 + iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 128 + iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (rdi * 128 + iter * 32 + 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 128 + iter * 32 + 64) as u64) as nat) + 32)
                ==> #[trigger] s19.mem[a] == s14.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
            && spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
        ),
{
    let blk_base = (f_ptr + (rdi * 128) as u64) as u64;
    let ea0 = (blk_base + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 64) as u64;
    lemma_inv_l2_inner_code(code);
    assert(code[0x02d9] == 0xc5u8 && code[0x02da] == 0x7eu8 && code[0x02db] == 0x7fu8 && code[0x02dc] == 0x04u8 && code[0x02dd] == 0x30u8);
    assert(code[0x02de] == 0xc5u8 && code[0x02df] == 0x7eu8 && code[0x02e0] == 0x7fu8 && code[0x02e1] == 0x4cu8 && code[0x02e2] == 0x30u8 && code[0x02e3] == 0x40u8);
    lemma_mem_range_rws_subrange(s14, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s14, f_ptr, 512, ea1, 32);
    assert(0x7eu8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x02d9, s14.rip, true, 8u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s14, REG_RAX, REG_RSI, 0i64, s14.rip.wrapping_add(5u64));
    let s15 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s14, 5usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 8u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s14, s15);
    lemma_decode_vex2_vmovdqu_sib(code, 0x02de, s15.rip, true, 9u8, REG_RAX, REG_RSI, 64i8, true);
    lemma_eval_addr_sib1_disp_inv(s15, REG_RAX, REG_RSI, 64i64, s15.rip.wrapping_add(6u64));
    let s16 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s15, 6usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 64i64, rip_rel: false }, 9u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s14, s15, s16, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x02e4, s16.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s17 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s16, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s17, REG_RCX) == f_ptr && spec_reg64(s17, REG_RDX) == spec_reg64(s_blk, REG_RDX)
        && spec_reg64(s17, REG_RDI) == rdi as u64 && spec_reg64(s17, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64
        && spec_reg64(s17, REG_RSP) == spec_reg64(s_blk, REG_RSP));
    assert(spec_inv_gprs_eq(s14, s17)) by { assert(spec_inv_gprs_eq(s14, s16) && spec_inv_gprs_eq(s16, s17)); };
    lemma_exec_snoc(code, code_base, exts, idx, s14, s16, s17, 2);
    lemma_decode_alu_ri64_s8(code, 0x02e8, s17.rip, 7u8, AluOp::Cmp, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64 && (0x40u64 & 0xffff_ffff_ffff_ffffu64) == 0x40u64) by (bit_vector);
    let s18 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s17, 4usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64);
    assert(s18.flags.cf == (spec_reg64(s17, REG_RSI) < 0x40u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s17, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x40u64 & 0xffff_ffff_ffff_ffffu64) == 0x40u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s14, s17, s18, 3);
    lemma_decode_jb_rel8(code, 0x02ec, s18.rip, 0xaeu8);
    assert(spec_sext_u8_to_u64(0xaeu8) == 0xffff_ffff_ffff_ffaeu64) by (bit_vector);
    assert(s18.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffaeu64) == code_base.wrapping_add(0x029cu64));
    let s19 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s18, 2usize, code_base.wrapping_add(0x029cu64));
    lemma_exec_snoc(code, code_base, exts, idx, s14, s18, s19, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s15.mem, ea0, spec_read_ymm_concrete(s14.ymm, 8u8), k);
        lemma_mem_i16_eq_outside_inv(s15.mem, s16.mem, ea1, 32, f_ptr, (rdi * 64 + iter * 16) as int + k);
        assert(s19.mem == s16.mem);
        assert(spec_mem_i16(s15.mem, ea0, k) == spec_mem_i16(s15.mem, f_ptr, (rdi * 64 + iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s16.mem, ea1, spec_read_ymm_concrete(s15.ymm, 9u8), k);
        assert(spec_read_ymm_concrete(s15.ymm, 9u8) == spec_read_ymm_concrete(s14.ymm, 9u8));
        assert(s19.mem == s16.mem);
        assert(spec_mem_i16(s16.mem, ea1, k) == spec_mem_i16(s16.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k));
    };
    s19
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l2_math(mem_blk: Map<u64, u8>, mem19: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat)
    requires
        rdi < 4 && iter < 2,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 64) as int <= m < ((rdi + 1) * 64) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem_blk, f_ptr, m) as int && spec_mem_i16(mem_blk, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem_blk, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_add(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k + 32)))
            && spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32)
                == spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k + 32).wrapping_sub(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k)), ZETAS_MONT_HS@[7 - rdi as int])
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1800 <= #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int && spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int <= 1800
            && (spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, (rdi * 64 + iter * 16) as int + k) as int
            && -1800 <= spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int && spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int <= 1800
            && (spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, (rdi * 64 + iter * 16) as int + k + 32) as int
        ),
{
    let zi = 7 - rdi as int;
    lemma_zetas_mont_prop(zi);
    assert forall|k: int| 0 <= k < 16 implies (
        -1800 <= #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int && spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int <= 1800
        && (spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, (rdi * 64 + iter * 16) as int + k) as int
        && -1800 <= spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int && spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int <= 1800
        && (spec_mem_i16(mem19, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, (rdi * 64 + iter * 16) as int + k + 32) as int
    ) by {
        let m = (rdi * 64 + iter * 16) as int + k;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 64, rdi as int, (iter * 16) as int + k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 32, 64, rdi as int, (iter * 16) as int + k + 32);
        lemma_inv_bfly_lane_math(spec_mem_i16(mem_blk, f_ptr, m), spec_mem_i16(mem_blk, f_ptr, m + 32), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 32], spec_zeta(zi), 1800);
    };
}

/// Layer 2 (`len=32`, `i=7..4`, `4*(7 + 2*19 + 3) = 192` steps after `xor rdi, rdi`, `0x027f..0x02f7`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l2_inner(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2, idx + (2 - iter) * 19 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x029cu64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s_blk, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 64) as int <= m < ((rdi + 1) * 64) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(s_blk.mem, f_ptr, m) as int && spec_mem_i16(s_blk.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s_blk.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        spec_mem_eq_outside(s_blk.mem, s0.mem, (f_ptr + (rdi * 128) as u64) as u64, 128),
        forall|m: int| 0 <= m < 256 ==> ({
            let om = m - (rdi * 64) as int;
            if 0 <= om < (iter * 16) as int || 32 <= om < 32 + (iter * 16) as int {
                -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, m) as int
            } else { #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((2 - iter) * 19) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x02eeu64),
        spec_perms_eq(s_blk, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr, spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RDI) == rdi as u64,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_blk.mem, s_out.mem, (f_ptr + (rdi * 128) as u64) as u64, 128),
        forall|m: int| 0 <= m < 256 ==> (
            if (rdi * 64) as int <= m < ((rdi + 1) * 64) as int {
                -1800 <= #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) as int && spec_mem_i16(s_out.mem, f_ptr, m) as int <= 1800
                && (spec_mem_i16(s_out.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, m) as int
            } else { #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
        ),
    decreases 2 - iter,
{
    let s2 = lemma_inv_l2_p1(code, code_base, exts, idx, s_blk, s0, f_ptr, rdi, iter);
    let s14 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 2, s2, 0x02a7);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 2u8), k) == ZETAS_MONT_HS@[7 - rdi as int] by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s14.ymm, 2u8) == spec_read_ymm_concrete(s2.ymm, 2u8));
    };
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s14, 2, 12);
    let s19 = lemma_inv_l2_p2(code, code_base, exts, idx + 14, s_blk, s14, f_ptr, rdi, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s14, s19, 14, 5);
    assert(s2.mem == s0.mem && s14.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + k) == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_add(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32)))
        && spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32) == spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32).wrapping_sub(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)), ZETAS_MONT_HS@[7 - rdi as int])
    ) by {
        let m = (rdi * 64 + iter * 16) as int + k;
        assert(spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m));
        assert(spec_mem_i16(s0.mem, f_ptr, m + 32) == spec_mem_i16(s_blk.mem, f_ptr, m + 32));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k)));
    };
    lemma_inv_l2_math(s_blk.mem, s19.mem, f_ptr, f_in, rdi, iter);
    assert forall|m: int| 0 <= m < 256 implies ({
        let om = m - (rdi * 64) as int;
        if 0 <= om < ((iter + 1) * 16) as int || 32 <= om < 32 + ((iter + 1) * 16) as int {
            -1800 <= #[trigger] spec_mem_i16(s19.mem, f_ptr, m) as int && spec_mem_i16(s19.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s19.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 32, 7, m) as int
        } else { #[trigger] spec_mem_i16(s19.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
    }) by {
        let om = m - (rdi * 64) as int;
        let in_ea0 = (iter * 16) as int <= om && om < ((iter + 1) * 16) as int;
        let in_ea1 = 32 + (iter * 16) as int <= om && om < 32 + ((iter + 1) * 16) as int;
        let in_new = in_ea0 || in_ea1;
        let in_done = (0 <= om && om < ((iter + 1) * 16) as int) || (32 <= om && om < 32 + ((iter + 1) * 16) as int);
        if !in_new {
            let a0 = ((f_ptr as int) + m * 2) as u64;
            let a1 = (a0 + 1u64) as u64;
            assert(s19.mem[a0] == s14.mem[a0] && s19.mem[a1] == s14.mem[a1]);
            assert(spec_mem_i16(s19.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
        } else if in_ea0 {
            let _ = spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + (om - (iter * 16) as int));
        } else {
            let _ = spec_mem_i16(s19.mem, f_ptr, (rdi * 64 + iter * 16) as int + (om - 32 - (iter * 16) as int));
        }
        assert(in_done || !in_new);
    };
    if iter == 1 { s19 } else {
        let s_end = lemma_inv_l2_inner(code, code_base, exts, idx + 19, s_blk, s19, f_ptr, z_ptr, f_in, rdi, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s19, s_end, 19, ((1 - iter) * 19) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l2_outer(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 4, idx + (4 - rdi) * 48 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x027fu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == (if m < (rdi * 64) as int { spec_inv_layer_fn(f_in, 32, 7, m) } else { f_in[m] }) as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((4 - rdi) * 48) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x02f7u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr, spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 32, 7, 0).0, -1800, 1800),
    decreases 4 - rdi,
{
    let zi = 7 - rdi as int;
    let ea_z = (z_ptr + (zi * 2) as u64) as u64;
    lemma_inv_l2_outer_code(code);
    assert(code[0x0289] == 0xc4u8 && code[0x028a] == 0xe2u8 && code[0x028b] == 0x7du8 && code[0x028c] == 0x79u8 && code[0x028d] == 0x14u8 && code[0x028e] == 0x42u8);
    assert(0x07u8 == (0x0007u32 & 0xffu32) as u8 && 0x00u8 == ((0x0007u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0007u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0007u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0007u32) == 7i64 && spec_sext_u32_to_u64(0x0007u32) == 7u64) by (bit_vector);
    lemma_decode_mov_r64_imm32_s(code, 0x027f, s0.rip, REG_RAX, 7u32);
    let s1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 7usize, Width::W64, true, REG_RAX, 7u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_alu_rr64(code, 0x0286, s1.rip, 0x29u8, AluOp::Sub, REG_RAX, REG_RDI);
    let s2 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s1, 3usize, AluOp::Sub, Width::W64, true, REG_RAX, Operand::Reg(REG_RDI), rdi as u64, None);
    assert(spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s2, REG_RDX) == z_ptr && spec_reg64(s2, REG_RDI) == rdi as u64 && spec_reg64(s2, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x0289, s2.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RAX, 1u8, 0i8, false);
    lemma_eval_addr_sib2_inv(s2, REG_RDX, REG_RAX, s2.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s2, z_ptr, 256, ea_z, 2);
    let s3 = lemma_step_vpbroadcastw_mem(code, code_base, exts[(idx + 2) as int], s2, 6usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RAX, 2u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_mov_rr64(code, 0x028f, s3.rip, REG_RAX, REG_RDI);
    let s4 = lemma_step_mov_rr64(code, code_base, exts[(idx + 3) as int], s3, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_shift_ri64(code, 0x0292, s4.rip, ShiftOp::Shl, 4u8, REG_RAX, 7u8, false);
    let s5 = lemma_step_shift_imm64(code, code_base, exts[(idx + 4) as int], s4, 4usize, ShiftOp::Shl, REG_RAX, 7u8);
    assert((rdi as u64) << 7u64 == (rdi * 128) as u64) by {
        let rv = rdi as u64;
        assert((rv << 7u64) == rv * 128u64) by (bit_vector) requires rv < 4u64;
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_alu_rr64(code, 0x0296, s5.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s5, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s5.regs, REG_RCX, Width::W64, true) == f_ptr);
    let s6 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s5, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s6, REG_RCX) == f_ptr && spec_reg64(s6, REG_RDX) == z_ptr && spec_reg64(s6, REG_RDI) == rdi as u64 && spec_reg64(s6, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_inv_gprs_eq(s0, s6)) by {
        assert(spec_inv_gprs_eq(s0, s1) && spec_inv_gprs_eq(s1, s2) && spec_inv_gprs_eq(s2, s3)
            && spec_inv_gprs_eq(s3, s4) && spec_inv_gprs_eq(s4, s5) && spec_inv_gprs_eq(s5, s6));
    };
    lemma_decode_alu_rr64(code, 0x0299, s6.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s7 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s6, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s6, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k) == ZETAS_MONT_HS@[zi] by {
        assert(s7.ymm == s3.ymm);
        assert(spec_read_ymm_concrete(s7.ymm, 2u8) == spec_read_ymm_concrete(s3.ymm, 2u8));
        lemma_mem_i16_eq_outside_inv(s_entry.mem, s0.mem, f_ptr, 512, z_ptr, zi);
        assert(s2.mem == s0.mem);
        assert(spec_mem_i16(s2.mem, ea_z, 0) == spec_mem_i16(s_entry.mem, z_ptr, zi));
    };
    let s45 = lemma_inv_l2_inner(code, code_base, exts, idx + 7, s0, s7, f_ptr, z_ptr, f_in, rdi, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s45, 7, 38);

    lemma_decode_inc_r64(code, 0x02ee, s45.rip, REG_RDI);
    let s46 = lemma_step_inc_r64(code, code_base, exts[(idx + 45) as int], s45, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s45.regs, REG_RDI, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s45.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s45, REG_RDI).wrapping_add(1u64));
    assert(spec_reg64(s46, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s46, REG_RCX) == f_ptr
        && spec_reg64(s46, REG_RDX) == z_ptr && spec_reg64(s46, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s45, s46, 45);
    assert((7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x02f1, s46.rip, 7u8, AluOp::Cmp, REG_RDI, 4u8);
    assert(spec_sign_extend(4u64, Width::W8, Width::W64) == 4u64 && (4u64 & 0xffff_ffff_ffff_ffffu64) == 4u64) by (bit_vector);
    let s47 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 46) as int], s46, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(4u64), 4u64);
    assert(s47.flags.cf == (spec_reg64(s46, REG_RDI) < 4u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s46, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (4u64 & 0xffff_ffff_ffff_ffffu64) == 4u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s46, s47, 46);
    lemma_decode_jb_rel8(code, 0x02f5, s47.rip, 0x88u8);
    assert(spec_sext_u8_to_u64(0x88u8) == 0xffff_ffff_ffff_ff88u64) by (bit_vector);
    assert(s47.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff88u64) == code_base.wrapping_add(0x027fu64));
    let s48 = lemma_step_jb(code, code_base, exts[(idx + 47) as int], s47, 2usize, code_base.wrapping_add(0x027fu64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s47, s48, 47);

    assert forall|m: int| 0 <= m < 256 implies (
        -1800 <= #[trigger] spec_mem_i16(s48.mem, f_ptr, m) as int && spec_mem_i16(s48.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s48.mem, f_ptr, m) as int) % 3329 == (if m < ((rdi + 1) * 64) as int { spec_inv_layer_fn(f_in, 32, 7, m) } else { f_in[m] }) as int
    ) by {
        assert(s48.mem == s45.mem);
        if !((rdi * 64) as int <= m && m < ((rdi + 1) * 64) as int) {
            assert(spec_mem_i16(s45.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
        }
    };
    if rdi == 3 {
        lemma_inv_blocks_pointwise(f_in, f_in, 32, 7, 7, 0);
        lemma_inv_layer_spec_canon(f_in, 32, 7);
        let f_res = spec_inv_blocks(f_in, 32, 7, 0).0;
        assert(spec_inv_repr(s48.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 32, 7, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s48.mem, f_ptr, m) as int && spec_mem_i16(s48.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s48.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 32, 7, m));
            };
        };
        s48
    } else {
        let s_end = lemma_inv_l2_outer(code, code_base, exts, idx + 48, s_entry, s48, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s48, s_end, 48, ((3 - rdi) * 48) as nat);
        s_end
    }
}

/// Layer 1 inner helper (steps 0..2): load `ymm0`/`ymm1` from `[rax+rsi]` and `[rax+rsi+128]`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l1_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4, idx + 2 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0317u64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.mem == s0.mem, s2.flags == s0.flags,
        s2.ymm.len() == 512, s2.rip == code_base.wrapping_add(0x0325u64),
        spec_perms_eq(s_blk, s2),
        spec_mlkem_const_ymms(s2),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int]
        ),
{
    let blk_base = (f_ptr + (rdi * 256) as u64) as u64;
    let ea0 = (blk_base + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 128) as u64;
    lemma_inv_l1_inner_code(code);
    assert(code[0x0317] == 0xc5u8 && code[0x0318] == 0xfeu8 && code[0x0319] == 0x6fu8 && code[0x031a] == 0x04u8 && code[0x031b] == 0x30u8);
    assert(code[0x031c] == 0xc5u8 && code[0x031d] == 0xfeu8 && code[0x031e] == 0x6fu8 && code[0x031f] == 0x8cu8 && code[0x0320] == 0x30u8
        && code[0x0321] == 0x80u8 && code[0x0322] == 0x00u8 && code[0x0323] == 0x00u8 && code[0x0324] == 0x00u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x80u8 == (0x0080u32 & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0080u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0080u32) == 128i64 && spec_sext_u32_to_u64(0x0080u32) == 128u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0317, s0.rip, false, 0u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RAX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib_disp32_inv(code, 0x031c, s1.rip, false, 1u8, REG_RAX, REG_RSI, 128u32);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RAX, REG_RSI, 128i64, s1.rip.wrapping_add(9u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 9usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 128i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int]
    ) by {
        lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k);
    };
    s2
}

/// Layer 1 inner helper (steps 14..19): store `ymm8`/`ymm9`, `add rsi, 32`, `cmp rsi, 128`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l1_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s14: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s19: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4, idx + 5 <= exts.len(),
        s14.regs.len() == 128 && s14.ymm.len() == 512, s14.rip == code_base.wrapping_add(0x0357u64),
        spec_perms_eq(s_blk, s14),
        spec_reg64(s14, REG_RCX) == f_ptr,
        spec_reg64(s14, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s14, REG_RDI) == rdi as u64,
        spec_reg64(s14, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s14, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s14, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s14),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s14, 5) == Some(s19),
        s19.regs.len() == 128 && s19.ymm.len() == 512,
        s19.rip == if iter < 3 { code_base.wrapping_add(0x0317u64) } else { code_base.wrapping_add(0x0372u64) },
        spec_perms_eq(s_blk, s19),
        spec_reg64(s19, REG_RCX) == f_ptr,
        spec_reg64(s19, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s19, REG_RDI) == rdi as u64,
        spec_reg64(s19, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s19, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s19, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_inv_gprs_eq(s14, s19),
        spec_mlkem_const_ymms(s19),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int],
        forall|a: u64|
            !(((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) + 32)
                ==> #[trigger] s19.mem[a] == s14.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
            && spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
        ),
{
    let blk_base = (f_ptr + (rdi * 256) as u64) as u64;
    let ea0 = (blk_base + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 128) as u64;
    lemma_inv_l1_inner_code(code);
    assert(code[0x0357] == 0xc5u8 && code[0x0358] == 0x7eu8 && code[0x0359] == 0x7fu8 && code[0x035a] == 0x04u8 && code[0x035b] == 0x30u8);
    assert(code[0x035c] == 0xc5u8 && code[0x035d] == 0x7eu8 && code[0x035e] == 0x7fu8 && code[0x035f] == 0x8cu8 && code[0x0360] == 0x30u8
        && code[0x0361] == 0x80u8 && code[0x0362] == 0x00u8 && code[0x0363] == 0x00u8 && code[0x0364] == 0x00u8);
    lemma_mem_range_rws_subrange(s14, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s14, f_ptr, 512, ea1, 32);
    assert(0x7eu8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x80u8 == (0x0080u32 & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0080u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0080u32) == 128i64 && spec_sext_u32_to_u64(0x0080u32) == 128u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0357, s14.rip, true, 8u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s14, REG_RAX, REG_RSI, 0i64, s14.rip.wrapping_add(5u64));
    let s15 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s14, 5usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 8u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s14, s15);
    lemma_decode_vex2_vmovdqu_sib_disp32_inv(code, 0x035c, s15.rip, true, 9u8, REG_RAX, REG_RSI, 128u32);
    lemma_eval_addr_sib1_disp_inv(s15, REG_RAX, REG_RSI, 128i64, s15.rip.wrapping_add(9u64));
    let s16 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s15, 9usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 128i64, rip_rel: false }, 9u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s14, s15, s16, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0365, s16.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s17 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s16, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s17, REG_RCX) == f_ptr && spec_reg64(s17, REG_RDX) == spec_reg64(s_blk, REG_RDX)
        && spec_reg64(s17, REG_RDI) == rdi as u64 && spec_reg64(s17, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64
        && spec_reg64(s17, REG_RSP) == spec_reg64(s_blk, REG_RSP));
    assert(spec_inv_gprs_eq(s14, s17)) by { assert(spec_inv_gprs_eq(s14, s16) && spec_inv_gprs_eq(s16, s17)); };
    lemma_exec_snoc(code, code_base, exts, idx, s14, s16, s17, 2);
    assert((0x0080u64 & 0xffff_ffff_ffff_ffffu64) == 0x0080u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0369, s17.rip, REG_RSI, 7u8, 0x0080u32);
    let s18 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s17, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0080u64), 0x0080u64);
    assert(s18.flags.cf == (spec_reg64(s17, REG_RSI) < 0x0080u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s17, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0080u64 & 0xffff_ffff_ffff_ffffu64) == 0x0080u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s14, s17, s18, 3);
    lemma_decode_jb_rel8(code, 0x0370, s18.rip, 0xa5u8);
    assert(spec_sext_u8_to_u64(0xa5u8) == 0xffff_ffff_ffff_ffa5u64) by (bit_vector);
    assert(s18.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffa5u64) == code_base.wrapping_add(0x0317u64));
    let s19 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s18, 2usize, code_base.wrapping_add(0x0317u64));
    lemma_exec_snoc(code, code_base, exts, idx, s14, s18, s19, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s15.mem, ea0, spec_read_ymm_concrete(s14.ymm, 8u8), k);
        lemma_mem_i16_eq_outside_inv(s15.mem, s16.mem, ea1, 32, f_ptr, (rdi * 128 + iter * 16) as int + k);
        assert(s19.mem == s16.mem);
        assert(spec_mem_i16(s15.mem, ea0, k) == spec_mem_i16(s15.mem, f_ptr, (rdi * 128 + iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) == spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s16.mem, ea1, spec_read_ymm_concrete(s15.ymm, 9u8), k);
        assert(spec_read_ymm_concrete(s15.ymm, 9u8) == spec_read_ymm_concrete(s14.ymm, 9u8));
        assert(s19.mem == s16.mem);
        assert(spec_mem_i16(s16.mem, ea1, k) == spec_mem_i16(s16.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k));
    };
    s19
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l1_math(mem_blk: Map<u64, u8>, mem19: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat)
    requires
        rdi < 2 && iter < 4,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 128) as int <= m < ((rdi + 1) * 128) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(mem_blk, f_ptr, m) as int && spec_mem_i16(mem_blk, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem_blk, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_add(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k + 64)))
            && spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64)
                == spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k + 64).wrapping_sub(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k)), ZETAS_MONT_HS@[3 - rdi as int])
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1800 <= #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int && spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int <= 1800
            && (spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, (rdi * 128 + iter * 16) as int + k) as int
            && -1800 <= spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int && spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int <= 1800
            && (spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, (rdi * 128 + iter * 16) as int + k + 64) as int
        ),
{
    let zi = 3 - rdi as int;
    lemma_zetas_mont_prop(zi);
    assert forall|k: int| 0 <= k < 16 implies (
        -1800 <= #[trigger] spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int && spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int <= 1800
        && (spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, (rdi * 128 + iter * 16) as int + k) as int
        && -1800 <= spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int && spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int <= 1800
        && (spec_mem_i16(mem19, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, (rdi * 128 + iter * 16) as int + k + 64) as int
    ) by {
        let m = (rdi * 128 + iter * 16) as int + k;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 128, rdi as int, (iter * 16) as int + k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 64, 128, rdi as int, (iter * 16) as int + k + 64);
        lemma_inv_bfly_lane_math(spec_mem_i16(mem_blk, f_ptr, m), spec_mem_i16(mem_blk, f_ptr, m + 64), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 64], spec_zeta(zi), 1800);
    };
}

/// Layer 1 (`len=64`, `i=3..2`, `2*(7 + 4*19 + 3) = 172` steps after `xor rdi, rdi`, `0x02fa..0x037f`).
#[verifier::spinoff_prover]
proof fn lemma_inv_l1_inner(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4, idx + (4 - iter) * 19 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0317u64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s_blk, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 128) as int <= m < ((rdi + 1) * 128) as int ==> (
            -1800 <= #[trigger] spec_mem_i16(s_blk.mem, f_ptr, m) as int && spec_mem_i16(s_blk.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s_blk.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        spec_mem_eq_outside(s_blk.mem, s0.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|m: int| 0 <= m < 256 ==> ({
            let om = m - (rdi * 128) as int;
            if 0 <= om < (iter * 16) as int || 64 <= om < 64 + (iter * 16) as int {
                -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, m) as int
            } else { #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((4 - iter) * 19) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x0372u64),
        spec_perms_eq(s_blk, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr, spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RDI) == rdi as u64,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_blk.mem, s_out.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|m: int| 0 <= m < 256 ==> (
            if (rdi * 128) as int <= m < ((rdi + 1) * 128) as int {
                -1800 <= #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) as int && spec_mem_i16(s_out.mem, f_ptr, m) as int <= 1800
                && (spec_mem_i16(s_out.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, m) as int
            } else { #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
        ),
    decreases 4 - iter,
{
    let s2 = lemma_inv_l1_p1(code, code_base, exts, idx, s_blk, s0, f_ptr, rdi, iter);
    let s14 = lemma_step_invntt_bfly_ymm(code, code_base, exts, idx + 2, s2, 0x0325);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 2u8), k) == ZETAS_MONT_HS@[3 - rdi as int] by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s14.ymm, 2u8) == spec_read_ymm_concrete(s2.ymm, 2u8));
    };
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s14, 2, 12);
    let s19 = lemma_inv_l1_p2(code, code_base, exts, idx + 14, s_blk, s14, f_ptr, rdi, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s14, s19, 14, 5);
    assert(s2.mem == s0.mem && s14.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_add(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64)))
        && spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) == spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64).wrapping_sub(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)), ZETAS_MONT_HS@[3 - rdi as int])
    ) by {
        let m = (rdi * 128 + iter * 16) as int + k;
        assert(spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m));
        assert(spec_mem_i16(s0.mem, f_ptr, m + 64) == spec_mem_i16(s_blk.mem, f_ptr, m + 64));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 8u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k).wrapping_add(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k))));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s14.ymm, 9u8), k)
            == spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k).wrapping_sub(spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k)), spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k)));
    };
    lemma_inv_l1_math(s_blk.mem, s19.mem, f_ptr, f_in, rdi, iter);
    assert forall|m: int| 0 <= m < 256 implies ({
        let om = m - (rdi * 128) as int;
        if 0 <= om < ((iter + 1) * 16) as int || 64 <= om < 64 + ((iter + 1) * 16) as int {
            -1800 <= #[trigger] spec_mem_i16(s19.mem, f_ptr, m) as int && spec_mem_i16(s19.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s19.mem, f_ptr, m) as int) % 3329 == spec_inv_layer_fn(f_in, 64, 3, m) as int
        } else { #[trigger] spec_mem_i16(s19.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m) }
    }) by {
        let om = m - (rdi * 128) as int;
        let in_ea0 = (iter * 16) as int <= om && om < ((iter + 1) * 16) as int;
        let in_ea1 = 64 + (iter * 16) as int <= om && om < 64 + ((iter + 1) * 16) as int;
        let in_new = in_ea0 || in_ea1;
        let in_done = (0 <= om && om < ((iter + 1) * 16) as int) || (64 <= om && om < 64 + ((iter + 1) * 16) as int);
        if !in_new {
            let a0 = ((f_ptr as int) + m * 2) as u64;
            let a1 = (a0 + 1u64) as u64;
            assert(s19.mem[a0] == s14.mem[a0] && s19.mem[a1] == s14.mem[a1]);
            assert(spec_mem_i16(s19.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
        } else if in_ea0 {
            let _ = spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + (om - (iter * 16) as int));
        } else {
            let _ = spec_mem_i16(s19.mem, f_ptr, (rdi * 128 + iter * 16) as int + (om - 64 - (iter * 16) as int));
        }
        assert(in_done || !in_new);
    };
    if iter == 3 { s19 } else {
        let s_end = lemma_inv_l1_inner(code, code_base, exts, idx + 19, s_blk, s19, f_ptr, z_ptr, f_in, rdi, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s19, s_end, 19, ((3 - iter) * 19) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l1_outer(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        rdi < 2, idx + (2 - rdi) * 86 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x02fau64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == (if m < (rdi * 128) as int { spec_inv_layer_fn(f_in, 64, 3, m) } else { f_in[m] }) as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((2 - rdi) * 86) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x037fu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr, spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_inv_repr(s_out.mem, f_ptr, spec_inv_blocks(f_in, 64, 3, 0).0, -1800, 1800),
    decreases 2 - rdi,
{
    let zi = 3 - rdi as int;
    let ea_z = (z_ptr + (zi * 2) as u64) as u64;
    lemma_inv_l1_outer_code(code);
    assert(code[0x0304] == 0xc4u8 && code[0x0305] == 0xe2u8 && code[0x0306] == 0x7du8 && code[0x0307] == 0x79u8 && code[0x0308] == 0x14u8 && code[0x0309] == 0x42u8);
    assert(0x03u8 == (0x0003u32 & 0xffu32) as u8 && 0x00u8 == ((0x0003u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0003u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0003u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0003u32) == 3i64 && spec_sext_u32_to_u64(0x0003u32) == 3u64) by (bit_vector);
    lemma_decode_mov_r64_imm32_s(code, 0x02fa, s0.rip, REG_RAX, 3u32);
    let s1 = lemma_step_mov_ri(code, code_base, exts[idx as int], s0, 7usize, Width::W64, true, REG_RAX, 3u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_alu_rr64(code, 0x0301, s1.rip, 0x29u8, AluOp::Sub, REG_RAX, REG_RDI);
    let s2 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s1, 3usize, AluOp::Sub, Width::W64, true, REG_RAX, Operand::Reg(REG_RDI), rdi as u64, None);
    assert(spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s2, REG_RDX) == z_ptr && spec_reg64(s2, REG_RDI) == rdi as u64 && spec_reg64(s2, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x0304, s2.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RAX, 1u8, 0i8, false);
    lemma_eval_addr_sib2_inv(s2, REG_RDX, REG_RAX, s2.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s2, z_ptr, 256, ea_z, 2);
    let s3 = lemma_step_vpbroadcastw_mem(code, code_base, exts[(idx + 2) as int], s2, 6usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RAX, 2u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_mov_rr64(code, 0x030a, s3.rip, REG_RAX, REG_RDI);
    let s4 = lemma_step_mov_rr64(code, code_base, exts[(idx + 3) as int], s3, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_shift_ri64(code, 0x030d, s4.rip, ShiftOp::Shl, 4u8, REG_RAX, 8u8, false);
    let s5 = lemma_step_shift_imm64(code, code_base, exts[(idx + 4) as int], s4, 4usize, ShiftOp::Shl, REG_RAX, 8u8);
    assert((rdi as u64) << 8u64 == (rdi * 256) as u64) by {
        let rv = rdi as u64;
        assert((rv << 8u64) == rv * 256u64) by (bit_vector) requires rv < 2u64;
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_alu_rr64(code, 0x0311, s5.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s5, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s5.regs, REG_RCX, Width::W64, true) == f_ptr);
    let s6 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s5, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s6, REG_RCX) == f_ptr && spec_reg64(s6, REG_RDX) == z_ptr && spec_reg64(s6, REG_RDI) == rdi as u64 && spec_reg64(s6, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_inv_gprs_eq(s0, s6)) by {
        assert(spec_inv_gprs_eq(s0, s1) && spec_inv_gprs_eq(s1, s2) && spec_inv_gprs_eq(s2, s3)
            && spec_inv_gprs_eq(s3, s4) && spec_inv_gprs_eq(s4, s5) && spec_inv_gprs_eq(s5, s6));
    };
    lemma_decode_alu_rr64(code, 0x0314, s6.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s7 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s6, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s6, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k) == ZETAS_MONT_HS@[zi] by {
        assert(s7.ymm == s3.ymm);
        assert(spec_read_ymm_concrete(s7.ymm, 2u8) == spec_read_ymm_concrete(s3.ymm, 2u8));
        lemma_mem_i16_eq_outside_inv(s_entry.mem, s0.mem, f_ptr, 512, z_ptr, zi);
        assert(s2.mem == s0.mem);
        assert(spec_mem_i16(s2.mem, ea_z, 0) == spec_mem_i16(s_entry.mem, z_ptr, zi));
    };
    let s83 = lemma_inv_l1_inner(code, code_base, exts, idx + 7, s0, s7, f_ptr, z_ptr, f_in, rdi, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s83, 7, 76);

    lemma_decode_inc_r64(code, 0x0372, s83.rip, REG_RDI);
    let s84 = lemma_step_inc_r64(code, code_base, exts[(idx + 83) as int], s83, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s83.regs, REG_RDI, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s83.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s83, REG_RDI).wrapping_add(1u64));
    assert(spec_reg64(s84, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s84, REG_RCX) == f_ptr
        && spec_reg64(s84, REG_RDX) == z_ptr && spec_reg64(s84, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s83, s84, 83);
    assert((7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0375, s84.rip, 7u8, AluOp::Cmp, REG_RDI, 2u8);
    assert(spec_sign_extend(2u64, Width::W8, Width::W64) == 2u64 && (2u64 & 0xffff_ffff_ffff_ffffu64) == 2u64) by (bit_vector);
    let s85 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 84) as int], s84, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(2u64), 2u64);
    assert(s85.flags.cf == (spec_reg64(s84, REG_RDI) < 2u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s84, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (2u64 & 0xffff_ffff_ffff_ffffu64) == 2u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s84, s85, 84);
    assert(0x7bu8 == (0xffff_ff7bu32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff7bu32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff7bu32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff7bu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x037b, 0xffff_ff7bu32);
    lemma_decode_jb_rel32(code, 0x0379, s85.rip, 0xffff_ff7bu32);
    assert(spec_sext_u32_to_u64(0xffff_ff7bu32) == 0xffff_ffff_ffff_ff7bu64) by (bit_vector);
    assert(s85.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff7bu64) == code_base.wrapping_add(0x02fau64));
    let s86 = lemma_step_jb(code, code_base, exts[(idx + 85) as int], s85, 6usize, code_base.wrapping_add(0x02fau64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s85, s86, 85);

    assert forall|m: int| 0 <= m < 256 implies (
        -1800 <= #[trigger] spec_mem_i16(s86.mem, f_ptr, m) as int && spec_mem_i16(s86.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s86.mem, f_ptr, m) as int) % 3329 == (if m < ((rdi + 1) * 128) as int { spec_inv_layer_fn(f_in, 64, 3, m) } else { f_in[m] }) as int
    ) by {
        assert(s86.mem == s83.mem);
        if !((rdi * 128) as int <= m && m < ((rdi + 1) * 128) as int) {
            assert(spec_mem_i16(s83.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
        }
    };
    if rdi == 1 {
        lemma_inv_blocks_pointwise(f_in, f_in, 64, 3, 3, 0);
        lemma_inv_layer_spec_canon(f_in, 64, 3);
        let f_res = spec_inv_blocks(f_in, 64, 3, 0).0;
        assert(spec_inv_repr(s86.mem, f_ptr, f_res, -1800, 1800)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 64, 3, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (-1800 <= #[trigger] spec_mem_i16(s86.mem, f_ptr, m) as int && spec_mem_i16(s86.mem, f_ptr, m) as int <= 1800) by {};
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s86.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_inv_layer_fn(f_in, 64, 3, m));
            };
        };
        s86
    } else {
        let s_end = lemma_inv_l1_outer(code, code_base, exts, idx + 86, s_entry, s86, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s86, s_end, 86, ((1 - rdi) * 86) as nat);
        s_end
    }
}

/// Layer 0 helper (steps 0..4): load `ymm0`/`ymm1`, `vpaddw ymm8, ymm0, ymm1`, `vpsubw ymm9, ymm1, ymm0`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l0_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s4: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 4 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0388u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s4),
        s4.regs == s0.regs, s4.mem == s0.mem, s4.flags == s0.flags,
        s4.ymm.len() == 512, s4.rip == code_base.wrapping_add(0x039eu64),
        spec_perms_eq(s_entry, s4),
        spec_mlkem_const_ymms(s4),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 8u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k))
            && spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 9u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k))
        ),
{
    let ea0 = (f_ptr + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 256) as u64;
    lemma_inv_l0_code(code);
    assert(code[0x0388] == 0xc5u8 && code[0x0389] == 0xfeu8 && code[0x038a] == 0x6fu8 && code[0x038b] == 0x04u8 && code[0x038c] == 0x31u8);
    assert(code[0x038d] == 0xc5u8 && code[0x038e] == 0xfeu8 && code[0x038f] == 0x6fu8 && code[0x0390] == 0x8cu8 && code[0x0391] == 0x31u8
        && code[0x0392] == 0x00u8 && code[0x0393] == 0x01u8 && code[0x0394] == 0x00u8 && code[0x0395] == 0x00u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x7du8 == (0x00u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x75u8 == (0x00u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x00u8 == (0x0100u32 & 0xffu32) as u8 && 0x01u8 == ((0x0100u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0100u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0100u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0100u32) == 256i64 && spec_sext_u32_to_u64(0x0100u32) == 256u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0388, s0.rip, false, 0u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib_disp32_inv(code, 0x038d, s1.rip, false, 1u8, REG_RCX, REG_RSI, 256u32);
    lemma_eval_addr_sib1_disp_inv(s1, REG_RCX, REG_RSI, 256i64, s1.rip.wrapping_add(9u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 9usize, true, 1u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 256i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vex2_bin_rr(code, 0x0396, s2.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 8u8, 0u8, 1u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpaddw, true, 8u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, 0x039a, s3.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 9u8, 1u8, 0u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpsubw, true, 9u8, 1u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 8u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k))
        && spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 9u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k))
    ) by {
        lemma_ymm_mem_load_i16_inv(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16_inv(s0.mem, ea1, k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s1.ymm, 0u8), spec_read_ymm_concrete(s2.ymm, 1u8), k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, spec_read_ymm_concrete(s2.ymm, 1u8), spec_read_ymm_concrete(s1.ymm, 0u8), k);
    };
    s4
}

/// Layer 0 helper (steps 4..30): `barrett`, `mont(.,512)`, `caddq` on `ymm8` and `mont(.,z1)`, `mont(.,512)`, `caddq` on `ymm9`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l0_mid(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s4: SpecConcreteState,
) -> (s30: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        idx + 26 <= exts.len(),
        s4.regs.len() == 128 && s4.ymm.len() == 512, s4.rip == code_base.wrapping_add(0x039eu64),
        spec_mlkem_const_ymms(s4),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s4, 26) == Some(s30),
        s30.regs == s4.regs, s30.mem == s4.mem, s30.flags == s4.flags,
        s30.ymm.len() == 512, s30.rip == code_base.wrapping_add(0x0410u64),
        spec_perms_eq(s4, s30),
        spec_mlkem_const_ymms(s30),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 8u8), k)
                == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 8u8), k)), 512i16))
            && spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 9u8), k)
                == spec_caddq_i16(spec_mont_i16(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 9u8), k), ZETAS_MONT_HS@[1]), 512i16))
        ),
{
    lemma_inv_l0_code(code);
    assert(code.subrange(0x039e, 0x03b4) =~= seq![0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xdeu8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0x3du8, 0xf9u8, 0xc3u8]);
    assert(code.subrange(0x03b4, 0x03ca) =~= seq![0xc4u8, 0xc1u8, 0x3du8, 0xd5u8, 0xdfu8, 0xc4u8, 0xc1u8, 0x3du8, 0xe5u8, 0xe7u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xc3u8]);
    assert(code.subrange(0x03ca, 0x03d8) =~= seq![0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe0u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0x3du8, 0xfdu8, 0xc3u8]);
    assert(code.subrange(0x03d8, 0x03ec) =~= seq![0xc5u8, 0xb5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xb5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]);
    assert(code.subrange(0x03ec, 0x0402) =~= seq![0xc4u8, 0xc1u8, 0x35u8, 0xd5u8, 0xdfu8, 0xc4u8, 0xc1u8, 0x35u8, 0xe5u8, 0xe7u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0x5du8, 0xf9u8, 0xcbu8]);
    assert(code.subrange(0x0402, 0x0410) =~= seq![0xc4u8, 0xc1u8, 0x65u8, 0x71u8, 0xe1u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0x35u8, 0xfdu8, 0xcbu8]);
    let s9 = lemma_step_barrett_ymm8(code, code_base, exts, idx, s4, 0x039e);
    let s14 = lemma_step_mont_mul_ymm_hi_15(code, code_base, exts, idx + 5, s9, 0x03b4, 8u8);
    lemma_exec_seq(code, code_base, exts, idx, s4, s9, s14, 5, 5);
    let s17 = lemma_step_caddq_ymm_hi(code, code_base, exts, idx + 10, s14, 0x03ca, 8u8);
    lemma_exec_seq(code, code_base, exts, idx, s4, s14, s17, 10, 3);
    let s22 = lemma_step_mont_mul_ymm9_src2(code, code_base, exts, idx + 13, s17, 0x03d8);
    lemma_exec_seq(code, code_base, exts, idx, s4, s17, s22, 13, 5);
    let s27 = lemma_step_mont_mul_ymm_hi_15(code, code_base, exts, idx + 18, s22, 0x03ec, 9u8);
    lemma_exec_seq(code, code_base, exts, idx, s4, s22, s27, 18, 5);
    let s30 = lemma_step_caddq_ymm_hi(code, code_base, exts, idx + 23, s27, 0x0402, 9u8);
    lemma_exec_seq(code, code_base, exts, idx, s4, s27, s30, 23, 3);
    s30
}

/// Layer 0 helper (steps 30..35): store `ymm8`/`ymm9`, `add rsi, 32`, `cmp rsi, 256`, `jb`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l0_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s30: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s35: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s30.regs.len() == 128 && s30.ymm.len() == 512, s30.rip == code_base.wrapping_add(0x0410u64),
        spec_perms_eq(s_entry, s30),
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s30, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s30),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s30, 5) == Some(s35),
        s35.regs.len() == 128 && s35.ymm.len() == 512,
        s35.rip == if iter < 7 { code_base.wrapping_add(0x0388u64) } else { code_base.wrapping_add(0x042fu64) },
        spec_perms_eq(s_entry, s35),
        spec_reg64(s35, REG_RCX) == f_ptr,
        spec_reg64(s35, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s35, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s30, s35),
        spec_mlkem_const_ymms(s35),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s35.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        forall|a: u64|
            !(((f_ptr + (iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (iter * 32 + 256) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32 + 256) as u64) as nat) + 32)
                ==> #[trigger] s35.mem[a] == s30.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s35.mem, f_ptr, (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 8u8), k)
            && spec_mem_i16(s35.mem, f_ptr, 128 + (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 9u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 32) as u64) as u64;
    let ea1 = (ea0 + 256) as u64;
    lemma_inv_l0_code(code);
    assert(code[0x0410] == 0xc5u8 && code[0x0411] == 0x7eu8 && code[0x0412] == 0x7fu8 && code[0x0413] == 0x04u8 && code[0x0414] == 0x31u8);
    assert(code[0x0415] == 0xc5u8 && code[0x0416] == 0x7eu8 && code[0x0417] == 0x7fu8 && code[0x0418] == 0x8cu8 && code[0x0419] == 0x31u8
        && code[0x041a] == 0x00u8 && code[0x041b] == 0x01u8 && code[0x041c] == 0x00u8 && code[0x041d] == 0x00u8);
    lemma_mem_range_rws_subrange(s30, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s30, f_ptr, 512, ea1, 32);
    assert(0x7eu8 == (((if 8u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x00u8 == (0x0100u32 & 0xffu32) as u8 && 0x01u8 == ((0x0100u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0100u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0100u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x0100u32) == 256i64 && spec_sext_u32_to_u64(0x0100u32) == 256u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0410, s30.rip, true, 8u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp_inv(s30, REG_RCX, REG_RSI, 0i64, s30.rip.wrapping_add(5u64));
    let s31 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s30, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 8u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s30, s31);
    lemma_decode_vex2_vmovdqu_sib_disp32_inv(code, 0x0415, s31.rip, true, 9u8, REG_RCX, REG_RSI, 256u32);
    lemma_eval_addr_sib1_disp_inv(s31, REG_RCX, REG_RSI, 256i64, s31.rip.wrapping_add(9u64));
    let s32 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s31, 9usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 256i64, rip_rel: false }, 9u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s31, s32, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x041e, s32.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s33 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s32, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s33, REG_RCX) == f_ptr && spec_reg64(s33, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_inv_gprs_eq(s30, s33)) by { assert(spec_inv_gprs_eq(s30, s32) && spec_inv_gprs_eq(s32, s33)); };
    lemma_exec_snoc(code, code_base, exts, idx, s30, s32, s33, 2);
    assert((0x0100u64 & 0xffff_ffff_ffff_ffffu64) == 0x0100u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0422, s33.rip, REG_RSI, 7u8, 0x0100u32);
    let s34 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s33, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0100u64), 0x0100u64);
    assert(s34.flags.cf == (spec_reg64(s33, REG_RSI) < 0x0100u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s33, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0100u64 & 0xffff_ffff_ffff_ffffu64) == 0x0100u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s30, s33, s34, 3);
    assert(0x59u8 == (0xffff_ff59u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff59u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff59u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff59u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x042b, 0xffff_ff59u32);
    lemma_decode_jb_rel32(code, 0x0429, s34.rip, 0xffff_ff59u32);
    assert(spec_sext_u32_to_u64(0xffff_ff59u32) == 0xffff_ffff_ffff_ff59u64) by (bit_vector);
    assert(s34.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff59u64) == code_base.wrapping_add(0x0388u64));
    let s35 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s34, 6usize, code_base.wrapping_add(0x0388u64));
    lemma_exec_snoc(code, code_base, exts, idx, s30, s34, s35, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s35.mem, f_ptr, (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 8u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s31.mem, ea0, spec_read_ymm_concrete(s30.ymm, 8u8), k);
        lemma_mem_i16_eq_outside_inv(s31.mem, s32.mem, ea1, 32, f_ptr, (iter * 16) as int + k);
        assert(s35.mem == s32.mem);
        assert(spec_mem_i16(s31.mem, ea0, k) == spec_mem_i16(s31.mem, f_ptr, (iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s35.mem, f_ptr, 128 + (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 9u8), k)
    by {
        lemma_ymm_mem_store_i16_inv(s32.mem, ea1, spec_read_ymm_concrete(s31.ymm, 9u8), k);
        assert(spec_read_ymm_concrete(s31.ymm, 9u8) == spec_read_ymm_concrete(s30.ymm, 9u8));
        assert(s35.mem == s32.mem);
        assert(spec_mem_i16(s32.mem, ea1, k) == spec_mem_i16(s32.mem, f_ptr, 128 + (iter * 16) as int + k));
    };
    s35
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l0_math_lane(t: i16, u: i16, tc: u16, uc: u16, r0: i16, r1: i16, m: int)
    requires
        0 <= m < 128,
        tc < 3329u16 && uc < 3329u16,
        -1800 <= t as int && t as int <= 1800,
        (t as int) % 3329 == tc as int,
        -1800 <= u as int && u as int <= 1800,
        (u as int) % 3329 == uc as int,
        r0 == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(t.wrapping_add(u)), 512i16)),
        r1 == spec_caddq_i16(spec_mont_i16(spec_mont_i16(u.wrapping_sub(t), ZETAS_MONT_HS@[1]), 512i16)),
    ensures
        (r0 as u16) == spec_mul_q(spec_add_q(tc as int, uc as int), 3303) as u16,
        (r1 as u16) == spec_mul_q(spec_mul_q(spec_zeta(1), spec_sub_q(uc as int, tc as int)), 3303) as u16,
{
    lemma_zetas_mont_prop(1);
    lemma_inv_bfly_lane_math(t, u, ZETAS_MONT_HS@[1], tc, uc, spec_zeta(1), 1800);
    let s_add = spec_add_q(tc as int, uc as int) as u16;
    let s_sub = spec_mul_q(spec_zeta(1), spec_sub_q(uc as int, tc as int)) as u16;
    assert(s_add < 3329u16 && s_sub < 3329u16);
    lemma_mont_512_caddq_canon(spec_barrett_i16(t.wrapping_add(u)), s_add);
    lemma_mont_512_caddq_canon(spec_mont_i16(u.wrapping_sub(t), ZETAS_MONT_HS@[1]), s_sub);
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l0_math_k(mem0: Map<u64, u8>, mem35: Map<u64, u8>, f_ptr: u64, tc: u16, uc: u16, m: int)
    requires
        0 <= m < 128,
        tc < 3329u16 && uc < 3329u16,
        -1800 <= spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == tc as int,
        -1800 <= spec_mem_i16(mem0, f_ptr, m + 128) as int && spec_mem_i16(mem0, f_ptr, m + 128) as int <= 1800,
        (spec_mem_i16(mem0, f_ptr, m + 128) as int) % 3329 == uc as int,
        spec_mem_i16(mem35, f_ptr, m)
            == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(spec_mem_i16(mem0, f_ptr, m).wrapping_add(spec_mem_i16(mem0, f_ptr, m + 128))), 512i16)),
        spec_mem_i16(mem35, f_ptr, m + 128)
            == spec_caddq_i16(spec_mont_i16(spec_mont_i16(spec_mem_i16(mem0, f_ptr, m + 128).wrapping_sub(spec_mem_i16(mem0, f_ptr, m)), ZETAS_MONT_HS@[1]), 512i16)),
    ensures
        spec_mem_u16(mem35, f_ptr, m) == spec_mul_q(spec_add_q(tc as int, uc as int), 3303) as u16,
        spec_mem_u16(mem35, f_ptr, m + 128) == spec_mul_q(spec_mul_q(spec_zeta(1), spec_sub_q(uc as int, tc as int)), 3303) as u16,
{
    let u0 = spec_mem_u16(mem35, f_ptr, m);
    let u1 = spec_mem_u16(mem35, f_ptr, m + 128);
    assert((u0 as i16) as u16 == u0 && (u1 as i16) as u16 == u1) by (bit_vector);
    lemma_inv_l0_math_lane(
        spec_mem_i16(mem0, f_ptr, m),
        spec_mem_i16(mem0, f_ptr, m + 128),
        tc,
        uc,
        u0 as i16,
        u1 as i16,
        m,
    );
}

#[verifier::spinoff_prover]
proof fn lemma_inv_l0_math(mem0: Map<u64, u8>, mem35: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| ((iter * 16) as int <= m < ((iter + 1) * 16) as int || 128 + (iter * 16) as int <= m < 128 + ((iter + 1) * 16) as int) ==> (
            -1800 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1800
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem35, f_ptr, (iter * 16) as int + k)
                == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k + 128))), 512i16))
            && spec_mem_i16(mem35, f_ptr, (iter * 16) as int + k + 128)
                == spec_caddq_i16(spec_mont_i16(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k + 128).wrapping_sub(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k)), ZETAS_MONT_HS@[1]), 512i16))
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_u16(mem35, f_ptr, (iter * 16) as int + k) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, (iter * 16) as int + k) as int, 3303) as u16
            && spec_mem_u16(mem35, f_ptr, (iter * 16) as int + k + 128) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, (iter * 16) as int + k + 128) as int, 3303) as u16
        ),
{
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_u16(mem35, f_ptr, (iter * 16) as int + k) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, (iter * 16) as int + k) as int, 3303) as u16
        && spec_mem_u16(mem35, f_ptr, (iter * 16) as int + k + 128) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, (iter * 16) as int + k + 128) as int, 3303) as u16
    ) by {
        let m = (iter * 16) as int + k;
        let _ = spec_mem_i16(mem35, f_ptr, m);
        let _ = spec_mem_i16(mem0, f_ptr, m);
        let _ = spec_mem_i16(mem0, f_ptr, m + 128);
        assert(m / 256 == 0 && m % 256 == m && (m + 128) / 256 == 0 && (m + 128) % 256 == m + 128);
        lemma_inv_l0_math_k(mem0, mem35, f_ptr, f_in[m], f_in[m + 128], m);
    };
}

/// Layer 0 (`len=128`, `i=1`, `8 * 35 = 280` steps after `vpbroadcastw; xor rsi`, `0x0388..0x042f`):
/// applies final `mont(., 512) + caddq` scaling by `128^-1 = 3303 mod q`.
#[verifier::spinoff_prover]
proof fn lemma_inv_l0_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        iter < 8, idx + (8 - iter) * 35 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0388u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (0 <= m < (iter * 16) as int || 128 <= m < 128 + (iter * 16) as int) ==>
            #[trigger] spec_mem_u16(s0.mem, f_ptr, m) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, m) as int, 3303) as u16,
        forall|m: int| ((iter * 16) as int <= m < 128 || 128 + (iter * 16) as int <= m < 256) ==> (
            -1800 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1800
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 35) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512, s_out.rip == code_base.wrapping_add(0x042fu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_inv_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_out.mem, f_ptr, m)
            == spec_mul_q(spec_inv_blocks(f_in, 128, 1, 0).0[m] as int, 3303) as u16,
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_out.mem, f_ptr, m) < 3329u16,
    decreases 8 - iter,
{
    let s4 = lemma_inv_l0_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, iter);
    let s30 = lemma_inv_l0_mid(code, code_base, exts, idx + 4, s4);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s30, 4, 26);
    let s35 = lemma_inv_l0_p2(code, code_base, exts, idx + 30, s_entry, s30, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s30, s35, 30, 5);
    assert(s4.mem == s0.mem && s30.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s35.mem, f_ptr, (iter * 16) as int + k)
            == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k + 128))), 512i16))
        && spec_mem_i16(s35.mem, f_ptr, (iter * 16) as int + k + 128)
            == spec_caddq_i16(spec_mont_i16(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k + 128).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k)), ZETAS_MONT_HS@[1]), 512i16))
    ) by {
        assert(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 8u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k)));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 9u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k).wrapping_sub(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k)));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 8u8), k)
            == spec_caddq_i16(spec_mont_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 8u8), k)), 512i16)));
        assert(spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 9u8), k)
            == spec_caddq_i16(spec_mont_i16(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s4.ymm, 9u8), k), ZETAS_MONT_HS@[1]), 512i16)));
        assert(spec_mem_i16(s35.mem, f_ptr, (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 8u8), k));
        assert(spec_mem_i16(s35.mem, f_ptr, 128 + (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 9u8), k));
    };
    lemma_inv_l0_math(s0.mem, s35.mem, f_ptr, f_in, iter);
    let ea0 = (f_ptr + (iter * 32) as u64) as u64;
    let ea1 = (f_ptr + (iter * 32 + 256) as u64) as u64;
    assert forall|m: int| (0 <= m < ((iter + 1) * 16) as int || 128 <= m < 128 + ((iter + 1) * 16) as int)
        implies #[trigger] spec_mem_u16(s35.mem, f_ptr, m) == spec_mul_q(spec_inv_layer_fn(f_in, 128, 1, m) as int, 3303) as u16 by {
        let in_new0 = (iter * 16) as int <= m && m < ((iter + 1) * 16) as int;
        let in_new1 = 128 + (iter * 16) as int <= m && m < 128 + ((iter + 1) * 16) as int;
        if in_new0 {
            let _ = spec_mem_u16(s35.mem, f_ptr, (iter * 16) as int + (m - (iter * 16) as int));
        } else if in_new1 {
            let _ = spec_mem_u16(s35.mem, f_ptr, (iter * 16) as int + (m - 128 - (iter * 16) as int));
        } else {
            let a0 = ((f_ptr as int) + m * 2) as u64;
            let a1 = (a0 + 1u64) as u64;
            assert(s35.mem[a0] == s30.mem[a0] && s35.mem[a1] == s30.mem[a1]);
            assert(spec_mem_u16(s35.mem, f_ptr, m) == spec_mem_u16(s0.mem, f_ptr, m));
        }
        assert((ea0 as nat) == (f_ptr as nat) + iter * 32 && (ea1 as nat) == (f_ptr as nat) + iter * 32 + 256);
    };
    assert forall|m: int| (((iter + 1) * 16) as int <= m < 128 || 128 + ((iter + 1) * 16) as int <= m < 256) implies (
        -1800 <= #[trigger] spec_mem_i16(s35.mem, f_ptr, m) as int && spec_mem_i16(s35.mem, f_ptr, m) as int <= 1800
        && (spec_mem_i16(s35.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
    ) by {
        let a0 = ((f_ptr as int) + m * 2) as u64;
        let a1 = (a0 + 1u64) as u64;
        assert(s35.mem[a0] == s30.mem[a0] && s35.mem[a1] == s30.mem[a1]);
        assert(spec_mem_i16(s35.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
    };
    if iter == 7 {
        lemma_inv_layer_spec_canon(f_in, 128, 1);
        lemma_inv_blocks_pointwise(f_in, f_in, 128, 1, 1, 0);
        assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_u16(s35.mem, f_ptr, m)
            == spec_mul_q(spec_inv_blocks(f_in, 128, 1, 0).0[m] as int, 3303) as u16 by {
            assert(spec_inv_blocks(f_in, 128, 1, 0).0[m] == spec_inv_layer_fn(f_in, 128, 1, m));
        };
        assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_u16(s35.mem, f_ptr, m) < 3329u16 by {
            assert(spec_mul_q(spec_inv_blocks(f_in, 128, 1, 0).0[m] as int, 3303) < 3329);
        };
        s35
    } else {
        let s_end = lemma_inv_l0_loop(code, code_base, exts, idx + 35, s_entry, s35, f_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s35, s_end, 35, ((7 - iter) * 35) as nat);
        s_end
    }
}

/// Single push step helper keeping callee-saved/arg GPRs and written slot explicit.
#[verifier::spinoff_prover]
proof fn lemma_inv_push_one(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s: SpecConcreteState, len: usize, reg: u8,
) -> (s_next: SpecConcreteState)
    requires
        idx < exts.len(),
        s.regs.len() == 128 && s.ymm.len() == 512,
        reg < 16u8 && reg != REG_RSP,
        spec_decode_x86_64(code, (s.rip as int) - (code_base as int), s.rip)
            == Some((X86Inst::Push { src_op: Operand::Reg(reg) }, len)),
        (s.rip as int) >= (code_base as int),
        (s.rip as int) < (code_base as int) + (code.len() as int),
        spec_reg64(s, REG_RSP) >= 8u64,
        spec_mem_range_writable(s, (spec_reg64(s, REG_RSP) - 8u64) as u64, 8),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        code.len() == 1178,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s, 1) == Some(s_next),
        s_next.regs.len() == 128 && s_next.ymm == s.ymm,
        s_next.rip == s.rip.wrapping_add(len as u64),
        spec_perms_eq(s, s_next),
        spec_reg64(s_next, REG_RSP) == (spec_reg64(s, REG_RSP) - 8u64) as u64,
        spec_reg64(s_next, REG_RCX) == spec_reg64(s, REG_RCX),
        spec_reg64(s_next, REG_RDX) == spec_reg64(s, REG_RDX),
        spec_reg64(s_next, REG_R8) == spec_reg64(s, REG_R8),
        spec_reg64(s_next, REG_R9) == spec_reg64(s, REG_R9),
        spec_reg64(s_next, REG_RDI) == spec_reg64(s, REG_RDI),
        spec_reg64(s_next, REG_RSI) == spec_reg64(s, REG_RSI),
        spec_reg64(s_next, REG_R12) == spec_reg64(s, REG_R12),
        spec_reg64(s_next, REG_R13) == spec_reg64(s, REG_R13),
        spec_inv_gprs_eq(s, s_next),
        spec_mem_eq_outside(s.mem, s_next.mem, (spec_reg64(s, REG_RSP) - 8u64) as u64, 8),
        spec_read_u64_mem(s_next.mem, (spec_reg64(s, REG_RSP) - 8u64) as u64) == spec_reg64(s, reg),
{
    let new_rsp = (spec_reg64(s, REG_RSP) - 8u64) as u64;
    let s_next = lemma_step_push_reg(code, code_base, exts[idx as int], s, len, reg);
    lemma_exec_one(code, code_base, exts, idx, s, s_next);
    lemma_read_write_mem64_same(s.mem, new_rsp, spec_reg64(s, reg));
    assert(spec_mem_eq_outside(s.mem, s_next.mem, new_rsp, 8)) by {
        assert forall|a: u64| !((new_rsp as nat) <= (a as nat) && (a as nat) < (new_rsp as nat) + 8)
            implies #[trigger] s_next.mem[a] == s.mem[a] by {};
    };
    s_next
}

/// Prologue pushes helper (steps 0..5).
#[verifier::spinoff_prover]
proof fn lemma_inv_prologue_pushes(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s5: SpecConcreteState)
    requires
        code == spec_inv_code(),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 5,
        spec_win64_entry(s0, code_base, ret_addr, 200),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= (u64::MAX as nat) + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 5) == Some(s5),
        s5.regs.len() == 128 && s5.ymm == s0.ymm,
        s5.rip == code_base.wrapping_add(0x0007u64),
        spec_perms_eq(s0, s5),
        spec_reg64(s5, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s5, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s5, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s5, REG_R9) == spec_reg64(s0, REG_R9),
        spec_inv_gprs_eq(s0, s5),
        spec_reg64(s5, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(40u64),
        spec_mem_eq_outside(s0.mem, s5.mem, (spec_reg64(s0, REG_RSP) - 40) as u64, 40),
        spec_read_u64_mem(s5.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s5.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s5.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s5.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s5.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    lemma_inv_thm_code(code);
    lemma_decode_push_r64(code, 0x0000, s0.rip, REG_RBX);
    lemma_mem_range_writable_subrange(s0, rsp_save, 200, (rsp0 - 8) as u64, 8);
    let s1 = lemma_inv_push_one(code, code_base, exts, 0, s0, 1usize, REG_RBX);
    lemma_decode_push_r64(code, 0x0001, s1.rip, REG_RDI);
    lemma_mem_range_writable_subrange(s1, rsp_save, 200, (rsp0 - 16) as u64, 8);
    let s2 = lemma_inv_push_one(code, code_base, exts, 1, s1, 1usize, REG_RDI);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, s2, 1, 1);
    lemma_decode_push_r64(code, 0x0002, s2.rip, REG_RSI);
    lemma_mem_range_writable_subrange(s2, rsp_save, 200, (rsp0 - 24) as u64, 8);
    let s3 = lemma_inv_push_one(code, code_base, exts, 2, s2, 1usize, REG_RSI);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s3, 2, 1);
    lemma_decode_push_r64(code, 0x0003, s3.rip, REG_R12);
    lemma_mem_range_writable_subrange(s3, rsp_save, 200, (rsp0 - 32) as u64, 8);
    let s4 = lemma_inv_push_one(code, code_base, exts, 3, s3, 2usize, REG_R12);
    lemma_exec_seq(code, code_base, exts, 0, s0, s3, s4, 3, 1);
    lemma_decode_push_r64(code, 0x0005, s4.rip, REG_R13);
    lemma_mem_range_writable_subrange(s4, rsp_save, 200, (rsp0 - 40) as u64, 8);
    let s5 = lemma_inv_push_one(code, code_base, exts, 4, s4, 2usize, REG_R13);
    lemma_exec_seq(code, code_base, exts, 0, s0, s4, s5, 4, 1);
    s5
}

/// Prologue push/stack/arg5 helper (steps 0..7).
#[verifier::spinoff_prover]
proof fn lemma_inv_prologue_push(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s7: SpecConcreteState)
    requires
        code == spec_inv_code(),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 7,
        spec_win64_entry(s0, code_base, ret_addr, 200),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= (u64::MAX as nat) + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40) as u64, 8),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 7) == Some(s7),
        s7.regs.len() == 128 && s7.ymm.len() == 512,
        s7.ymm == s0.ymm,
        s7.rip == code_base.wrapping_add(0x0016u64),
        spec_perms_eq(s0, s7),
        spec_reg64(s7, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s7, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s7, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s7, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s7, REG_R12) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64),
        spec_reg64(s7, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(200u64),
        spec_mem_eq_outside(s0.mem, s7.mem, spec_reg64(s0, REG_RSP).wrapping_sub(200u64), 200),
        spec_mem_eq_outside(s0.mem, s7.mem, (spec_reg64(s0, REG_RSP) - 40) as u64, 40),
        spec_read_u64_mem(s7.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s7.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s7.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s7.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s7.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_reg64(s7, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s7, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s7, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s7, REG_R15) == spec_reg64(s0, REG_R15),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let r12_ptr = spec_read_u64_mem(s0.mem, (rsp0 + 40) as u64);
    lemma_inv_thm_code(code);
    let s5 = lemma_inv_prologue_pushes(code, code_base, exts, s0, ret_addr);
    assert((5u8 & 7u8) == 5u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0007, s5.rip, REG_RSP, 5u8, 0x00a0u32);
    let s6 = lemma_step_alu_reg_dst(code, code_base, exts[5], s5, 7usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s5, s6, 5);
    assert(0xf0u8 == (0x00f0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00f0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00f0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00f0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(0x00f0u32) == 240i64) by (bit_vector);
    lemma_decode_mov_r64_rsp_disp32(code, 0x000e, s6.rip, REG_R12, 0x00f0u32);
    lemma_eval_addr_base_disp_inv(s6, REG_RSP, 240i64, s6.rip.wrapping_add(8u64));
    let s7 = lemma_step_mov_rm64(code, code_base, exts[6], s6, 8usize, REG_R12, MemAddr { base: Some(REG_RSP), index: None, disp: 240i64, rip_rel: false }, (rsp0 + 40) as u64);
    assert(spec_reg64(s7, REG_R12) == r12_ptr) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s6.mem[((rsp0 + 40) + k) as u64] == s0.mem[((rsp0 + 40) + k) as u64] by {};
    };
    lemma_exec_snoc(code, code_base, exts, 0, s0, s6, s7, 6);
    assert(s7.mem == s5.mem);
    s7
}

/// Prologue helper (29 steps: save GPRs/XMM6..15, load 5th arg `r12`, load ML-KEM constants).
#[verifier::spinoff_prover]
proof fn lemma_inv_prologue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s29: SpecConcreteState)
    requires
        code == spec_inv_code(),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 29,
        spec_win64_entry(s0, code_base, ret_addr, 200),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= (u64::MAX as nat) + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40) as u64, 8),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 29) == Some(s29),
        s29.regs.len() == 128 && s29.ymm.len() == 512,
        s29.rip == code_base.wrapping_add(0x008fu64),
        spec_perms_eq(s0, s29),
        spec_reg64(s29, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s29, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s29, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s29, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s29, REG_R12) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64),
        spec_reg64(s29, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(200u64),
        spec_mlkem_const_ymms(s29),
        spec_mem_eq_outside(s0.mem, s29.mem, spec_reg64(s0, REG_RSP).wrapping_sub(200u64), 200),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_reg64(s29, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s29, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s29, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s29, REG_R15) == spec_reg64(s0, REG_R15),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s29.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    lemma_inv_thm_code(code);
    assert(code.subrange(0x0016, 0x0057) =~= seq![
        0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
    ]);
    assert(code.subrange(0x0057, 0x008f) =~= seq![
        0xb8u8, 0x01u8, 0x0du8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xe4u8,
        0xb8u8, 0x01u8, 0xf3u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xedu8,
        0xb8u8, 0xbfu8, 0x4eu8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xf6u8,
        0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xffu8,
    ]);
    let s7 = lemma_inv_prologue_push(code, code_base, exts, s0, ret_addr);
    lemma_mem_range_rws_subrange(s7, rsp_save, 200, rsp_save, 160);
    let s17 = lemma_save_xmm6_15(code, code_base, exts, 7, s7, 0x0016);
    lemma_exec_seq(code, code_base, exts, 0, s0, s7, s17, 7, 10);
    let s29 = lemma_mlkem_const_setup(code, code_base, exts, 17, s17, 0x0057);
    lemma_exec_seq(code, code_base, exts, 0, s0, s17, s29, 17, 12);
    assert(spec_mem_eq_outside(s0.mem, s29.mem, rsp_save, 200)) by {
        assert forall|a: u64| !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 200)
            implies #[trigger] s29.mem[a] == s0.mem[a] by {
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a] && s7.mem[a] == s0.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s29.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s29.mem[((rsp0 - 8) + k) as u64] == s7.mem[((rsp0 - 8) + k) as u64] by {
            let a = ((rsp0 - 8) + k) as u64;
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s29.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RDI)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s29.mem[((rsp0 - 16) + k) as u64] == s7.mem[((rsp0 - 16) + k) as u64] by {
            let a = ((rsp0 - 16) + k) as u64;
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s29.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_RSI)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s29.mem[((rsp0 - 24) + k) as u64] == s7.mem[((rsp0 - 24) + k) as u64] by {
            let a = ((rsp0 - 24) + k) as u64;
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s29.mem, (rsp0 - 32) as u64) == spec_reg64(s0, REG_R12)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s29.mem[((rsp0 - 32) + k) as u64] == s7.mem[((rsp0 - 32) + k) as u64] by {
            let a = ((rsp0 - 32) + k) as u64;
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s29.mem, (rsp0 - 40) as u64) == spec_reg64(s0, REG_R13)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s29.mem[((rsp0 - 40) + k) as u64] == s7.mem[((rsp0 - 40) + k) as u64] by {
            let a = ((rsp0 - 40) + k) as u64;
            assert(s29.mem[a] == s17.mem[a] && s17.mem[a] == s7.mem[a]);
        }
    };
    s29
}

/// Epilogue helper (24 steps: restore XMM6..15, scrub volatile YMM0..5, `vzeroupper`, pop GPRs, `ret`).
#[verifier::spinoff_prover]
proof fn lemma_inv_epilogue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, s_l0: SpecConcreteState, ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == spec_inv_code(),
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        idx + 24 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s_l0.regs.len() == 128 && s_l0.ymm.len() == 512,
        s_l0.rip == code_base.wrapping_add(0x042fu64),
        (spec_reg64(s0, REG_RSP) as nat) >= 200,
        (spec_reg64(s0, REG_RSP) as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_reg64(s_l0, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(200u64),
        spec_reg64(s_l0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_l0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s_l0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_l0, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RSP).wrapping_sub(200u64), 200),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 8),
        spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_perms_eq(s0, s_l0),
        spec_read_u64_mem(s_l0.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_l0.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_l0.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_l0.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_l0.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_l0.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_l0.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s_l0, 24) == Some(s_end),
        s_end.rip == ret_addr,
        s_end.mem == s_l0.mem,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    lemma_inv_thm_code(code);
    assert(code.subrange(0x042f, 0x048b) =~= seq![
        0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0xf9u8, 0xefu8, 0xc0u8, 0xc5u8, 0xf1u8, 0xefu8, 0xc9u8, 0xc5u8, 0xe9u8, 0xefu8, 0xd2u8,
        0xc5u8, 0xe1u8, 0xefu8, 0xdbu8, 0xc5u8, 0xd9u8, 0xefu8, 0xe4u8, 0xc5u8, 0xd1u8, 0xefu8, 0xedu8,
        0xc5u8, 0xf8u8, 0x77u8,
    ]);
    lemma_mem_range_readable_subrange(s_l0, rsp_save, 200, rsp_save, 160);
    let s_rest = lemma_restore_scrub_vzeroupper(code, code_base, exts, idx, s_l0, 0x042f, s0);
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x048b, s_rest.rip, REG_RSP, 0u8, 0x00a0u32);
    let s_e0 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 17) as int], s_rest, 7usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_rest, s_e0, 17);
    lemma_decode_pop_r64(code, 0x0492, s_e0.rip, REG_R13);
    lemma_mem_range_readable_subrange(s_e0, rsp_save, 200, (rsp0 - 40) as u64, 8);
    let s_e1 = lemma_step_pop_reg(code, code_base, exts[(idx + 18) as int], s_e0, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e0, s_e1, 18);
    lemma_decode_pop_r64(code, 0x0494, s_e1.rip, REG_R12);
    lemma_mem_range_readable_subrange(s_e1, rsp_save, 200, (rsp0 - 32) as u64, 8);
    let s_e2 = lemma_step_pop_reg(code, code_base, exts[(idx + 19) as int], s_e1, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e1, s_e2, 19);
    lemma_decode_pop_r64(code, 0x0496, s_e2.rip, REG_RSI);
    lemma_mem_range_readable_subrange(s_e2, rsp_save, 200, (rsp0 - 24) as u64, 8);
    let s_e3 = lemma_step_pop_reg(code, code_base, exts[(idx + 20) as int], s_e2, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e2, s_e3, 20);
    lemma_decode_pop_r64(code, 0x0497, s_e3.rip, REG_RDI);
    lemma_mem_range_readable_subrange(s_e3, rsp_save, 200, (rsp0 - 16) as u64, 8);
    let s_e4 = lemma_step_pop_reg(code, code_base, exts[(idx + 21) as int], s_e3, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e3, s_e4, 21);
    lemma_decode_pop_r64(code, 0x0498, s_e4.rip, REG_RBX);
    lemma_mem_range_readable_subrange(s_e4, rsp_save, 200, (rsp0 - 8) as u64, 8);
    let s_e5 = lemma_step_pop_reg(code, code_base, exts[(idx + 22) as int], s_e4, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e4, s_e5, 22);
    lemma_decode_ret(code, 0x0499, s_e5.rip);
    let s_end = lemma_step_ret(code, code_base, exts[(idx + 23) as int], s_e5, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s_l0, s_e5, s_end, 23);
    s_end
}

/// Top-level functional equivalence theorem for `uws_mlkem_invntt_avx2`:
/// executes the exact linked `1,178`-byte machine code (`1,540` steps) over `uws-x86-ct`.
#[verifier::spinoff_prover]
pub proof fn theorem_uws_mlkem_invntt_avx2_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_MLKEM_INVNTT_AVX2_BYTES@,
        (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 1540,
        spec_win64_entry(s0, code_base, ret_addr, 200),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= (u64::MAX as nat) + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40) as u64, 8),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RCX), 512),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 256),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), 256),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R9), 256),
        spec_mem_range_readable(s0, spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64), 256),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 256, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 256, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        spec_ranges_disjoint(spec_reg64(s0, REG_R9), 256, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        spec_ranges_disjoint(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64), 256, ((spec_reg64(s0, REG_RSP) as nat) - 200) as u64, 200),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_RSP), 8),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, (spec_reg64(s0, REG_RSP) + 40) as u64, 8),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_RDX), 256),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_R8), 256),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_reg64(s0, REG_R9), 256),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 512, spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64), 256),
        spec_poly_canon(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RCX))),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_RDX), k) == ZETAS_MONT_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_R8), k) == ZETAS_INV_L4_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_R9), k) == ZETAS_INV_L5_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64), k) == ZETAS_INV_L6_HS@[k],
    ensures
        spec_exec_n(code, code_base, exts, s0, 1540) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
        spec_read_poly_u16(s_end.mem, spec_reg64(s0, REG_RCX))
            == spec_inv_ntt(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RCX))),
        spec_poly_canon(spec_read_poly_u16(s_end.mem, spec_reg64(s0, REG_RCX))),
        forall|a: u64|
            !((spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as nat) + 200)
            && !((spec_reg64(s0, REG_RCX) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RCX) as nat) + 512)
                ==> #[trigger] s_end.mem[a] == s0.mem[a],
{
    let f_ptr = spec_reg64(s0, REG_RCX);
    let z_ptr = spec_reg64(s0, REG_RDX);
    let r8_ptr = spec_reg64(s0, REG_R8);
    let r9_ptr = spec_reg64(s0, REG_R9);
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    let r12_ptr = spec_read_u64_mem(s0.mem, (rsp0 + 40) as u64);
    let f0 = spec_read_poly_u16(s0.mem, f_ptr);
    assert(code == spec_inv_code()) by { reveal(spec_inv_code); };
    lemma_inv_thm_code(code);

    let s29 = lemma_inv_prologue(code, code_base, exts, s0, ret_addr);
    let s_l4 = lemma_inv_run_l6_l4(code, code_base, exts, s0, s29, f_ptr, z_ptr, r8_ptr, r9_ptr, r12_ptr, rsp_save, f0);
    lemma_exec_seq(code, code_base, exts, 0, s0, s29, s_l4, 29, 638);
    let f1 = spec_inv_blocks(f0, 2, 127, 0).0;
    let f2 = spec_inv_blocks(f1, 4, 63, 0).0;
    let f3 = spec_inv_blocks(f2, 8, 31, 0).0;
    let s_l0 = lemma_inv_run_l3_l0(code, code_base, exts, s0, s29, s_l4, f_ptr, z_ptr, rsp_save, f3);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_l4, s_l0, 667, 849);
    let f4 = spec_inv_blocks(f3, 16, 15, 0).0;
    let f5 = spec_inv_blocks(f4, 32, 7, 0).0;
    let f6 = spec_inv_blocks(f5, 64, 3, 0).0;

    // Epilogue (24 steps -> 1540)
    lemma_inv_restore_saved_mem(s0, s29, s_l0, rsp0, f_ptr);
    let s_end = lemma_inv_epilogue(code, code_base, exts, 1516, s0, s_l0, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_l0, s_end, 1516, 24);

    lemma_inv_blocks_pointwise(f0, f0, 2, 127, 127, 0);
    lemma_inv_blocks_pointwise(f1, f1, 4, 63, 63, 0);
    lemma_inv_blocks_pointwise(f2, f2, 8, 31, 31, 0);
    lemma_inv_blocks_pointwise(f3, f3, 16, 15, 15, 0);
    lemma_inv_blocks_pointwise(f4, f4, 32, 7, 7, 0);
    lemma_inv_blocks_pointwise(f5, f5, 64, 3, 3, 0);
    lemma_inv_blocks_pointwise(f6, f6, 128, 1, 1, 0);
    assert(spec_inv_layers(f0, 2, 127) == spec_inv_layers(f1, 4, 63));
    assert(spec_inv_layers(f1, 4, 63) == spec_inv_layers(f2, 8, 31));
    assert(spec_inv_layers(f2, 8, 31) == spec_inv_layers(f3, 16, 15));
    assert(spec_inv_layers(f3, 16, 15) == spec_inv_layers(f4, 32, 7));
    assert(spec_inv_layers(f4, 32, 7) == spec_inv_layers(f5, 64, 3));
    assert(spec_inv_layers(f5, 64, 3) == spec_inv_layers(f6, 128, 1));
    assert(spec_inv_layers(f6, 128, 1) == spec_inv_layers(spec_inv_blocks(f6, 128, 1, 0).0, 256, 0));
    assert(spec_inv_layers(f0, 2, 127) == spec_inv_blocks(f6, 128, 1, 0).0);
    assert(spec_read_poly_u16(s_end.mem, f_ptr) =~= spec_inv_ntt(f0));
    s_end
}

#[verifier::spinoff_prover]
proof fn lemma_inv_run_l6_l4(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s29: SpecConcreteState,
    f_ptr: u64, z_ptr: u64, r8_ptr: u64, r9_ptr: u64, r12_ptr: u64, rsp_save: u64, f0: Seq<u16>,
) -> (s_l4: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 667,
        s29.regs.len() == 128 && s29.ymm.len() == 512,
        s29.rip == code_base.wrapping_add(0x008fu64),
        spec_perms_eq(s0, s29),
        spec_reg64(s29, REG_RCX) == f_ptr,
        spec_reg64(s29, REG_RDX) == z_ptr,
        spec_reg64(s29, REG_R8) == r8_ptr,
        spec_reg64(s29, REG_R9) == r9_ptr,
        spec_reg64(s29, REG_R12) == r12_ptr,
        spec_reg64(s29, REG_RSP) == rsp_save,
        spec_inv_gprs_eq(s0, s29),
        spec_mlkem_const_ymms(s29),
        spec_mem_range_rws(s0, f_ptr, 512),
        spec_mem_range_readable(s0, z_ptr, 256),
        spec_mem_range_readable(s0, r8_ptr, 256),
        spec_mem_range_readable(s0, r9_ptr, 256),
        spec_mem_range_readable(s0, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, rsp_save, 200),
        spec_ranges_disjoint(r8_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(r9_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(r12_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp_save, 200),
        spec_poly_canon(f0),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == f0[m] as i16,
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r8_ptr, k) == ZETAS_INV_L4_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r9_ptr, k) == ZETAS_INV_L5_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r12_ptr, k) == ZETAS_INV_L6_HS@[k],
    ensures
        spec_exec_n_from(code, code_base, exts, 29, s29, 638) == Some(s_l4),
        s_l4.regs.len() == 128 && s_l4.ymm.len() == 512,
        s_l4.rip == code_base.wrapping_add(0x0212u64),
        spec_perms_eq(s0, s_l4),
        spec_reg64(s_l4, REG_RCX) == f_ptr,
        spec_reg64(s_l4, REG_RDX) == z_ptr,
        spec_reg64(s_l4, REG_RSP) == rsp_save,
        spec_inv_gprs_eq(s0, s_l4),
        spec_mlkem_const_ymms(s_l4),
        spec_mem_eq_outside(s29.mem, s_l4.mem, f_ptr, 512),
        spec_inv_repr(s_l4.mem, f_ptr, spec_inv_blocks(spec_inv_blocks(spec_inv_blocks(f0, 2, 127, 0).0, 4, 63, 0).0, 8, 31, 0).0, -1800, 1800),
{
    lemma_inv_thm_code(code);
    assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_i16(s29.mem, f_ptr, m) == f0[m] as i16 by {
        lemma_mem_i16_eq_outside_inv(s0.mem, s29.mem, rsp_save, 200, f_ptr, m);
    };
    // L6 (234 steps -> 263)
    lemma_decode_alu_rr64(code, 0x008f, s29.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l6a = lemma_step_alu_reg_dst(code, code_base, exts[29], s29, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s29, REG_RSI), None);
    lemma_exec_one(code, code_base, exts, 29, s29, s_l6a);
    lemma_decode_alu_rr64(code, 0x0092, s_l6a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l6i = lemma_step_alu_reg_dst(code, code_base, exts[30], s_l6a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l6a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l6a, s_l6i, 1);
    lemma_mem_i16_table_eq_outside(s0.mem, s29.mem, rsp_save, 200, r12_ptr, ZETAS_INV_L6_HS@);
    assert(s_l6i.mem == s29.mem);
    let s_l6 = lemma_inv_l6_loop(code, code_base, exts, 31, s_l6i, s_l6i, f_ptr, r12_ptr, f0, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l6i, s_l6, 2, 232);
    let f1 = spec_inv_blocks(f0, 2, 127, 0).0;

    // L5 (202 steps -> 465)
    lemma_decode_alu_rr64(code, 0x011e, s_l6.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l5a = lemma_step_alu_reg_dst(code, code_base, exts[263], s_l6, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l6, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l6, s_l5a, 234);
    lemma_decode_alu_rr64(code, 0x0121, s_l5a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l5i = lemma_step_alu_reg_dst(code, code_base, exts[264], s_l5a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l5a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l5a, s_l5i, 235);
    assert(spec_mem_eq_outside(s29.mem, s_l5i.mem, f_ptr, 512)) by {
        assert(s_l6i.mem == s29.mem && s_l5i.mem == s_l6.mem);
    };
    lemma_mem_i16_table_eq_outside(s0.mem, s29.mem, rsp_save, 200, r9_ptr, ZETAS_INV_L5_HS@);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l5i.mem, f_ptr, 512, r9_ptr, ZETAS_INV_L5_HS@);
    let s_l5 = lemma_inv_l5_loop(code, code_base, exts, 265, s_l5i, s_l5i, f_ptr, r9_ptr, f1, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l5i, s_l5, 236, 200);
    let f2 = spec_inv_blocks(f1, 4, 63, 0).0;

    // L4 (202 steps -> 667)
    lemma_decode_alu_rr64(code, 0x0195, s_l5.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l4a = lemma_step_alu_reg_dst(code, code_base, exts[465], s_l5, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l5, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l5, s_l4a, 436);
    lemma_decode_alu_rr64(code, 0x0198, s_l4a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l4i = lemma_step_alu_reg_dst(code, code_base, exts[466], s_l4a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l4a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l4a, s_l4i, 437);
    assert(s_l4i.mem == s_l5.mem);
    lemma_mem_eq_outside_trans(s29.mem, s_l5i.mem, s_l4i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside(s0.mem, s29.mem, rsp_save, 200, r8_ptr, ZETAS_INV_L4_HS@);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l4i.mem, f_ptr, 512, r8_ptr, ZETAS_INV_L4_HS@);
    let s_l4 = lemma_inv_l4_loop(code, code_base, exts, 467, s_l4i, s_l4i, f_ptr, r8_ptr, f2, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l4i, s_l4, 438, 200);
    lemma_mem_eq_outside_trans(s29.mem, s_l4i.mem, s_l4.mem, f_ptr, 512);
    s_l4
}

#[verifier::spinoff_prover]
proof fn lemma_inv_run_l3_l0(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s29: SpecConcreteState, s_l4: SpecConcreteState,
    f_ptr: u64, z_ptr: u64, rsp_save: u64, f3: Seq<u16>,
) -> (s_l0: SpecConcreteState)
    requires
        code == spec_inv_code(), (code_base as nat) + 1178 <= (u64::MAX as nat) + 1,
        exts.len() >= 1516,
        s_l4.regs.len() == 128 && s_l4.ymm.len() == 512,
        s_l4.rip == code_base.wrapping_add(0x0212u64),
        spec_perms_eq(s0, s_l4),
        spec_reg64(s_l4, REG_RCX) == f_ptr,
        spec_reg64(s_l4, REG_RDX) == z_ptr,
        spec_reg64(s_l4, REG_RSP) == rsp_save,
        spec_inv_gprs_eq(s0, s_l4),
        spec_mlkem_const_ymms(s_l4),
        spec_mem_range_rws(s0, f_ptr, 512),
        spec_mem_range_readable(s0, z_ptr, 256),
        spec_ranges_disjoint(z_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp_save, 200),
        spec_mem_eq_outside(s29.mem, s_l4.mem, f_ptr, 512),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_inv_repr(s_l4.mem, f_ptr, f3, -1800, 1800),
    ensures
        spec_exec_n_from(code, code_base, exts, 667, s_l4, 849) == Some(s_l0),
        s_l0.regs.len() == 128 && s_l0.ymm.len() == 512,
        s_l0.rip == code_base.wrapping_add(0x042fu64),
        spec_perms_eq(s0, s_l0),
        spec_reg64(s_l0, REG_RCX) == f_ptr,
        spec_reg64(s_l0, REG_RSP) == rsp_save,
        spec_inv_gprs_eq(s0, s_l0),
        spec_mlkem_const_ymms(s_l0),
        spec_mem_eq_outside(s29.mem, s_l0.mem, f_ptr, 512),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_l0.mem, f_ptr, m)
            == spec_mul_q(spec_inv_blocks(spec_inv_blocks(spec_inv_blocks(spec_inv_blocks(f3, 16, 15, 0).0, 32, 7, 0).0, 64, 3, 0).0, 128, 1, 0).0[m] as int, 3303) as u16,
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_l0.mem, f_ptr, m) < 3329u16,
{
    // L3 (201 steps -> 868)
    lemma_inv_thm_code(code);
    lemma_decode_alu_rr64(code, 0x0212, s_l4.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l3i = lemma_step_alu_reg_dst(code, code_base, exts[667], s_l4, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l4, REG_RDI), None);
    lemma_exec_one(code, code_base, exts, 667, s_l4, s_l3i);
    assert(s_l3i.mem == s_l4.mem);
    lemma_mem_i16_table_eq_outside(s0.mem, s29.mem, rsp_save, 200, z_ptr, ZETAS_MONT_HS@);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l3i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l3 = lemma_inv_l3_loop(code, code_base, exts, 668, s_l3i, s_l3i, f_ptr, z_ptr, f3, 0);
    lemma_exec_seq(code, code_base, exts, 667, s_l4, s_l3i, s_l3, 1, 200);
    let f4 = spec_inv_blocks(f3, 16, 15, 0).0;

    // L2 (193 steps -> 1061)
    lemma_decode_alu_rr64(code, 0x027c, s_l3.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l2i = lemma_step_alu_reg_dst(code, code_base, exts[868], s_l3, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l3, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 667, s_l4, s_l3, s_l2i, 201);
    assert(s_l2i.mem == s_l3.mem);
    lemma_mem_eq_outside_trans(s29.mem, s_l3i.mem, s_l2i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l2i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l2 = lemma_inv_l2_outer(code, code_base, exts, 869, s_l2i, s_l2i, f_ptr, z_ptr, f4, 0);
    lemma_exec_seq(code, code_base, exts, 667, s_l4, s_l2i, s_l2, 202, 192);
    let f5 = spec_inv_blocks(f4, 32, 7, 0).0;

    // L1 (173 steps -> 1234)
    lemma_decode_alu_rr64(code, 0x02f7, s_l2.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l1i = lemma_step_alu_reg_dst(code, code_base, exts[1061], s_l2, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l2, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 667, s_l4, s_l2, s_l1i, 394);
    assert(s_l1i.mem == s_l2.mem);
    lemma_mem_eq_outside_trans(s29.mem, s_l2i.mem, s_l1i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l1i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l1 = lemma_inv_l1_outer(code, code_base, exts, 1062, s_l1i, s_l1i, f_ptr, z_ptr, f5, 0);
    lemma_exec_seq(code, code_base, exts, 667, s_l4, s_l1i, s_l1, 395, 172);
    let f6 = spec_inv_blocks(f5, 64, 3, 0).0;

    // L0 (282 steps -> 1516)
    lemma_mem_eq_outside_trans(s29.mem, s_l1i.mem, s_l1.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside(s29.mem, s_l1.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    assert(code[0x037f] == 0xc4u8 && code[0x0380] == 0xe2u8 && code[0x0381] == 0x7du8 && code[0x0382] == 0x79u8 && code[0x0383] == 0x52u8 && code[0x0384] == 0x02u8);
    lemma_decode_vpbroadcastw_mem_base_disp8(code, 0x037f, s_l1.rip, 2u8, REG_RDX, 2i8);
    lemma_eval_addr_base_disp_inv(s_l1, REG_RDX, 2i64, s_l1.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s_l1, z_ptr, 256, (z_ptr + 2) as u64, 2);
    let s_l0a = lemma_step_vpbroadcastw_mem(code, code_base, exts[1234], s_l1, 6usize, 2u8, MemAddr { base: Some(REG_RDX), index: None, disp: 2i64, rip_rel: false }, (z_ptr + 2) as u64);
    lemma_exec_snoc(code, code_base, exts, 667, s_l4, s_l1, s_l0a, 567);
    lemma_decode_alu_rr64(code, 0x0385, s_l0a.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l0i = lemma_step_alu_reg_dst(code, code_base, exts[1235], s_l0a, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l0a, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 667, s_l4, s_l0a, s_l0i, 568);
    assert(s_l0i.mem == s_l1.mem);
    assert(spec_mem_i16(s_l1.mem, z_ptr, 1) == ZETAS_MONT_HS@[1]);
    let s_l0 = lemma_inv_l0_loop(code, code_base, exts, 1236, s_l0i, s_l0i, f_ptr, f6, 0);
    lemma_exec_seq(code, code_base, exts, 667, s_l4, s_l0i, s_l0, 569, 280);
    lemma_mem_eq_outside_trans(s29.mem, s_l0i.mem, s_l0.mem, f_ptr, 512);
    s_l0
}

} // verus!
