//! Verus machine-code functional-equivalence proof for `uws_mlkem_ntt_avx2`
//! (`1,249` bytes, `280` instructions, `1,712` dynamic execution steps).
//!
//! Directly executes `UWS_MLKEM_NTT_AVX2_BYTES` over `uws_x86_ct`'s concrete
//! `spec_decode_x86_64`, `eval_inst_ext_spec`, and `eval_simd_inst_spec` semantics.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::*;
use crate::exec_proof::spec_ranges_disjoint;
use crate::kernel_bytes::UWS_MLKEM_NTT_AVX2_BYTES;
use crate::simd_exec_hs::*;
use crate::simd_exec_hs::{lemma_decode_inc_r64, lemma_step_inc_r64};
use uws_tls::mlkem::field::{spec_add_q, spec_mul_q, spec_poly_canon, spec_sub_q};
use uws_tls::mlkem::ntt::{
    spec_ntt, spec_ntt_bfly, spec_ntt_blocks, spec_ntt_layers, spec_zeta,
};
use uws_x86_ct::isa::decoder::*;
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::*;

// ============================================================================
// Pure Polynomial / FIPS 203 NTT Layer Characterization Lemmas
// ============================================================================

/// Representation invariant between a 256-coeff `i16` buffer in memory and a canonical `Seq<u16>`.
spec fn spec_ntt_repr(mem: Map<u64, u8>, f_ptr: u64, f_spec: Seq<u16>, lo: int, hi: int) -> bool {
    f_spec.len() == 256
        && (forall|m: int| 0 <= m < 256 ==> #[trigger] f_spec[m] < 3329u16)
        && (forall|m: int|
            0 <= m < 256 ==> (lo <= #[trigger] spec_mem_i16(mem, f_ptr, m) as int
                && spec_mem_i16(mem, f_ptr, m) as int <= hi))
        && (forall|m: int|
            0 <= m < 256 ==> (#[trigger] spec_mem_i16(mem, f_ptr, m) as int) % 3329 == f_spec[m] as int)
}

/// Pointwise characterization of one `spec_ntt_bfly(f, len, z, start, start + len)`.
#[verifier::spinoff_prover]
proof fn lemma_ntt_bfly_pointwise(f: Seq<u16>, len: int, z: int, j: int, end: int, orig: Seq<u16>, start: int)
    requires
        f.len() == 256,
        orig.len() == 256,
        len > 0,
        0 <= start && start <= j && j <= end && end == start + len && start + 2 * len <= 256,
        forall|m: int| 0 <= m < 256 && !(start <= m < j) && !(start + len <= m < j + len)
            ==> f[m] == orig[m],
        forall|m: int| start <= m < j
            ==> f[m] == spec_add_q(orig[m] as int, spec_mul_q(z, orig[m + len] as int)) as u16,
        forall|m: int| start <= m < j
            ==> #[trigger] f[m + len] == spec_sub_q(orig[m] as int, spec_mul_q(z, orig[m + len] as int)) as u16,
    ensures
        spec_ntt_bfly(f, len, z, j, end).len() == 256,
        forall|m: int| 0 <= m < 256 && !(start <= m < start + 2 * len)
            ==> spec_ntt_bfly(f, len, z, j, end)[m] == orig[m],
        forall|m: int| start <= m < end
            ==> spec_ntt_bfly(f, len, z, j, end)[m]
                == spec_add_q(orig[m] as int, spec_mul_q(z, orig[m + len] as int)) as u16,
        forall|m: int| start <= m < end
            ==> #[trigger] spec_ntt_bfly(f, len, z, j, end)[m + len]
                == spec_sub_q(orig[m] as int, spec_mul_q(z, orig[m + len] as int)) as u16,
    decreases end - j,
{
    if j < end {
        let t = spec_mul_q(z, f[j + len] as int);
        let a = f[j] as int;
        let f2 = f.update(j + len, spec_sub_q(a, t) as u16).update(j, spec_add_q(a, t) as u16);
        lemma_ntt_bfly_pointwise(f2, len, z, j + 1, end, orig, start);
    }
}

/// Closed-form pointwise characterization of one full NTT layer `spec_ntt_blocks(f, len, i0, start)`.
pub open spec fn spec_ntt_layer_fn(f: Seq<u16>, len: int, i0: int, m: int) -> u16 {
    let blk = m / (2 * len);
    let pos = m % (2 * len);
    let z = spec_zeta(i0 + blk);
    if pos < len {
        spec_add_q(f[m] as int, spec_mul_q(z, f[m + len] as int)) as u16
    } else {
        spec_sub_q(f[m - len] as int, spec_mul_q(z, f[m] as int)) as u16
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_blocks_pointwise_step(f: Seq<u16>, orig: Seq<u16>, len: int, i0: int, i: int, start: int)
    requires
        f.len() == 256 && orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
        0 <= start && start < 256 && start % (2 * len) == 0,
        i == i0 + start / (2 * len),
        forall|m: int| 0 <= m < start ==> f[m] == spec_ntt_layer_fn(orig, len, i0, m),
        forall|m: int| start <= m < 256 ==> f[m] == orig[m],
    ensures ({
        let d2 = 2 * len;
        let f2 = spec_ntt_bfly(f, len, spec_zeta(i), start, start + len);
        start + d2 <= 256 && (start + d2) % d2 == 0
            && i + 1 == i0 + (start + d2) / d2
            && f2.len() == 256
            && (forall|m: int| 0 <= m < start + d2 ==> f2[m] == spec_ntt_layer_fn(orig, len, i0, m))
            && (forall|m: int| start + d2 <= m < 256 ==> f2[m] == orig[m])
    }),
{
    let z = spec_zeta(i);
    let f2 = spec_ntt_bfly(f, len, z, start, start + len);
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
    lemma_ntt_bfly_pointwise(f, len, z, start, start + len, f, start);
    assert(f2.len() == 256);
    assert forall|m: int| 0 <= m < start + d2 implies f2[m] == spec_ntt_layer_fn(orig, len, i0, m) by {
        if m >= start {
            let d = m - start;
            assert(k * d2 == d2 * k) by (nonlinear_arith);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, d2, k, d);
            assert(m / d2 == k && m % d2 == d && i == i0 + k);
            if d < len {
                assert(f[m] == orig[m] && f[m + len] == orig[m + len]);
                assert(f2[m] == spec_add_q(orig[m] as int, spec_mul_q(z, orig[m + len] as int)) as u16);
            } else {
                let j = m - len;
                assert(start <= j && j < start + len && j + len == m);
                assert(f[m] == orig[m] && f[j] == orig[j]);
                assert(f2[j + len] == spec_sub_q(orig[j] as int, spec_mul_q(z, orig[j + len] as int)) as u16);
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
proof fn lemma_ntt_blocks_pointwise(
    f: Seq<u16>,
    orig: Seq<u16>,
    len: int,
    i0: int,
    i: int,
    start: int,
)
    requires
        f.len() == 256,
        orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
        0 <= start && start <= 256,
        start % (2 * len) == 0,
        i == i0 + start / (2 * len),
        forall|m: int| 0 <= m < start ==> f[m] == spec_ntt_layer_fn(orig, len, i0, m),
        forall|m: int| start <= m < 256 ==> f[m] == orig[m],
    ensures
        spec_ntt_blocks(f, len, i, start).0.len() == 256,
        spec_ntt_blocks(f, len, i, start).1 == i0 + 128int / len,
        forall|m: int| 0 <= m < 256
            ==> spec_ntt_blocks(f, len, i, start).0[m] == spec_ntt_layer_fn(orig, len, i0, m),
    decreases (if start < 256 { 256 - start } else { 0int }),
{
    if start < 256 {
        let f2 = spec_ntt_bfly(f, len, spec_zeta(i), start, start + len);
        lemma_ntt_blocks_pointwise_step(f, orig, len, i0, i, start);
        lemma_ntt_blocks_pointwise(f2, orig, len, i0, i + 1, start + 2 * len);
    } else {
        assert(start == 256);
        assert(256int / (2 * len) == 128int / len) by {
            if len == 128 {
                assert(256int / (2int * 128int) == 1 && 128int / 128int == 1);
            } else if len == 64 {
                assert(256int / (2int * 64int) == 2 && 128int / 64int == 2);
            } else if len == 32 {
                assert(256int / (2int * 32int) == 4 && 128int / 32int == 4);
            } else if len == 16 {
                assert(256int / (2int * 16int) == 8 && 128int / 16int == 8);
            } else if len == 8 {
                assert(256int / (2int * 8int) == 16 && 128int / 8int == 16);
            } else if len == 4 {
                assert(256int / (2int * 4int) == 32 && 128int / 4int == 32);
            } else {
                assert(len == 2);
                assert(256int / (2int * 2int) == 64 && 128int / 2int == 64);
            }
        };
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_layer_spec_canon(orig: Seq<u16>, len: int, i0: int)
    requires
        orig.len() == 256,
        len == 128 || len == 64 || len == 32 || len == 16 || len == 8 || len == 4 || len == 2,
    ensures
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_ntt_layer_fn(orig, len, i0, m) < 3329u16,
{
    assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_ntt_layer_fn(orig, len, i0, m) < 3329u16 by {
        let pos = m % (2 * len);
        if pos < len {
            let t = spec_mul_q(spec_zeta(i0 + m / (2 * len)), orig[m + len] as int);
            assert(0 <= spec_add_q(orig[m] as int, t) && spec_add_q(orig[m] as int, t) < 3329);
        } else {
            let t = spec_mul_q(spec_zeta(i0 + m / (2 * len)), orig[m] as int);
            assert(0 <= spec_sub_q(orig[m - len] as int, t) && spec_sub_q(orig[m - len] as int, t) < 3329);
        }
    }
}

/// Core congruence proof for one NTT butterfly lane using centered Montgomery twiddle `z_m`.
#[verifier::spinoff_prover]
proof fn lemma_ntt_bfly_lane_math(a_i16: i16, b_i16: i16, z_m: i16, a_c: u16, b_c: u16, z: int)
    requires
        -3328 <= a_i16 as int && a_i16 as int <= 3328,
        -3328 <= b_i16 as int && b_i16 as int <= 3328,
        -1664 <= z_m as int && z_m as int <= 1664,
        a_c < 3329u16 && b_c < 3329u16,
        (a_i16 as int) % 3329 == a_c as int,
        (b_i16 as int) % 3329 == b_c as int,
        (z_m as int) % 3329 == (z * 65536) % 3329,
    ensures
        ({
            let t = spec_mont_i16(b_i16, z_m);
            let r_hi = spec_barrett_i16(a_i16.wrapping_add(t));
            let r_lo = spec_barrett_i16(a_i16.wrapping_sub(t));
            -1664 <= r_hi as int && r_hi as int <= 1664
                && -1664 <= r_lo as int && r_lo as int <= 1664
                && (r_hi as int) % 3329 == spec_add_q(a_c as int, spec_mul_q(z, b_c as int))
                && (r_lo as int) % 3329 == spec_sub_q(a_c as int, spec_mul_q(z, b_c as int))
        }),
{
    let t = spec_mont_i16(b_i16, z_m);
    lemma_mont_mul_twiddle_congr(b_i16, z_m, b_c as int, z);
    assert((t as int) % 3329 == spec_mul_q(z, b_c as int)) by {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(b_c as int, z, 3329);
        assert((b_c as int) * z == z * (b_c as int)) by (nonlinear_arith);
    };
    let s_hi = a_i16.wrapping_add(t);
    let s_lo = a_i16.wrapping_sub(t);
    assert(s_hi as int == (a_i16 as int) + (t as int));
    assert(s_lo as int == (a_i16 as int) - (t as int));
    let r_hi = spec_barrett_i16(s_hi);
    let r_lo = spec_barrett_i16(s_lo);
    lemma_barrett_i16_math(s_hi);
    lemma_barrett_i16_math(s_lo);
    assert((r_hi as int) % 3329 == spec_add_q(a_c as int, spec_mul_q(z, b_c as int))) by {
        vstd::arithmetic::div_mod::lemma_add_mod_noop(a_i16 as int, t as int, 3329);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(a_c as int, spec_mul_q(z, b_c as int), 3329);
    };
    assert((r_lo as int) % 3329 == spec_sub_q(a_c as int, spec_mul_q(z, b_c as int))) by {
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(a_i16 as int, t as int, 3329);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(a_c as int, 3329 - spec_mul_q(z, b_c as int), 3329);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, (a_c as int) - spec_mul_q(z, b_c as int), 3329);
    };
}

// ============================================================================
// Address & SIMD Lane Permutation Lemmas
// ============================================================================

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_sib1_disp(s: SpecConcreteState, base: u8, index: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128,
        base < 16u8,
        index < 16u8,
        0 <= disp && disp <= 256,
        spec_reg64(s, index) <= 512,
        (spec_reg64(s, base) as nat) + (spec_reg64(s, index) as nat) + (disp as nat) < (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 1u8)), disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (spec_reg64(s, index) as int) + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base);
    let iv = spec_reg64(s, index);
    assert(iv.wrapping_mul(1u64) == iv);
    assert(bv.wrapping_add(iv).wrapping_add(disp as u64) == ((bv as nat) + (iv as nat) + (disp as nat)) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_sib2_disp(s: SpecConcreteState, base: u8, index: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128,
        base < 16u8,
        index < 16u8,
        0 <= disp && disp <= 32,
        spec_reg64(s, index) < 16,
        (spec_reg64(s, base) as nat) + 256 <= (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 2u8)), disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (spec_reg64(s, index) as int) * 2 + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base);
    let iv = spec_reg64(s, index);
    assert(bv.wrapping_add(iv.wrapping_mul(2u64)).wrapping_add(disp as u64)
        == ((bv as int) + (iv as int) * 2 + (disp as int)) as u64);
}

spec fn spec_ntt_gprs_eq(a: SpecConcreteState, b: SpecConcreteState) -> bool {
    spec_reg64(b, REG_RBP) == spec_reg64(a, REG_RBP)
        && spec_reg64(b, REG_RBX) == spec_reg64(a, REG_RBX)
        && spec_reg64(b, REG_R8) == spec_reg64(a, REG_R8)
        && spec_reg64(b, REG_R9) == spec_reg64(a, REG_R9)
        && spec_reg64(b, REG_R12) == spec_reg64(a, REG_R12)
        && spec_reg64(b, REG_R14) == spec_reg64(a, REG_R14)
        && spec_reg64(b, REG_R15) == spec_reg64(a, REG_R15)
}

proof fn lemma_mem_i16_eq_outside_ntt(m1: Map<u64, u8>, m2: Map<u64, u8>, base: u64, len: nat, ptr: u64, idx: int)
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

proof fn lemma_mem_i16_table_eq_outside_ntt(m1: Map<u64, u8>, m2: Map<u64, u8>, base: u64, len: nat, ptr: u64, tbl: Seq<i16>)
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
        lemma_mem_i16_eq_outside_ntt(m1, m2, base, len, ptr, k);
    };
}

proof fn lemma_mem_eq_outside_trans_ntt(m1: Map<u64, u8>, m2: Map<u64, u8>, m3: Map<u64, u8>, base: u64, len: nat)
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

proof fn lemma_ntt_restore_saved_mem(s0: SpecConcreteState, s29: SpecConcreteState, s_l6: SpecConcreteState, rsp0: u64, f_ptr: u64)
    requires
        (rsp0 as nat) >= 200,
        (rsp0 as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(f_ptr, 512, rsp0.wrapping_sub(200u64), 200),
        spec_ranges_disjoint(f_ptr, 512, rsp0, 8),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp0.wrapping_sub(200u64), 200),
        spec_mem_eq_outside(s29.mem, s_l6.mem, f_ptr, 512),
        spec_read_u64_mem(s29.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s29.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s29.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s29.mem, (rsp0 - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s29.mem, (rsp0 - 40) as u64) == spec_reg64(s0, REG_R13),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s29.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
    ensures
        spec_read_u64_mem(s_l6.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_l6.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_l6.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_l6.mem, (rsp0 - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_l6.mem, (rsp0 - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_l6.mem, rsp0) == spec_read_u64_mem(s0.mem, rsp0),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_l6.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
        forall|a: u64|
            !((rsp0.wrapping_sub(200u64) as nat) <= (a as nat) && (a as nat) < (rsp0.wrapping_sub(200u64) as nat) + 200)
            && !((f_ptr as nat) <= (a as nat) && (a as nat) < (f_ptr as nat) + 512)
                ==> #[trigger] s_l6.mem[a] == s0.mem[a],
{
    assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 implies #[trigger] s_l6.mem[((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k] by {
        let a = ((rsp0.wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64;
        assert(s_l6.mem[a] == s29.mem[a]);
    };
    assert forall|a: u64|
        !((rsp0.wrapping_sub(200u64) as nat) <= (a as nat) && (a as nat) < (rsp0.wrapping_sub(200u64) as nat) + 200)
        && !((f_ptr as nat) <= (a as nat) && (a as nat) < (f_ptr as nat) + 512)
            implies #[trigger] s_l6.mem[a] == s0.mem[a] by {
        assert(s_l6.mem[a] == s29.mem[a] && s29.mem[a] == s0.mem[a]);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_base_disp_ntt(s: SpecConcreteState, base: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128,
        base < 16u8,
        0 <= disp && disp <= 256,
        (spec_reg64(s, base) as nat) + (disp as nat) < (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: None, disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base);
    assert(bv.wrapping_add(disp as u64) == ((bv as nat) + (disp as nat)) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_vperm2i128_i16(a: Seq<u8>, b: Seq<u8>, imm: u8, k: int)
    requires
        a.len() == 32,
        b.len() == 32,
        imm == 0x20u8 || imm == 0x31u8,
        0 <= k < 16,
    ensures
        spec_ymm_i16(spec_eval_simd_bin_imm(SimdBinImmOp::Vperm2i128, a, b, imm), k)
            == (if imm == 0x20u8 {
                if k < 8 { spec_ymm_i16(a, k) } else { spec_ymm_i16(b, k - 8) }
            } else {
                if k < 8 { spec_ymm_i16(a, k + 8) } else { spec_ymm_i16(b, k) }
            }),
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
            assert(out[2 * k] == a[2 * k] && out[2 * k + 1] == a[2 * k + 1]);
        } else {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k) == b[2 * (k - 8)]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x20u8, 2 * k + 1) == b[2 * (k - 8) + 1]);
            assert(out[2 * k] == b[2 * (k - 8)] && out[2 * k + 1] == b[2 * (k - 8) + 1]);
        }
    } else {
        assert((0x31u8 & 0x0fu8) == 1u8 && ((0x31u8 >> 4u8) & 0x0fu8) == 3u8
            && (1u8 & 0x08u8) == 0u8 && (3u8 & 0x08u8) == 0u8
            && (1u8 & 3u8) == 1u8 && (3u8 & 3u8) == 3u8) by (bit_vector);
        if k < 8 {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k) == a[2 * (k + 8)]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k + 1) == a[2 * (k + 8) + 1]);
            assert(out[2 * k] == a[2 * (k + 8)] && out[2 * k + 1] == a[2 * (k + 8) + 1]);
        } else {
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k) == b[2 * k]);
            assert(spec_eval_simd_bin_imm_byte(SimdBinImmOp::Vperm2i128, a, b, 0x31u8, 2 * k + 1) == b[2 * k + 1]);
            assert(out[2 * k] == b[2 * k] && out[2 * k + 1] == b[2 * k + 1]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_vpunpckqdq_i16(is_hi: bool, a: Seq<u8>, b: Seq<u8>, k: int)
    requires
        a.len() == 32,
        b.len() == 32,
        0 <= k < 16,
    ensures
        spec_ymm_i16(
            spec_eval_simd_bin(if is_hi { SimdAluOp::Vpunpckhqdq } else { SimdAluOp::Vpunpcklqdq }, a, b),
            k,
        ) == (
            if !is_hi {
                if k < 4 { spec_ymm_i16(a, k) }
                else if k < 8 { spec_ymm_i16(b, k - 4) }
                else if k < 12 { spec_ymm_i16(a, k) }
                else { spec_ymm_i16(b, k - 4) }
            } else {
                if k < 4 { spec_ymm_i16(a, k + 4) }
                else if k < 8 { spec_ymm_i16(b, k) }
                else if k < 12 { spec_ymm_i16(a, k + 4) }
                else { spec_ymm_i16(b, k) }
            }
        ),
{
    let op = if is_hi { SimdAluOp::Vpunpckhqdq } else { SimdAluOp::Vpunpcklqdq };
    let out = spec_eval_simd_bin(op, a, b);
    assert(out.len() == 32);
    if !is_hi {
        if k < 4 {
            assert(out[2 * k] == a[2 * k] && out[2 * k + 1] == a[2 * k + 1]);
        } else if k < 8 {
            assert(out[2 * k] == b[2 * (k - 4)] && out[2 * k + 1] == b[2 * (k - 4) + 1]);
        } else if k < 12 {
            assert(out[2 * k] == a[2 * k] && out[2 * k + 1] == a[2 * k + 1]);
        } else {
            assert(out[2 * k] == b[2 * (k - 4)] && out[2 * k + 1] == b[2 * (k - 4) + 1]);
        }
    } else {
        if k < 4 {
            assert(out[2 * k] == a[2 * (k + 4)] && out[2 * k + 1] == a[2 * (k + 4) + 1]);
        } else if k < 8 {
            assert(out[2 * k] == b[2 * k] && out[2 * k + 1] == b[2 * k + 1]);
        } else if k < 12 {
            assert(out[2 * k] == a[2 * (k + 4)] && out[2 * k + 1] == a[2 * (k + 4) + 1]);
        } else {
            assert(out[2 * k] == b[2 * k] && out[2 * k + 1] == b[2 * k + 1]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_vpshufd_d8_i16(a: Seq<u8>, k: int)
    requires
        a.len() == 32,
        0 <= k < 16,
    ensures
        spec_ymm_i16(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, a, 0xd8u8), k)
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
    assert(((0xd8u8 >> 0u8) & 3u8) == 0u8 && ((0xd8u8 >> 2u8) & 3u8) == 2u8
        && ((0xd8u8 >> 4u8) & 3u8) == 1u8 && ((0xd8u8 >> 6u8) & 3u8) == 3u8) by (bit_vector);
    let base = if k < 8 { 0int } else { 8int };
    let r = k - base;
    let d = r / 2;
    let sd = if d == 0 { 0int } else if d == 1 { 2int } else if d == 2 { 1int } else { 3int };
    let src_k = base + sd * 2 + (r % 2);
    assert(spec_eval_simd_shuffle_imm_byte(SimdShuffleImmOp::Vpshufd, a, 0xd8u8, 2 * k) == a[2 * src_k]);
    assert(spec_eval_simd_shuffle_imm_byte(SimdShuffleImmOp::Vpshufd, a, 0xd8u8, 2 * k + 1) == a[2 * src_k + 1]);
    assert(out[2 * k] == a[2 * src_k] && out[2 * k + 1] == a[2 * src_k + 1]);
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_mem_load_i16(mem: Map<u64, u8>, ea: u64, k: int)
    requires 0 <= k < 16, (ea as nat) + 32 <= (u64::MAX as nat) + 1,
    ensures spec_ymm_i16(Seq::new(32, |i: int| mem[((ea as int) + i) as u64]), k) == spec_mem_i16(mem, ea, k),
{
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_mem_store_i16(mem: Map<u64, u8>, ea: u64, val: Seq<u8>, k: int)
    requires
        val.len() == 32,
        0 <= k < 16,
        (ea as nat) + 32 <= (u64::MAX as nat) + 1,
        forall|i: int| 0 <= i < 32 ==> #[trigger] mem[((ea as int) + i) as u64] == val[i],
    ensures
        spec_mem_i16(mem, ea, k) == spec_ymm_i16(val, k),
{
    let a = ((ea as int) + k * 2) as u64;
    assert(mem[((ea as int) + (2 * k)) as u64] == val[2 * k] && ((ea as int) + (2 * k)) as u64 == a);
    assert(mem[((ea as int) + (2 * k + 1)) as u64] == val[2 * k + 1] && ((ea as int) + (2 * k + 1)) as u64 == (a + 1u64) as u64);
}

// ============================================================================
// Shared 17-Instruction NTT Butterfly Core (70 bytes, identical in L0..L5)
// ============================================================================


#[verifier::opaque]
spec fn spec_ntt_code() -> Seq<u8> {
    UWS_MLKEM_NTT_AVX2_BYTES@
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_bfly_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code.subrange(0x00a6, 0x00ec) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x00a6] == 0xc5u8 && code[0x00a7] == 0xf5u8 && code[0x00a8] == 0xd5u8 && code[0x00a9] == 0xdau8 && code[0x00aa] == 0xc5u8 && code[0x00ab] == 0xf5u8 && code[0x00ac] == 0xe5u8 && code[0x00ad] == 0xe2u8,
        code[0x00ae] == 0xc5u8 && code[0x00af] == 0x95u8 && code[0x00b0] == 0xd5u8 && code[0x00b1] == 0xdbu8 && code[0x00b2] == 0xc5u8 && code[0x00b3] == 0x9du8 && code[0x00b4] == 0xe5u8 && code[0x00b5] == 0xdbu8,
        code[0x00b6] == 0xc5u8 && code[0x00b7] == 0xddu8 && code[0x00b8] == 0xf9u8 && code[0x00b9] == 0xebu8 && code[0x00ba] == 0xc5u8 && code[0x00bb] == 0xfdu8 && code[0x00bc] == 0xfdu8 && code[0x00bd] == 0xcdu8,
        code[0x00be] == 0xc5u8 && code[0x00bf] == 0xfdu8 && code[0x00c0] == 0xf9u8 && code[0x00c1] == 0xc5u8 && code[0x00c2] == 0xc5u8 && code[0x00c3] == 0x8du8 && code[0x00c4] == 0xe5u8 && code[0x00c5] == 0xd9u8,
        code[0x00c6] == 0xc5u8 && code[0x00c7] == 0x85u8 && code[0x00c8] == 0xfdu8 && code[0x00c9] == 0xdbu8 && code[0x00ca] == 0xc5u8 && code[0x00cb] == 0xe5u8 && code[0x00cc] == 0x71u8 && code[0x00cd] == 0xe3u8,
        code[0x00ce] == 0x0au8 && code[0x00cf] == 0xc5u8 && code[0x00d0] == 0x9du8 && code[0x00d1] == 0xd5u8 && code[0x00d2] == 0xdbu8 && code[0x00d3] == 0xc5u8 && code[0x00d4] == 0xf5u8 && code[0x00d5] == 0xf9u8,
        code[0x00d6] == 0xcbu8 && code[0x00d7] == 0xc5u8 && code[0x00d8] == 0x8du8 && code[0x00d9] == 0xe5u8 && code[0x00da] == 0xd8u8 && code[0x00db] == 0xc5u8 && code[0x00dc] == 0x85u8 && code[0x00dd] == 0xfdu8,
        code[0x00de] == 0xdbu8 && code[0x00df] == 0xc5u8 && code[0x00e0] == 0xe5u8 && code[0x00e1] == 0x71u8 && code[0x00e2] == 0xe3u8 && code[0x00e3] == 0x0au8 && code[0x00e4] == 0xc5u8 && code[0x00e5] == 0x9du8,
        code[0x00e6] == 0xd5u8 && code[0x00e7] == 0xdbu8 && code[0x00e8] == 0xc5u8 && code[0x00e9] == 0xfdu8 && code[0x00ea] == 0xf9u8 && code[0x00eb] == 0xc3u8,
        code.subrange(0x012c, 0x0172) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x012c] == 0xc5u8 && code[0x012d] == 0xf5u8 && code[0x012e] == 0xd5u8 && code[0x012f] == 0xdau8 && code[0x0130] == 0xc5u8 && code[0x0131] == 0xf5u8 && code[0x0132] == 0xe5u8 && code[0x0133] == 0xe2u8,
        code[0x0134] == 0xc5u8 && code[0x0135] == 0x95u8 && code[0x0136] == 0xd5u8 && code[0x0137] == 0xdbu8 && code[0x0138] == 0xc5u8 && code[0x0139] == 0x9du8 && code[0x013a] == 0xe5u8 && code[0x013b] == 0xdbu8,
        code[0x013c] == 0xc5u8 && code[0x013d] == 0xddu8 && code[0x013e] == 0xf9u8 && code[0x013f] == 0xebu8 && code[0x0140] == 0xc5u8 && code[0x0141] == 0xfdu8 && code[0x0142] == 0xfdu8 && code[0x0143] == 0xcdu8,
        code[0x0144] == 0xc5u8 && code[0x0145] == 0xfdu8 && code[0x0146] == 0xf9u8 && code[0x0147] == 0xc5u8 && code[0x0148] == 0xc5u8 && code[0x0149] == 0x8du8 && code[0x014a] == 0xe5u8 && code[0x014b] == 0xd9u8,
        code[0x014c] == 0xc5u8 && code[0x014d] == 0x85u8 && code[0x014e] == 0xfdu8 && code[0x014f] == 0xdbu8 && code[0x0150] == 0xc5u8 && code[0x0151] == 0xe5u8 && code[0x0152] == 0x71u8 && code[0x0153] == 0xe3u8,
        code[0x0154] == 0x0au8 && code[0x0155] == 0xc5u8 && code[0x0156] == 0x9du8 && code[0x0157] == 0xd5u8 && code[0x0158] == 0xdbu8 && code[0x0159] == 0xc5u8 && code[0x015a] == 0xf5u8 && code[0x015b] == 0xf9u8,
        code[0x015c] == 0xcbu8 && code[0x015d] == 0xc5u8 && code[0x015e] == 0x8du8 && code[0x015f] == 0xe5u8 && code[0x0160] == 0xd8u8 && code[0x0161] == 0xc5u8 && code[0x0162] == 0x85u8 && code[0x0163] == 0xfdu8,
        code[0x0164] == 0xdbu8 && code[0x0165] == 0xc5u8 && code[0x0166] == 0xe5u8 && code[0x0167] == 0x71u8 && code[0x0168] == 0xe3u8 && code[0x0169] == 0x0au8 && code[0x016a] == 0xc5u8 && code[0x016b] == 0x9du8,
        code[0x016c] == 0xd5u8 && code[0x016d] == 0xdbu8 && code[0x016e] == 0xc5u8 && code[0x016f] == 0xfdu8 && code[0x0170] == 0xf9u8 && code[0x0171] == 0xc3u8,
        code.subrange(0x01bc, 0x0202) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x01bc] == 0xc5u8 && code[0x01bd] == 0xf5u8 && code[0x01be] == 0xd5u8 && code[0x01bf] == 0xdau8 && code[0x01c0] == 0xc5u8 && code[0x01c1] == 0xf5u8 && code[0x01c2] == 0xe5u8 && code[0x01c3] == 0xe2u8,
        code[0x01c4] == 0xc5u8 && code[0x01c5] == 0x95u8 && code[0x01c6] == 0xd5u8 && code[0x01c7] == 0xdbu8 && code[0x01c8] == 0xc5u8 && code[0x01c9] == 0x9du8 && code[0x01ca] == 0xe5u8 && code[0x01cb] == 0xdbu8,
        code[0x01cc] == 0xc5u8 && code[0x01cd] == 0xddu8 && code[0x01ce] == 0xf9u8 && code[0x01cf] == 0xebu8 && code[0x01d0] == 0xc5u8 && code[0x01d1] == 0xfdu8 && code[0x01d2] == 0xfdu8 && code[0x01d3] == 0xcdu8,
        code[0x01d4] == 0xc5u8 && code[0x01d5] == 0xfdu8 && code[0x01d6] == 0xf9u8 && code[0x01d7] == 0xc5u8 && code[0x01d8] == 0xc5u8 && code[0x01d9] == 0x8du8 && code[0x01da] == 0xe5u8 && code[0x01db] == 0xd9u8,
        code[0x01dc] == 0xc5u8 && code[0x01dd] == 0x85u8 && code[0x01de] == 0xfdu8 && code[0x01df] == 0xdbu8 && code[0x01e0] == 0xc5u8 && code[0x01e1] == 0xe5u8 && code[0x01e2] == 0x71u8 && code[0x01e3] == 0xe3u8,
        code[0x01e4] == 0x0au8 && code[0x01e5] == 0xc5u8 && code[0x01e6] == 0x9du8 && code[0x01e7] == 0xd5u8 && code[0x01e8] == 0xdbu8 && code[0x01e9] == 0xc5u8 && code[0x01ea] == 0xf5u8 && code[0x01eb] == 0xf9u8,
        code[0x01ec] == 0xcbu8 && code[0x01ed] == 0xc5u8 && code[0x01ee] == 0x8du8 && code[0x01ef] == 0xe5u8 && code[0x01f0] == 0xd8u8 && code[0x01f1] == 0xc5u8 && code[0x01f2] == 0x85u8 && code[0x01f3] == 0xfdu8,
        code[0x01f4] == 0xdbu8 && code[0x01f5] == 0xc5u8 && code[0x01f6] == 0xe5u8 && code[0x01f7] == 0x71u8 && code[0x01f8] == 0xe3u8 && code[0x01f9] == 0x0au8 && code[0x01fa] == 0xc5u8 && code[0x01fb] == 0x9du8,
        code[0x01fc] == 0xd5u8 && code[0x01fd] == 0xdbu8 && code[0x01fe] == 0xc5u8 && code[0x01ff] == 0xfdu8 && code[0x0200] == 0xf9u8 && code[0x0201] == 0xc3u8,
        code.subrange(0x0241, 0x0287) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x0241] == 0xc5u8 && code[0x0242] == 0xf5u8 && code[0x0243] == 0xd5u8 && code[0x0244] == 0xdau8 && code[0x0245] == 0xc5u8 && code[0x0246] == 0xf5u8 && code[0x0247] == 0xe5u8 && code[0x0248] == 0xe2u8,
        code[0x0249] == 0xc5u8 && code[0x024a] == 0x95u8 && code[0x024b] == 0xd5u8 && code[0x024c] == 0xdbu8 && code[0x024d] == 0xc5u8 && code[0x024e] == 0x9du8 && code[0x024f] == 0xe5u8 && code[0x0250] == 0xdbu8,
        code[0x0251] == 0xc5u8 && code[0x0252] == 0xddu8 && code[0x0253] == 0xf9u8 && code[0x0254] == 0xebu8 && code[0x0255] == 0xc5u8 && code[0x0256] == 0xfdu8 && code[0x0257] == 0xfdu8 && code[0x0258] == 0xcdu8,
        code[0x0259] == 0xc5u8 && code[0x025a] == 0xfdu8 && code[0x025b] == 0xf9u8 && code[0x025c] == 0xc5u8 && code[0x025d] == 0xc5u8 && code[0x025e] == 0x8du8 && code[0x025f] == 0xe5u8 && code[0x0260] == 0xd9u8,
        code[0x0261] == 0xc5u8 && code[0x0262] == 0x85u8 && code[0x0263] == 0xfdu8 && code[0x0264] == 0xdbu8 && code[0x0265] == 0xc5u8 && code[0x0266] == 0xe5u8 && code[0x0267] == 0x71u8 && code[0x0268] == 0xe3u8,
        code[0x0269] == 0x0au8 && code[0x026a] == 0xc5u8 && code[0x026b] == 0x9du8 && code[0x026c] == 0xd5u8 && code[0x026d] == 0xdbu8 && code[0x026e] == 0xc5u8 && code[0x026f] == 0xf5u8 && code[0x0270] == 0xf9u8,
        code[0x0271] == 0xcbu8 && code[0x0272] == 0xc5u8 && code[0x0273] == 0x8du8 && code[0x0274] == 0xe5u8 && code[0x0275] == 0xd8u8 && code[0x0276] == 0xc5u8 && code[0x0277] == 0x85u8 && code[0x0278] == 0xfdu8,
        code[0x0279] == 0xdbu8 && code[0x027a] == 0xc5u8 && code[0x027b] == 0xe5u8 && code[0x027c] == 0x71u8 && code[0x027d] == 0xe3u8 && code[0x027e] == 0x0au8 && code[0x027f] == 0xc5u8 && code[0x0280] == 0x9du8,
        code[0x0281] == 0xd5u8 && code[0x0282] == 0xdbu8 && code[0x0283] == 0xc5u8 && code[0x0284] == 0xfdu8 && code[0x0285] == 0xf9u8 && code[0x0286] == 0xc3u8,
        code.subrange(0x02bc, 0x0302) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x02bc] == 0xc5u8 && code[0x02bd] == 0xf5u8 && code[0x02be] == 0xd5u8 && code[0x02bf] == 0xdau8 && code[0x02c0] == 0xc5u8 && code[0x02c1] == 0xf5u8 && code[0x02c2] == 0xe5u8 && code[0x02c3] == 0xe2u8,
        code[0x02c4] == 0xc5u8 && code[0x02c5] == 0x95u8 && code[0x02c6] == 0xd5u8 && code[0x02c7] == 0xdbu8 && code[0x02c8] == 0xc5u8 && code[0x02c9] == 0x9du8 && code[0x02ca] == 0xe5u8 && code[0x02cb] == 0xdbu8,
        code[0x02cc] == 0xc5u8 && code[0x02cd] == 0xddu8 && code[0x02ce] == 0xf9u8 && code[0x02cf] == 0xebu8 && code[0x02d0] == 0xc5u8 && code[0x02d1] == 0xfdu8 && code[0x02d2] == 0xfdu8 && code[0x02d3] == 0xcdu8,
        code[0x02d4] == 0xc5u8 && code[0x02d5] == 0xfdu8 && code[0x02d6] == 0xf9u8 && code[0x02d7] == 0xc5u8 && code[0x02d8] == 0xc5u8 && code[0x02d9] == 0x8du8 && code[0x02da] == 0xe5u8 && code[0x02db] == 0xd9u8,
        code[0x02dc] == 0xc5u8 && code[0x02dd] == 0x85u8 && code[0x02de] == 0xfdu8 && code[0x02df] == 0xdbu8 && code[0x02e0] == 0xc5u8 && code[0x02e1] == 0xe5u8 && code[0x02e2] == 0x71u8 && code[0x02e3] == 0xe3u8,
        code[0x02e4] == 0x0au8 && code[0x02e5] == 0xc5u8 && code[0x02e6] == 0x9du8 && code[0x02e7] == 0xd5u8 && code[0x02e8] == 0xdbu8 && code[0x02e9] == 0xc5u8 && code[0x02ea] == 0xf5u8 && code[0x02eb] == 0xf9u8,
        code[0x02ec] == 0xcbu8 && code[0x02ed] == 0xc5u8 && code[0x02ee] == 0x8du8 && code[0x02ef] == 0xe5u8 && code[0x02f0] == 0xd8u8 && code[0x02f1] == 0xc5u8 && code[0x02f2] == 0x85u8 && code[0x02f3] == 0xfdu8,
        code[0x02f4] == 0xdbu8 && code[0x02f5] == 0xc5u8 && code[0x02f6] == 0xe5u8 && code[0x02f7] == 0x71u8 && code[0x02f8] == 0xe3u8 && code[0x02f9] == 0x0au8 && code[0x02fa] == 0xc5u8 && code[0x02fb] == 0x9du8,
        code[0x02fc] == 0xd5u8 && code[0x02fd] == 0xdbu8 && code[0x02fe] == 0xc5u8 && code[0x02ff] == 0xfdu8 && code[0x0300] == 0xf9u8 && code[0x0301] == 0xc3u8,
        code.subrange(0x034d, 0x0393) == seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8],
        code[0x034d] == 0xc5u8 && code[0x034e] == 0xf5u8 && code[0x034f] == 0xd5u8 && code[0x0350] == 0xdau8 && code[0x0351] == 0xc5u8 && code[0x0352] == 0xf5u8 && code[0x0353] == 0xe5u8 && code[0x0354] == 0xe2u8,
        code[0x0355] == 0xc5u8 && code[0x0356] == 0x95u8 && code[0x0357] == 0xd5u8 && code[0x0358] == 0xdbu8 && code[0x0359] == 0xc5u8 && code[0x035a] == 0x9du8 && code[0x035b] == 0xe5u8 && code[0x035c] == 0xdbu8,
        code[0x035d] == 0xc5u8 && code[0x035e] == 0xddu8 && code[0x035f] == 0xf9u8 && code[0x0360] == 0xebu8 && code[0x0361] == 0xc5u8 && code[0x0362] == 0xfdu8 && code[0x0363] == 0xfdu8 && code[0x0364] == 0xcdu8,
        code[0x0365] == 0xc5u8 && code[0x0366] == 0xfdu8 && code[0x0367] == 0xf9u8 && code[0x0368] == 0xc5u8 && code[0x0369] == 0xc5u8 && code[0x036a] == 0x8du8 && code[0x036b] == 0xe5u8 && code[0x036c] == 0xd9u8,
        code[0x036d] == 0xc5u8 && code[0x036e] == 0x85u8 && code[0x036f] == 0xfdu8 && code[0x0370] == 0xdbu8 && code[0x0371] == 0xc5u8 && code[0x0372] == 0xe5u8 && code[0x0373] == 0x71u8 && code[0x0374] == 0xe3u8,
        code[0x0375] == 0x0au8 && code[0x0376] == 0xc5u8 && code[0x0377] == 0x9du8 && code[0x0378] == 0xd5u8 && code[0x0379] == 0xdbu8 && code[0x037a] == 0xc5u8 && code[0x037b] == 0xf5u8 && code[0x037c] == 0xf9u8,
        code[0x037d] == 0xcbu8 && code[0x037e] == 0xc5u8 && code[0x037f] == 0x8du8 && code[0x0380] == 0xe5u8 && code[0x0381] == 0xd8u8 && code[0x0382] == 0xc5u8 && code[0x0383] == 0x85u8 && code[0x0384] == 0xfdu8,
        code[0x0385] == 0xdbu8 && code[0x0386] == 0xc5u8 && code[0x0387] == 0xe5u8 && code[0x0388] == 0x71u8 && code[0x0389] == 0xe3u8 && code[0x038a] == 0x0au8 && code[0x038b] == 0xc5u8 && code[0x038c] == 0x9du8,
        code[0x038d] == 0xd5u8 && code[0x038e] == 0xdbu8 && code[0x038f] == 0xc5u8 && code[0x0390] == 0xfdu8 && code[0x0391] == 0xf9u8 && code[0x0392] == 0xc3u8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x00a6, 0x00ec) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x012c, 0x0172) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x01bc, 0x0202) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0241, 0x0287) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x02bc, 0x0302) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x034d, 0x0393) =~= seq![0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l0_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x0098] == 0xc5u8 && code[0x0099] == 0xfeu8 && code[0x009a] == 0x6fu8 && code[0x009b] == 0x04u8 && code[0x009c] == 0x31u8 && code[0x009d] == 0xc5u8 && code[0x009e] == 0xfeu8 && code[0x009f] == 0x6fu8,
        code[0x00a0] == 0x8cu8 && code[0x00a1] == 0x31u8 && code[0x00a2] == 0x00u8 && code[0x00a3] == 0x01u8 && code[0x00a4] == 0x00u8 && code[0x00a5] == 0x00u8,
        code[0x00ec] == 0xc5u8 && code[0x00ed] == 0xfeu8 && code[0x00ee] == 0x7fu8 && code[0x00ef] == 0x0cu8 && code[0x00f0] == 0x31u8 && code[0x00f1] == 0xc5u8 && code[0x00f2] == 0xfeu8 && code[0x00f3] == 0x7fu8,
        code[0x00f4] == 0x84u8 && code[0x00f5] == 0x31u8 && code[0x00f6] == 0x00u8 && code[0x00f7] == 0x01u8 && code[0x00f8] == 0x00u8 && code[0x00f9] == 0x00u8 && code[0x00fa] == 0x48u8 && code[0x00fb] == 0x83u8,
        code[0x00fc] == 0xc6u8 && code[0x00fd] == 0x20u8 && code[0x00fe] == 0x48u8 && code[0x00ff] == 0x81u8 && code[0x0100] == 0xfeu8 && code[0x0101] == 0x00u8 && code[0x0102] == 0x01u8 && code[0x0103] == 0x00u8,
        code[0x0104] == 0x00u8 && code[0x0105] == 0x72u8 && code[0x0106] == 0x91u8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0098, 0x00a6) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x8cu8, 0x31u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x00ec, 0x0107) =~= seq![0xc5u8, 0xfeu8, 0x7fu8, 0x0cu8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x84u8, 0x31u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x72u8, 0x91u8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_inner_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x011e] == 0xc5u8 && code[0x011f] == 0xfeu8 && code[0x0120] == 0x6fu8 && code[0x0121] == 0x04u8 && code[0x0122] == 0x30u8 && code[0x0123] == 0xc5u8 && code[0x0124] == 0xfeu8 && code[0x0125] == 0x6fu8,
        code[0x0126] == 0x8cu8 && code[0x0127] == 0x30u8 && code[0x0128] == 0x80u8 && code[0x0129] == 0x00u8 && code[0x012a] == 0x00u8 && code[0x012b] == 0x00u8,
        code[0x0172] == 0xc5u8 && code[0x0173] == 0xfeu8 && code[0x0174] == 0x7fu8 && code[0x0175] == 0x0cu8 && code[0x0176] == 0x30u8 && code[0x0177] == 0xc5u8 && code[0x0178] == 0xfeu8 && code[0x0179] == 0x7fu8,
        code[0x017a] == 0x84u8 && code[0x017b] == 0x30u8 && code[0x017c] == 0x80u8 && code[0x017d] == 0x00u8 && code[0x017e] == 0x00u8 && code[0x017f] == 0x00u8 && code[0x0180] == 0x48u8 && code[0x0181] == 0x83u8,
        code[0x0182] == 0xc6u8 && code[0x0183] == 0x20u8 && code[0x0184] == 0x48u8 && code[0x0185] == 0x81u8 && code[0x0186] == 0xfeu8 && code[0x0187] == 0x80u8 && code[0x0188] == 0x00u8 && code[0x0189] == 0x00u8,
        code[0x018a] == 0x00u8 && code[0x018b] == 0x72u8 && code[0x018c] == 0x91u8 && code[0x018d] == 0x48u8 && code[0x018e] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x011e, 0x012c) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x30u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x8cu8, 0x30u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0172, 0x018f) =~= seq![0xc5u8, 0xfeu8, 0x7fu8, 0x0cu8, 0x30u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x84u8, 0x30u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x81u8, 0xfeu8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0x72u8, 0x91u8, 0x48u8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_outer_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x010a] == 0xc4u8 && code[0x010b] == 0xe2u8 && code[0x010c] == 0x7du8 && code[0x010d] == 0x79u8 && code[0x010e] == 0x54u8 && code[0x010f] == 0x7au8 && code[0x0110] == 0x04u8 && code[0x0111] == 0x48u8,
        code[0x0112] == 0x89u8 && code[0x0113] == 0xf8u8 && code[0x0114] == 0x48u8 && code[0x0115] == 0xc1u8 && code[0x0116] == 0xe0u8 && code[0x0117] == 0x08u8 && code[0x0118] == 0x48u8 && code[0x0119] == 0x01u8,
        code[0x011a] == 0xc8u8 && code[0x011b] == 0x48u8 && code[0x011c] == 0x31u8 && code[0x011d] == 0xf6u8,
        code[0x018f] == 0xc7u8 && code[0x0190] == 0x48u8 && code[0x0191] == 0x83u8 && code[0x0192] == 0xffu8 && code[0x0193] == 0x02u8 && code[0x0194] == 0x0fu8 && code[0x0195] == 0x82u8 && code[0x0196] == 0x70u8,
        code[0x0197] == 0xffu8 && code[0x0198] == 0xffu8 && code[0x0199] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x010a, 0x011e) =~= seq![0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x54u8, 0x7au8, 0x04u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x08u8, 0x48u8, 0x01u8, 0xc8u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x018f, 0x019a) =~= seq![0xc7u8, 0x48u8, 0x83u8, 0xffu8, 0x02u8, 0x0fu8, 0x82u8, 0x70u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_inner_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x01b1] == 0xc5u8 && code[0x01b2] == 0xfeu8 && code[0x01b3] == 0x6fu8 && code[0x01b4] == 0x04u8 && code[0x01b5] == 0x30u8 && code[0x01b6] == 0xc5u8 && code[0x01b7] == 0xfeu8 && code[0x01b8] == 0x6fu8,
        code[0x01b9] == 0x4cu8 && code[0x01ba] == 0x30u8 && code[0x01bb] == 0x40u8,
        code[0x0202] == 0xc5u8 && code[0x0203] == 0xfeu8 && code[0x0204] == 0x7fu8 && code[0x0205] == 0x0cu8 && code[0x0206] == 0x30u8 && code[0x0207] == 0xc5u8 && code[0x0208] == 0xfeu8 && code[0x0209] == 0x7fu8,
        code[0x020a] == 0x44u8 && code[0x020b] == 0x30u8 && code[0x020c] == 0x40u8 && code[0x020d] == 0x48u8 && code[0x020e] == 0x83u8 && code[0x020f] == 0xc6u8 && code[0x0210] == 0x20u8 && code[0x0211] == 0x48u8,
        code[0x0212] == 0x83u8 && code[0x0213] == 0xfeu8 && code[0x0214] == 0x40u8 && code[0x0215] == 0x72u8 && code[0x0216] == 0x9au8 && code[0x0217] == 0x48u8 && code[0x0218] == 0xffu8 && code[0x0219] == 0xc7u8,
        code[0x021a] == 0x48u8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x01b1, 0x01bc) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x04u8, 0x30u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x4cu8, 0x30u8, 0x40u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0202, 0x021b) =~= seq![0xc5u8, 0xfeu8, 0x7fu8, 0x0cu8, 0x30u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x44u8, 0x30u8, 0x40u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0x83u8, 0xfeu8, 0x40u8, 0x72u8, 0x9au8, 0x48u8, 0xffu8, 0xc7u8, 0x48u8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_outer_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x019d] == 0xc4u8 && code[0x019e] == 0xe2u8 && code[0x019f] == 0x7du8 && code[0x01a0] == 0x79u8 && code[0x01a1] == 0x54u8 && code[0x01a2] == 0x7au8 && code[0x01a3] == 0x08u8 && code[0x01a4] == 0x48u8,
        code[0x01a5] == 0x89u8 && code[0x01a6] == 0xf8u8 && code[0x01a7] == 0x48u8 && code[0x01a8] == 0xc1u8 && code[0x01a9] == 0xe0u8 && code[0x01aa] == 0x07u8 && code[0x01ab] == 0x48u8 && code[0x01ac] == 0x01u8,
        code[0x01ad] == 0xc8u8 && code[0x01ae] == 0x48u8 && code[0x01af] == 0x31u8 && code[0x01b0] == 0xf6u8,
        code[0x021b] == 0x83u8 && code[0x021c] == 0xffu8 && code[0x021d] == 0x04u8 && code[0x021e] == 0x0fu8 && code[0x021f] == 0x82u8 && code[0x0220] == 0x79u8 && code[0x0221] == 0xffu8 && code[0x0222] == 0xffu8,
        code[0x0223] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x019d, 0x01b1) =~= seq![0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x54u8, 0x7au8, 0x08u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x07u8, 0x48u8, 0x01u8, 0xc8u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x021b, 0x0224) =~= seq![0x83u8, 0xffu8, 0x04u8, 0x0fu8, 0x82u8, 0x79u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l3_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x0227] == 0xc4u8 && code[0x0228] == 0xe2u8 && code[0x0229] == 0x7du8 && code[0x022a] == 0x79u8 && code[0x022b] == 0x54u8 && code[0x022c] == 0x7au8 && code[0x022d] == 0x10u8 && code[0x022e] == 0x48u8,
        code[0x022f] == 0x89u8 && code[0x0230] == 0xf8u8 && code[0x0231] == 0x48u8 && code[0x0232] == 0xc1u8 && code[0x0233] == 0xe0u8 && code[0x0234] == 0x06u8 && code[0x0235] == 0x48u8 && code[0x0236] == 0x01u8,
        code[0x0237] == 0xc8u8 && code[0x0238] == 0xc5u8 && code[0x0239] == 0xfeu8 && code[0x023a] == 0x6fu8 && code[0x023b] == 0x00u8 && code[0x023c] == 0xc5u8 && code[0x023d] == 0xfeu8 && code[0x023e] == 0x6fu8,
        code[0x023f] == 0x48u8 && code[0x0240] == 0x20u8,
        code[0x0287] == 0xc5u8 && code[0x0288] == 0xfeu8 && code[0x0289] == 0x7fu8 && code[0x028a] == 0x08u8 && code[0x028b] == 0xc5u8 && code[0x028c] == 0xfeu8 && code[0x028d] == 0x7fu8 && code[0x028e] == 0x40u8,
        code[0x028f] == 0x20u8 && code[0x0290] == 0x48u8 && code[0x0291] == 0xffu8 && code[0x0292] == 0xc7u8 && code[0x0293] == 0x48u8 && code[0x0294] == 0x83u8 && code[0x0295] == 0xffu8 && code[0x0296] == 0x08u8,
        code[0x0297] == 0x72u8 && code[0x0298] == 0x8eu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0227, 0x0241) =~= seq![0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x54u8, 0x7au8, 0x10u8, 0x48u8, 0x89u8, 0xf8u8, 0x48u8, 0xc1u8, 0xe0u8, 0x06u8, 0x48u8, 0x01u8, 0xc8u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x00u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x48u8, 0x20u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0287, 0x0299) =~= seq![0xc5u8, 0xfeu8, 0x7fu8, 0x08u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x40u8, 0x20u8, 0x48u8, 0xffu8, 0xc7u8, 0x48u8, 0x83u8, 0xffu8, 0x08u8, 0x72u8, 0x8eu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l4_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x029f] == 0xc5u8 && code[0x02a0] == 0xfeu8 && code[0x02a1] == 0x6fu8 && code[0x02a2] == 0x34u8 && code[0x02a3] == 0x31u8 && code[0x02a4] == 0xc5u8 && code[0x02a5] == 0xfeu8 && code[0x02a6] == 0x6fu8,
        code[0x02a7] == 0x7cu8 && code[0x02a8] == 0x31u8 && code[0x02a9] == 0x20u8 && code[0x02aa] == 0xc4u8 && code[0x02ab] == 0xe3u8 && code[0x02ac] == 0x4du8 && code[0x02ad] == 0x46u8 && code[0x02ae] == 0xc7u8,
        code[0x02af] == 0x20u8 && code[0x02b0] == 0xc4u8 && code[0x02b1] == 0xe3u8 && code[0x02b2] == 0x4du8 && code[0x02b3] == 0x46u8 && code[0x02b4] == 0xcfu8 && code[0x02b5] == 0x31u8 && code[0x02b6] == 0xc4u8,
        code[0x02b7] == 0xc1u8 && code[0x02b8] == 0x7eu8 && code[0x02b9] == 0x6fu8 && code[0x02ba] == 0x14u8 && code[0x02bb] == 0x38u8,
        code[0x0302] == 0xc4u8 && code[0x0303] == 0xe3u8 && code[0x0304] == 0x75u8 && code[0x0305] == 0x46u8 && code[0x0306] == 0xf0u8 && code[0x0307] == 0x20u8 && code[0x0308] == 0xc4u8 && code[0x0309] == 0xe3u8,
        code[0x030a] == 0x75u8 && code[0x030b] == 0x46u8 && code[0x030c] == 0xf8u8 && code[0x030d] == 0x31u8 && code[0x030e] == 0xc5u8 && code[0x030f] == 0xfeu8 && code[0x0310] == 0x7fu8 && code[0x0311] == 0x34u8,
        code[0x0312] == 0x31u8 && code[0x0313] == 0xc5u8 && code[0x0314] == 0xfeu8 && code[0x0315] == 0x7fu8 && code[0x0316] == 0x7cu8 && code[0x0317] == 0x31u8 && code[0x0318] == 0x20u8 && code[0x0319] == 0x48u8,
        code[0x031a] == 0x83u8 && code[0x031b] == 0xc7u8 && code[0x031c] == 0x20u8 && code[0x031d] == 0x48u8 && code[0x031e] == 0x83u8 && code[0x031f] == 0xc6u8 && code[0x0320] == 0x40u8 && code[0x0321] == 0x48u8,
        code[0x0322] == 0x81u8 && code[0x0323] == 0xfeu8 && code[0x0324] == 0x00u8 && code[0x0325] == 0x02u8 && code[0x0326] == 0x00u8 && code[0x0327] == 0x00u8 && code[0x0328] == 0x0fu8 && code[0x0329] == 0x82u8,
        code[0x032a] == 0x71u8 && code[0x032b] == 0xffu8 && code[0x032c] == 0xffu8 && code[0x032d] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x029f, 0x02bc) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc4u8, 0xe3u8, 0x4du8, 0x46u8, 0xc7u8, 0x20u8, 0xc4u8, 0xe3u8, 0x4du8, 0x46u8, 0xcfu8, 0x31u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x38u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0302, 0x032e) =~= seq![0xc4u8, 0xe3u8, 0x75u8, 0x46u8, 0xf0u8, 0x20u8, 0xc4u8, 0xe3u8, 0x75u8, 0x46u8, 0xf8u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x0fu8, 0x82u8, 0x71u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l5_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x0334] == 0xc5u8 && code[0x0335] == 0xfeu8 && code[0x0336] == 0x6fu8 && code[0x0337] == 0x34u8 && code[0x0338] == 0x31u8 && code[0x0339] == 0xc5u8 && code[0x033a] == 0xfeu8 && code[0x033b] == 0x6fu8,
        code[0x033c] == 0x7cu8 && code[0x033d] == 0x31u8 && code[0x033e] == 0x20u8 && code[0x033f] == 0xc5u8 && code[0x0340] == 0xcdu8 && code[0x0341] == 0x6cu8 && code[0x0342] == 0xc7u8 && code[0x0343] == 0xc5u8,
        code[0x0344] == 0xcdu8 && code[0x0345] == 0x6du8 && code[0x0346] == 0xcfu8 && code[0x0347] == 0xc4u8 && code[0x0348] == 0xc1u8 && code[0x0349] == 0x7eu8 && code[0x034a] == 0x6fu8 && code[0x034b] == 0x14u8,
        code[0x034c] == 0x39u8,
        code[0x0393] == 0xc5u8 && code[0x0394] == 0xf5u8 && code[0x0395] == 0x6cu8 && code[0x0396] == 0xf0u8 && code[0x0397] == 0xc5u8 && code[0x0398] == 0xf5u8 && code[0x0399] == 0x6du8 && code[0x039a] == 0xf8u8,
        code[0x039b] == 0xc5u8 && code[0x039c] == 0xfeu8 && code[0x039d] == 0x7fu8 && code[0x039e] == 0x34u8 && code[0x039f] == 0x31u8 && code[0x03a0] == 0xc5u8 && code[0x03a1] == 0xfeu8 && code[0x03a2] == 0x7fu8,
        code[0x03a3] == 0x7cu8 && code[0x03a4] == 0x31u8 && code[0x03a5] == 0x20u8 && code[0x03a6] == 0x48u8 && code[0x03a7] == 0x83u8 && code[0x03a8] == 0xc7u8 && code[0x03a9] == 0x20u8 && code[0x03aa] == 0x48u8,
        code[0x03ab] == 0x83u8 && code[0x03ac] == 0xc6u8 && code[0x03ad] == 0x40u8 && code[0x03ae] == 0x48u8 && code[0x03af] == 0x81u8 && code[0x03b0] == 0xfeu8 && code[0x03b1] == 0x00u8 && code[0x03b2] == 0x02u8,
        code[0x03b3] == 0x00u8 && code[0x03b4] == 0x00u8 && code[0x03b5] == 0x0fu8 && code[0x03b6] == 0x82u8 && code[0x03b7] == 0x79u8 && code[0x03b8] == 0xffu8 && code[0x03b9] == 0xffu8 && code[0x03ba] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0334, 0x034d) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc5u8, 0xcdu8, 0x6cu8, 0xc7u8, 0xc5u8, 0xcdu8, 0x6du8, 0xcfu8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x39u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0393, 0x03bb) =~= seq![0xc5u8, 0xf5u8, 0x6cu8, 0xf0u8, 0xc5u8, 0xf5u8, 0x6du8, 0xf8u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x0fu8, 0x82u8, 0x79u8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l6_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
        code[0x03c1] == 0xc5u8 && code[0x03c2] == 0xfeu8 && code[0x03c3] == 0x6fu8 && code[0x03c4] == 0x34u8 && code[0x03c5] == 0x31u8 && code[0x03c6] == 0xc5u8 && code[0x03c7] == 0xfeu8 && code[0x03c8] == 0x6fu8,
        code[0x03c9] == 0x7cu8 && code[0x03ca] == 0x31u8 && code[0x03cb] == 0x20u8 && code[0x03cc] == 0xc5u8 && code[0x03cd] == 0xfdu8 && code[0x03ce] == 0x70u8 && code[0x03cf] == 0xf6u8 && code[0x03d0] == 0xd8u8,
        code[0x03d1] == 0xc5u8 && code[0x03d2] == 0xfdu8 && code[0x03d3] == 0x70u8 && code[0x03d4] == 0xffu8 && code[0x03d5] == 0xd8u8 && code[0x03d6] == 0xc5u8 && code[0x03d7] == 0xcdu8 && code[0x03d8] == 0x6cu8,
        code[0x03d9] == 0xc7u8 && code[0x03da] == 0xc5u8 && code[0x03db] == 0xcdu8 && code[0x03dc] == 0x6du8 && code[0x03dd] == 0xcfu8 && code[0x03de] == 0xc4u8 && code[0x03df] == 0xc1u8 && code[0x03e0] == 0x7eu8,
        code[0x03e1] == 0x6fu8 && code[0x03e2] == 0x14u8 && code[0x03e3] == 0x3cu8 && code[0x03e4] == 0xc5u8 && code[0x03e5] == 0xf5u8 && code[0x03e6] == 0xd5u8 && code[0x03e7] == 0xdau8 && code[0x03e8] == 0xc5u8,
        code[0x03e9] == 0xf5u8 && code[0x03ea] == 0xe5u8 && code[0x03eb] == 0xe2u8 && code[0x03ec] == 0xc5u8 && code[0x03ed] == 0x95u8 && code[0x03ee] == 0xd5u8 && code[0x03ef] == 0xdbu8 && code[0x03f0] == 0xc5u8,
        code[0x03f1] == 0x9du8 && code[0x03f2] == 0xe5u8 && code[0x03f3] == 0xdbu8 && code[0x03f4] == 0xc5u8 && code[0x03f5] == 0xddu8 && code[0x03f6] == 0xf9u8 && code[0x03f7] == 0xebu8 && code[0x03f8] == 0xc5u8,
        code[0x03f9] == 0xfdu8 && code[0x03fa] == 0xfdu8 && code[0x03fb] == 0xcdu8 && code[0x03fc] == 0xc5u8 && code[0x03fd] == 0xfdu8 && code[0x03fe] == 0xf9u8 && code[0x03ff] == 0xc5u8 && code[0x0400] == 0xc5u8,
        code[0x0401] == 0x8du8 && code[0x0402] == 0xe5u8 && code[0x0403] == 0xd9u8 && code[0x0404] == 0xc5u8 && code[0x0405] == 0x85u8 && code[0x0406] == 0xfdu8 && code[0x0407] == 0xdbu8 && code[0x0408] == 0xc5u8,
        code[0x0409] == 0xe5u8 && code[0x040a] == 0x71u8 && code[0x040b] == 0xe3u8 && code[0x040c] == 0x0au8 && code[0x040d] == 0xc5u8 && code[0x040e] == 0x9du8 && code[0x040f] == 0xd5u8 && code[0x0410] == 0xdbu8,
        code[0x0411] == 0xc5u8 && code[0x0412] == 0xf5u8 && code[0x0413] == 0xf9u8 && code[0x0414] == 0xcbu8 && code[0x0415] == 0xc5u8 && code[0x0416] == 0xe5u8 && code[0x0417] == 0x71u8 && code[0x0418] == 0xe1u8,
        code[0x0419] == 0x0fu8 && code[0x041a] == 0xc5u8 && code[0x041b] == 0x9du8 && code[0x041c] == 0xdbu8 && code[0x041d] == 0xdbu8 && code[0x041e] == 0xc5u8 && code[0x041f] == 0xf5u8 && code[0x0420] == 0xfdu8,
        code[0x0421] == 0xcbu8 && code[0x0422] == 0xc5u8 && code[0x0423] == 0x8du8 && code[0x0424] == 0xe5u8 && code[0x0425] == 0xd8u8 && code[0x0426] == 0xc5u8 && code[0x0427] == 0x85u8 && code[0x0428] == 0xfdu8,
        code[0x0429] == 0xdbu8 && code[0x042a] == 0xc5u8 && code[0x042b] == 0xe5u8 && code[0x042c] == 0x71u8 && code[0x042d] == 0xe3u8 && code[0x042e] == 0x0au8 && code[0x042f] == 0xc5u8 && code[0x0430] == 0x9du8,
        code[0x0431] == 0xd5u8 && code[0x0432] == 0xdbu8 && code[0x0433] == 0xc5u8 && code[0x0434] == 0xfdu8 && code[0x0435] == 0xf9u8 && code[0x0436] == 0xc3u8 && code[0x0437] == 0xc5u8 && code[0x0438] == 0xe5u8,
        code[0x0439] == 0x71u8 && code[0x043a] == 0xe0u8 && code[0x043b] == 0x0fu8 && code[0x043c] == 0xc5u8 && code[0x043d] == 0x9du8 && code[0x043e] == 0xdbu8 && code[0x043f] == 0xdbu8 && code[0x0440] == 0xc5u8,
        code[0x0441] == 0xfdu8 && code[0x0442] == 0xfdu8 && code[0x0443] == 0xc3u8 && code[0x0444] == 0xc5u8 && code[0x0445] == 0xf5u8 && code[0x0446] == 0x6cu8 && code[0x0447] == 0xf0u8 && code[0x0448] == 0xc5u8,
        code[0x0449] == 0xf5u8 && code[0x044a] == 0x6du8 && code[0x044b] == 0xf8u8 && code[0x044c] == 0xc5u8 && code[0x044d] == 0xfdu8 && code[0x044e] == 0x70u8 && code[0x044f] == 0xf6u8 && code[0x0450] == 0xd8u8,
        code[0x0451] == 0xc5u8 && code[0x0452] == 0xfdu8 && code[0x0453] == 0x70u8 && code[0x0454] == 0xffu8 && code[0x0455] == 0xd8u8 && code[0x0456] == 0xc5u8 && code[0x0457] == 0xfeu8 && code[0x0458] == 0x7fu8,
        code[0x0459] == 0x34u8 && code[0x045a] == 0x31u8 && code[0x045b] == 0xc5u8 && code[0x045c] == 0xfeu8 && code[0x045d] == 0x7fu8 && code[0x045e] == 0x7cu8 && code[0x045f] == 0x31u8 && code[0x0460] == 0x20u8,
        code[0x0461] == 0x48u8 && code[0x0462] == 0x83u8 && code[0x0463] == 0xc7u8 && code[0x0464] == 0x20u8 && code[0x0465] == 0x48u8 && code[0x0466] == 0x83u8 && code[0x0467] == 0xc6u8 && code[0x0468] == 0x40u8,
        code[0x0469] == 0x48u8 && code[0x046a] == 0x81u8 && code[0x046b] == 0xfeu8 && code[0x046c] == 0x00u8 && code[0x046d] == 0x02u8 && code[0x046e] == 0x00u8 && code[0x046f] == 0x00u8 && code[0x0470] == 0x0fu8,
        code[0x0471] == 0x82u8 && code[0x0472] == 0x4bu8 && code[0x0473] == 0xffu8 && code[0x0474] == 0xffu8 && code[0x0475] == 0xffu8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x03c1, 0x0476) =~= seq![0xc5u8, 0xfeu8, 0x6fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x6fu8, 0x7cu8, 0x31u8, 0x20u8, 0xc5u8, 0xfdu8, 0x70u8, 0xf6u8, 0xd8u8, 0xc5u8, 0xfdu8, 0x70u8, 0xffu8, 0xd8u8, 0xc5u8, 0xcdu8, 0x6cu8, 0xc7u8, 0xc5u8, 0xcdu8, 0x6du8, 0xcfu8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x14u8, 0x3cu8, 0xc5u8, 0xf5u8, 0xd5u8, 0xdau8, 0xc5u8, 0xf5u8, 0xe5u8, 0xe2u8, 0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8, 0xc5u8, 0xddu8, 0xf9u8, 0xebu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xcdu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc5u8, 0xc5u8, 0x8du8, 0xe5u8, 0xd9u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xf5u8, 0xf9u8, 0xcbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe1u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0xf5u8, 0xfdu8, 0xcbu8, 0xc5u8, 0x8du8, 0xe5u8, 0xd8u8, 0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8, 0xc5u8, 0xfdu8, 0xf9u8, 0xc3u8, 0xc5u8, 0xe5u8, 0x71u8, 0xe0u8, 0x0fu8, 0xc5u8, 0x9du8, 0xdbu8, 0xdbu8, 0xc5u8, 0xfdu8, 0xfdu8, 0xc3u8, 0xc5u8, 0xf5u8, 0x6cu8, 0xf0u8, 0xc5u8, 0xf5u8, 0x6du8, 0xf8u8, 0xc5u8, 0xfdu8, 0x70u8, 0xf6u8, 0xd8u8, 0xc5u8, 0xfdu8, 0x70u8, 0xffu8, 0xd8u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x34u8, 0x31u8, 0xc5u8, 0xfeu8, 0x7fu8, 0x7cu8, 0x31u8, 0x20u8, 0x48u8, 0x83u8, 0xc7u8, 0x20u8, 0x48u8, 0x83u8, 0xc6u8, 0x40u8, 0x48u8, 0x81u8, 0xfeu8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x0fu8, 0x82u8, 0x4bu8, 0xffu8, 0xffu8, 0xffu8]) by { reveal(spec_ntt_code); };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_thm_code(code: Seq<u8>)
    requires code == spec_ntt_code(),
    ensures
        code.len() == 1249,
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
        code[0x0088] == 0x6eu8 && code[0x0089] == 0xf8u8 && code[0x008a] == 0xc4u8 && code[0x008b] == 0x42u8 && code[0x008c] == 0x7du8 && code[0x008d] == 0x79u8 && code[0x008e] == 0xffu8 && code[0x008f] == 0xc4u8,
        code[0x0090] == 0xe2u8 && code[0x0091] == 0x7du8 && code[0x0092] == 0x79u8 && code[0x0093] == 0x52u8 && code[0x0094] == 0x02u8 && code[0x0095] == 0x48u8 && code[0x0096] == 0x31u8 && code[0x0097] == 0xf6u8,
        code[0x0107] == 0x48u8 && code[0x0108] == 0x31u8 && code[0x0109] == 0xffu8,
        code[0x019a] == 0x48u8 && code[0x019b] == 0x31u8 && code[0x019c] == 0xffu8,
        code[0x0224] == 0x48u8 && code[0x0225] == 0x31u8 && code[0x0226] == 0xffu8,
        code[0x0299] == 0x48u8 && code[0x029a] == 0x31u8 && code[0x029b] == 0xf6u8 && code[0x029c] == 0x48u8 && code[0x029d] == 0x31u8 && code[0x029e] == 0xffu8,
        code[0x032e] == 0x48u8 && code[0x032f] == 0x31u8 && code[0x0330] == 0xf6u8 && code[0x0331] == 0x48u8 && code[0x0332] == 0x31u8 && code[0x0333] == 0xffu8,
        code[0x03bb] == 0x48u8 && code[0x03bc] == 0x31u8 && code[0x03bd] == 0xf6u8 && code[0x03be] == 0x48u8 && code[0x03bf] == 0x31u8 && code[0x03c0] == 0xffu8,
        code[0x0476] == 0xc5u8 && code[0x0477] == 0xfau8 && code[0x0478] == 0x6fu8 && code[0x0479] == 0x34u8 && code[0x047a] == 0x24u8 && code[0x047b] == 0xc5u8 && code[0x047c] == 0xfau8 && code[0x047d] == 0x6fu8,
        code[0x047e] == 0x7cu8 && code[0x047f] == 0x24u8 && code[0x0480] == 0x10u8 && code[0x0481] == 0xc5u8 && code[0x0482] == 0x7au8 && code[0x0483] == 0x6fu8 && code[0x0484] == 0x44u8 && code[0x0485] == 0x24u8,
        code[0x0486] == 0x20u8 && code[0x0487] == 0xc5u8 && code[0x0488] == 0x7au8 && code[0x0489] == 0x6fu8 && code[0x048a] == 0x4cu8 && code[0x048b] == 0x24u8 && code[0x048c] == 0x30u8 && code[0x048d] == 0xc5u8,
        code[0x048e] == 0x7au8 && code[0x048f] == 0x6fu8 && code[0x0490] == 0x54u8 && code[0x0491] == 0x24u8 && code[0x0492] == 0x40u8 && code[0x0493] == 0xc5u8 && code[0x0494] == 0x7au8 && code[0x0495] == 0x6fu8,
        code[0x0496] == 0x5cu8 && code[0x0497] == 0x24u8 && code[0x0498] == 0x50u8 && code[0x0499] == 0xc5u8 && code[0x049a] == 0x7au8 && code[0x049b] == 0x6fu8 && code[0x049c] == 0x64u8 && code[0x049d] == 0x24u8,
        code[0x049e] == 0x60u8 && code[0x049f] == 0xc5u8 && code[0x04a0] == 0x7au8 && code[0x04a1] == 0x6fu8 && code[0x04a2] == 0x6cu8 && code[0x04a3] == 0x24u8 && code[0x04a4] == 0x70u8 && code[0x04a5] == 0xc5u8,
        code[0x04a6] == 0x7au8 && code[0x04a7] == 0x6fu8 && code[0x04a8] == 0xb4u8 && code[0x04a9] == 0x24u8 && code[0x04aa] == 0x80u8 && code[0x04ab] == 0x00u8 && code[0x04ac] == 0x00u8 && code[0x04ad] == 0x00u8,
        code[0x04ae] == 0xc5u8 && code[0x04af] == 0x7au8 && code[0x04b0] == 0x6fu8 && code[0x04b1] == 0xbcu8 && code[0x04b2] == 0x24u8 && code[0x04b3] == 0x90u8 && code[0x04b4] == 0x00u8 && code[0x04b5] == 0x00u8,
        code[0x04b6] == 0x00u8 && code[0x04b7] == 0xc5u8 && code[0x04b8] == 0xf9u8 && code[0x04b9] == 0xefu8 && code[0x04ba] == 0xc0u8 && code[0x04bb] == 0xc5u8 && code[0x04bc] == 0xf1u8 && code[0x04bd] == 0xefu8,
        code[0x04be] == 0xc9u8 && code[0x04bf] == 0xc5u8 && code[0x04c0] == 0xe9u8 && code[0x04c1] == 0xefu8 && code[0x04c2] == 0xd2u8 && code[0x04c3] == 0xc5u8 && code[0x04c4] == 0xe1u8 && code[0x04c5] == 0xefu8,
        code[0x04c6] == 0xdbu8 && code[0x04c7] == 0xc5u8 && code[0x04c8] == 0xd9u8 && code[0x04c9] == 0xefu8 && code[0x04ca] == 0xe4u8 && code[0x04cb] == 0xc5u8 && code[0x04cc] == 0xd1u8 && code[0x04cd] == 0xefu8,
        code[0x04ce] == 0xedu8 && code[0x04cf] == 0xc5u8 && code[0x04d0] == 0xf8u8 && code[0x04d1] == 0x77u8 && code[0x04d2] == 0x48u8 && code[0x04d3] == 0x81u8 && code[0x04d4] == 0xc4u8 && code[0x04d5] == 0xa0u8,
        code[0x04d6] == 0x00u8 && code[0x04d7] == 0x00u8 && code[0x04d8] == 0x00u8 && code[0x04d9] == 0x41u8 && code[0x04da] == 0x5du8 && code[0x04db] == 0x41u8 && code[0x04dc] == 0x5cu8 && code[0x04dd] == 0x5eu8,
        code[0x04de] == 0x5fu8 && code[0x04df] == 0x5bu8 && code[0x04e0] == 0xc3u8,
{
    assert(code.len() == 1249) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0000, 0x0098) =~= seq![0x53u8, 0x57u8, 0x56u8, 0x41u8, 0x54u8, 0x41u8, 0x55u8, 0x48u8, 0x81u8, 0xecu8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0x4cu8, 0x8bu8, 0xa4u8, 0x24u8, 0xf0u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8, 0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8, 0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8, 0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8, 0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8, 0xb8u8, 0x01u8, 0x0du8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xe4u8, 0xb8u8, 0x01u8, 0xf3u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xe8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xedu8, 0xb8u8, 0xbfu8, 0x4eu8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf0u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xf6u8, 0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0xc5u8, 0x79u8, 0x6eu8, 0xf8u8, 0xc4u8, 0x42u8, 0x7du8, 0x79u8, 0xffu8, 0xc4u8, 0xe2u8, 0x7du8, 0x79u8, 0x52u8, 0x02u8, 0x48u8, 0x31u8, 0xf6u8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0107, 0x010a) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x019a, 0x019d) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0224, 0x0227) =~= seq![0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0299, 0x029f) =~= seq![0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x032e, 0x0334) =~= seq![0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x03bb, 0x03c1) =~= seq![0x48u8, 0x31u8, 0xf6u8, 0x48u8, 0x31u8, 0xffu8]) by { reveal(spec_ntt_code); };
    assert(code.subrange(0x0476, 0x04e1) =~= seq![0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8, 0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8, 0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8, 0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8, 0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8, 0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8, 0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8, 0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8, 0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0xf9u8, 0xefu8, 0xc0u8, 0xc5u8, 0xf1u8, 0xefu8, 0xc9u8, 0xc5u8, 0xe9u8, 0xefu8, 0xd2u8, 0xc5u8, 0xe1u8, 0xefu8, 0xdbu8, 0xc5u8, 0xd9u8, 0xefu8, 0xe4u8, 0xc5u8, 0xd1u8, 0xefu8, 0xedu8, 0xc5u8, 0xf8u8, 0x77u8, 0x48u8, 0x81u8, 0xc4u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0x41u8, 0x5du8, 0x41u8, 0x5cu8, 0x5eu8, 0x5fu8, 0x5bu8, 0xc3u8]) by { reveal(spec_ntt_code); };
}


/// Executes the shared 17-instruction NTT butterfly core (`70` bytes):
/// `mont(ymm1, ymm2) -> ymm5; vpaddw ymm1, ymm0, ymm5; vpsubw ymm0, ymm0, ymm5; barrett(ymm1); barrett(ymm0)`.
#[verifier::spinoff_prover]
proof fn lemma_step_ntt_bfly_p1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s7: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        off + 70 <= 1249,
        idx + 7 <= exts.len(),
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        off == 0x00a6 || off == 0x012c || off == 0x01bc || off == 0x0241 || off == 0x02bc || off == 0x034d,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s7),
        s7.regs == s0.regs,
        s7.mem == s0.mem,
        s7.flags == s0.flags,
        spec_perms_eq(s0, s7),
        s7.ymm.len() == 512,
        s7.rip == code_base.wrapping_add((off + 28) as u64),
        spec_mlkem_const_ymms(s7),
        forall|r: u8| r < 16u8 && r != 0u8 && r != 1u8 && r != 3u8 && r != 4u8 && r != 5u8
            ==> #[trigger] spec_read_ymm_concrete(s7.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
            == spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k)
                .wrapping_add(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k))),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
            == spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k)
                .wrapping_sub(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k))),
{
    lemma_ntt_bfly_code(code);
    let y0 = spec_read_ymm_concrete(s0.ymm, 0u8);
    let y1 = spec_read_ymm_concrete(s0.ymm, 1u8);
    let y2 = spec_read_ymm_concrete(s0.ymm, 2u8);

    assert(code.subrange((off + 8) as int, (off + 16) as int) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s5 = lemma_step_mont_mul_ymm(code, code_base, exts, idx, s0, off, 5u8, 1u8, 2u8);
    lemma_decode_vex2_bin_rr(code, (off + 20) as int, s5.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 1u8, 0u8, 5u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpaddw, true, 1u8, 0u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_decode_vex2_bin_rr(code, (off + 24) as int, s6.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 0u8, 0u8, 5u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 4usize, SimdAluOp::Vpsubw, true, 0u8, 0u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    assert(spec_read_ymm_concrete(s5.ymm, 0u8) == y0);
    assert(spec_read_ymm_concrete(s6.ymm, 0u8) == y0);
    assert(spec_read_ymm_concrete(s6.ymm, 5u8) == spec_read_ymm_concrete(s5.ymm, 5u8));
    assert(spec_read_ymm_concrete(s7.ymm, 1u8) == spec_read_ymm_concrete(s6.ymm, 1u8));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
            == spec_ymm_i16(y0, k).wrapping_add(spec_mont_i16(spec_ymm_i16(y1, k), spec_ymm_i16(y2, k)))
    ) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, y0, spec_read_ymm_concrete(s5.ymm, 5u8), k);
    };
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
            == spec_ymm_i16(y0, k).wrapping_sub(spec_mont_i16(spec_ymm_i16(y1, k), spec_ymm_i16(y2, k)))
    ) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, y0, spec_read_ymm_concrete(s5.ymm, 5u8), k);
    };
    s7
}

#[verifier::spinoff_prover]
proof fn lemma_step_ntt_bfly_ymm(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s0: SpecConcreteState,
    off: nat,
) -> (s_end: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        off + 70 <= 1249,
        idx + 17 <= exts.len(),
        s0.regs.len() == 128,
        spec_mlkem_const_ymms(s0),
        s0.rip == code_base.wrapping_add(off as u64),
        off == 0x00a6 || off == 0x012c || off == 0x01bc || off == 0x0241 || off == 0x02bc || off == 0x034d,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 17) == Some(s_end),
        s_end.regs == s0.regs,
        s_end.mem == s0.mem,
        s_end.flags == s0.flags,
        spec_perms_eq(s0, s_end),
        s_end.ymm.len() == 512,
        s_end.rip == code_base.wrapping_add((off + 70) as u64),
        spec_mlkem_const_ymms(s_end),
        forall|r: u8| r < 16u8 && r != 0u8 && r != 1u8 && r != 3u8 && r != 4u8 && r != 5u8
            ==> #[trigger] spec_read_ymm_concrete(s_end.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 1u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k)
                .wrapping_add(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k)))),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s_end.ymm, 0u8), k)
            == spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 0u8), k)
                .wrapping_sub(spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k)))),
{
    lemma_ntt_bfly_code(code);
    assert(code.subrange((off + 32) as int, (off + 45) as int) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(code.subrange((off + 53) as int, (off + 66) as int) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    let s7 = lemma_step_ntt_bfly_p1(code, code_base, exts, idx, s0, off);
    let s12 = lemma_step_barrett_ymm(code, code_base, exts, idx + 7, s7, off + 28, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s12, 7, 5);
    let s17 = lemma_step_barrett_ymm(code, code_base, exts, idx + 12, s12, off + 49, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s17, 12, 5);
    assert(spec_read_ymm_concrete(s17.ymm, 1u8) == spec_read_ymm_concrete(s12.ymm, 1u8));
    assert(spec_read_ymm_concrete(s12.ymm, 0u8) == spec_read_ymm_concrete(s7.ymm, 0u8));
    s17
}

// ============================================================================
// Layer 0 (`len=128`, `i=1`, `194` steps, `0x008f..0x0107`)
// ============================================================================

spec fn spec_ntt_l0_inv(
    code_base: u64,
    s_entry: SpecConcreteState,
    s: SpecConcreteState,
    f_ptr: u64,
    z_ptr: u64,
    f0: Seq<u16>,
    iter: nat,
) -> bool {
    let target = spec_ntt_layer_fn(f0, 128, 1, 0);
    iter <= 8
        && s.regs.len() == 128 && s.ymm.len() == 512
        && s.rip == code_base.wrapping_add(0x0098u64)
        && spec_perms_eq(s_entry, s)
        && spec_reg64(s, REG_RCX) == f_ptr
        && spec_reg64(s, REG_RDX) == z_ptr
        && spec_reg64(s, REG_RSI) == (iter * 32) as u64
        && spec_reg64(s, REG_RSP) == spec_reg64(s_entry, REG_RSP)
        && spec_mlkem_const_ymms(s)
        && (forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s.ymm, 2u8), k) == ZETAS_MONT_HS@[1])
        && spec_mem_eq_outside(s_entry.mem, s.mem, f_ptr, 512)
        && (forall|m: int| (0 <= m < (iter * 16) as int || 128 <= m < 128 + (iter * 16) as int) ==> (
            -1664 <= #[trigger] spec_mem_i16(s.mem, f_ptr, m) as int
            && spec_mem_i16(s.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, m) as int
        ))
        && (forall|m: int| ((iter * 16) as int <= m < 128 || 128 + (iter * 16) as int <= m < 256) ==> (
            #[trigger] spec_mem_i16(s.mem, f_ptr, m) == f0[m] as i16
        ))
        && target == target
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l0_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f0: Seq<u16>, iter: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 2 <= exts.len(),
        spec_ntt_l0_inv(code_base, s_entry, s0, f_ptr, z_ptr, f0, iter),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.mem == s0.mem, s2.flags == s0.flags,
        s2.ymm.len() == 512, s2.rip == code_base.wrapping_add(0x00a6u64),
        spec_perms_eq(s_entry, s2),
        spec_mlkem_const_ymms(s2),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[1]
        ),
{
    let rsi = (iter * 32) as u64;
    let ea0 = (f_ptr + rsi) as u64;
    let ea1 = (f_ptr + rsi + 256) as u64;
    lemma_ntt_l0_code(code);
    assert(code[0x0098] == 0xc5u8 && code[0x0099] == 0xfeu8 && code[0x009a] == 0x6fu8 && code[0x009b] == 0x04u8 && code[0x009c] == 0x31u8);
    assert(code[0x009d] == 0xc5u8 && code[0x009e] == 0xfeu8 && code[0x009f] == 0x6fu8 && code[0x00a0] == 0x8cu8 && code[0x00a1] == 0x31u8
        && code[0x00a2] == 0x00u8 && code[0x00a3] == 0x01u8 && code[0x00a4] == 0x00u8 && code[0x00a5] == 0x00u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x00u8 == (0x0100u32 & 0xffu32) as u8 && 0x01u8 == ((0x0100u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0100u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0100u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0100u32) == 0x0100u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0098, s0.rip, false, 0u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib_disp32_ntt(code, 0x009d, s1.rip, false, 1u8, REG_RCX, REG_RSI, 256u32);
    lemma_eval_addr_sib1_disp(s1, REG_RCX, REG_RSI, 256i64, s1.rip.wrapping_add(9u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 9usize, true, 1u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 256i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + 128 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[1]
    ) by {
        lemma_ymm_mem_load_i16(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16(s0.mem, ea1, k);
        assert(spec_read_ymm_concrete(s2.ymm, 0u8) == spec_read_ymm_concrete(s1.ymm, 0u8));
        assert(spec_read_ymm_concrete(s2.ymm, 2u8) == spec_read_ymm_concrete(s0.ymm, 2u8));
    };
    s2
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l0_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s19: SpecConcreteState, f_ptr: u64, z_ptr: u64, iter: nat,
) -> (s24: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s19.regs.len() == 128 && s19.ymm.len() == 512, s19.rip == code_base.wrapping_add(0x00ecu64),
        spec_perms_eq(s_entry, s19),
        spec_reg64(s19, REG_RCX) == f_ptr, spec_reg64(s19, REG_RDX) == z_ptr,
        spec_reg64(s19, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s19, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s19),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s19, 5) == Some(s24),
        s24.regs.len() == 128 && s24.ymm.len() == 512,
        s24.rip == if iter < 7 { code_base.wrapping_add(0x0098u64) } else { code_base.wrapping_add(0x0107u64) },
        spec_perms_eq(s_entry, s24),
        spec_reg64(s24, REG_RCX) == f_ptr, spec_reg64(s24, REG_RDX) == z_ptr,
        spec_reg64(s24, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s24, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s19, s24),
        spec_mlkem_const_ymms(s24),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s24.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        forall|a: u64|
            !(((f_ptr + (iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (iter * 32 + 256) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32 + 256) as u64) as nat) + 32)
                ==> #[trigger] s24.mem[a] == s19.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
            && spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + 128 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
        ),
{
    let rsi = (iter * 32) as u64;
    let ea0 = (f_ptr + rsi) as u64;
    let ea1 = (f_ptr + rsi + 256) as u64;
    lemma_ntt_l0_code(code);
    assert(code[0x00ec] == 0xc5u8 && code[0x00ed] == 0xfeu8 && code[0x00ee] == 0x7fu8 && code[0x00ef] == 0x0cu8 && code[0x00f0] == 0x31u8);
    assert(code[0x00f1] == 0xc5u8 && code[0x00f2] == 0xfeu8 && code[0x00f3] == 0x7fu8 && code[0x00f4] == 0x84u8 && code[0x00f5] == 0x31u8
        && code[0x00f6] == 0x00u8 && code[0x00f7] == 0x01u8 && code[0x00f8] == 0x00u8 && code[0x00f9] == 0x00u8);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x00u8 == (0x0100u32 & 0xffu32) as u8 && 0x01u8 == ((0x0100u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0100u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0100u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0100u32) == 0x0100u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x00ec, s19.rip, true, 1u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s19, REG_RCX, REG_RSI, 0i64, s19.rip.wrapping_add(5u64));
    let s20 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s19, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 1u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s19, s20);
    lemma_decode_vex2_vmovdqu_sib_disp32_ntt(code, 0x00f1, s20.rip, true, 0u8, REG_RCX, REG_RSI, 256u32);
    lemma_eval_addr_sib1_disp(s20, REG_RCX, REG_RSI, 256i64, s20.rip.wrapping_add(9u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s20, 9usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 256i64, rip_rel: false }, 0u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s20, s21, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x00fa, s21.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s22 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s21, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s22, REG_RCX) == f_ptr && spec_reg64(s22, REG_RDX) == z_ptr && spec_reg64(s22, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s19, s22)) by { assert(spec_ntt_gprs_eq(s19, s21) && spec_ntt_gprs_eq(s21, s22)); };
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s22, REG_RSI) == ((iter + 1) * 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s21, s22, 2);
    assert((0x0100u64 & 0xffff_ffff_ffff_ffffu64) == 0x0100u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x00fe, s22.rip, REG_RSI, 7u8, 0x0100u32);
    let s23 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s22, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0100u64), 0x0100u64);
    assert(s23.flags.cf == (spec_reg64(s22, REG_RSI) < 0x0100u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s22, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0100u64 & 0xffff_ffff_ffff_ffffu64) == 0x0100u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s19, s22, s23, 3);
    lemma_decode_jb_rel8(code, 0x0105, s23.rip, 0x91u8);
    assert(spec_sext_u8_to_u64(0x91u8) == 0xffff_ffff_ffff_ff91u64) by (bit_vector);
    assert(s23.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff91u64) == code_base.wrapping_add(0x0098u64));
    let s24 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s23, 2usize, code_base.wrapping_add(0x0098u64));
    lemma_exec_snoc(code, code_base, exts, idx, s19, s23, s24, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
    by {
        lemma_ymm_mem_store_i16(s20.mem, ea0, spec_read_ymm_concrete(s19.ymm, 1u8), k);
        lemma_mem_i16_eq_outside_ntt(s20.mem, s21.mem, ea1, 32, f_ptr, (iter * 16) as int + k);
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s20.mem, ea0, k) == spec_mem_i16(s20.mem, f_ptr, (iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + 128 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
    by {
        lemma_ymm_mem_store_i16(s21.mem, ea1, spec_read_ymm_concrete(s20.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s20.ymm, 0u8) == spec_read_ymm_concrete(s19.ymm, 0u8));
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s21.mem, ea1, k) == spec_mem_i16(s21.mem, f_ptr, (iter * 16) as int + 128 + k));
    };
    s24
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l0_math(mem0: Map<u64, u8>, mem24: Map<u64, u8>, f_ptr: u64, f0: Seq<u16>, iter: nat)
    requires
        iter < 8, spec_poly_canon(f0), f0.len() == 256,
        forall|m: int| ((iter * 16) as int <= m < ((iter + 1) * 16) as int || 128 + (iter * 16) as int <= m < 128 + ((iter + 1) * 16) as int)
            ==> #[trigger] spec_mem_i16(mem0, f_ptr, m) == f0[m] as i16,
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k + 128), ZETAS_MONT_HS@[1])))
            && spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k + 128)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 16) as int + k + 128), ZETAS_MONT_HS@[1])))
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int
            && spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, (iter * 16) as int + k) as int
            && -1664 <= spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int
            && spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, 128 + (iter * 16) as int + k) as int
        ),
{
    lemma_zetas_mont_prop(1);
    assert forall|k: int| 0 <= k < 16 implies (
        -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int
        && spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, (iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, (iter * 16) as int + k) as int
        && -1664 <= spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int
        && spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, 128 + (iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, 128 + (iter * 16) as int + k) as int
    ) by {
        let m = (iter * 16) as int + k;
        vstd::arithmetic::div_mod::lemma_small_mod(f0[m] as nat, 3329);
        vstd::arithmetic::div_mod::lemma_small_mod(f0[m + 128] as nat, 3329);
        lemma_ntt_bfly_lane_math(f0[m] as i16, f0[m + 128] as i16, ZETAS_MONT_HS@[1], f0[m], f0[m + 128], spec_zeta(1));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l0_step(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    f_ptr: u64,
    z_ptr: u64,
    f0: Seq<u16>,
    iter: nat,
) -> (s24: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 24 <= exts.len(),
        spec_ntt_l0_inv(code_base, s_entry, s0, f_ptr, z_ptr, f0, iter),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_poly_canon(f0),
        f0.len() == 256,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 24) == Some(s24),
        s24.regs.len() == 128 && s24.ymm.len() == 512,
        s24.rip == if iter < 7 { code_base.wrapping_add(0x0098u64) } else { code_base.wrapping_add(0x0107u64) },
        spec_perms_eq(s_entry, s24),
        spec_reg64(s24, REG_RCX) == f_ptr,
        spec_reg64(s24, REG_RDX) == z_ptr,
        spec_reg64(s24, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s24, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s24),
        spec_mlkem_const_ymms(s24),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s24.ymm, 2u8), k) == ZETAS_MONT_HS@[1],
        spec_mem_eq_outside(s_entry.mem, s24.mem, f_ptr, 512),
        forall|a: u64|
            !(((f_ptr + (iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (iter * 32 + 256) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 32 + 256) as u64) as nat) + 32)
                ==> #[trigger] s24.mem[a] == s0.mem[a],
        forall|m: int|
            ((iter * 16) as int <= m < ((iter + 1) * 16) as int || 128 + (iter * 16) as int <= m < 128 + ((iter + 1) * 16) as int) ==> (
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, m) as int
            ),
{
    let s2 = lemma_ntt_l0_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, f0, iter);
    let s19 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 2, s2, 0x00a6);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s19, 2, 17);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[1] by {
        assert(spec_read_ymm_concrete(s19.ymm, 2u8) == spec_read_ymm_concrete(s2.ymm, 2u8));
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
    };
    let s24 = lemma_ntt_l0_p2(code, code_base, exts, idx + 19, s_entry, s19, f_ptr, z_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s19, s24, 19, 5);
    assert(s2.mem == s0.mem && s19.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + k)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k + 128), ZETAS_MONT_HS@[1])))
        && spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + k + 128)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 16) as int + k + 128), ZETAS_MONT_HS@[1])))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k);
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k);
    };
    lemma_ntt_l0_math(s0.mem, s24.mem, f_ptr, f0, iter);
    assert forall|m: int|
        ((iter * 16) as int <= m < ((iter + 1) * 16) as int || 128 + (iter * 16) as int <= m < 128 + ((iter + 1) * 16) as int)
    implies (
        -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
        && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
        && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, m) as int
    ) by {
        let k = if m < 128 { m - (iter * 16) as int } else { m - (128 + (iter * 16) as int) };
        let _ = spec_mem_i16(s24.mem, f_ptr, (iter * 16) as int + k);
    };
    s24
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l0_loop(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    idx: nat,
    s_entry: SpecConcreteState,
    s0: SpecConcreteState,
    f_ptr: u64,
    z_ptr: u64,
    f0: Seq<u16>,
    iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + (8 - iter) * 24 <= exts.len(),
        spec_ntt_l0_inv(code_base, s_entry, s0, f_ptr, z_ptr, f0, iter),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_poly_canon(f0),
        f0.len() == 256,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 24) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0107u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f0, 128, 1, 0).0, -1664, 1664),
    decreases 8 - iter,
{
    let s24 = lemma_ntt_l0_step(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, f0, iter);
    if iter == 7 {
        lemma_ntt_blocks_pointwise(f0, f0, 128, 1, 1, 0);
        lemma_ntt_layer_spec_canon(f0, 128, 1);
        let f_res = spec_ntt_blocks(f0, 128, 1, 0).0;
        assert(spec_ntt_repr(s24.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f0, 128, 1, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == f_res[m] as int
            ) by {
                assert(f_res[m] == spec_ntt_layer_fn(f0, 128, 1, m));
                if m < 112 || (128 <= m && m < 240) {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
        };
        s24
    } else {
        assert(spec_ntt_l0_inv(code_base, s_entry, s24, f_ptr, z_ptr, f0, iter + 1)) by {
            assert forall|m: int| (0 <= m < ((iter + 1) * 16) as int || 128 <= m < 128 + ((iter + 1) * 16) as int) implies (
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f0, 128, 1, m) as int
            ) by {
                if m < (iter * 16) as int || (128 <= m && m < 128 + (iter * 16) as int) {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
            assert forall|m: int| (((iter + 1) * 16) as int <= m < 128 || 128 + ((iter + 1) * 16) as int <= m < 256) implies (
                #[trigger] spec_mem_i16(s24.mem, f_ptr, m) == f0[m] as i16
            ) by {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            };
        };
        let s_end = lemma_ntt_l0_loop(code, code_base, exts, idx + 24, s_entry, s24, f_ptr, z_ptr, f0, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s24, s_end, 24, ((7 - iter) * 24) as nat);
        s_end
    }
}

/// Helper: decode 2-byte VEX `vmovdqu ymm, [base + index*1 + disp32]` or store (`base < 8, index < 8`).
#[verifier::spinoff_prover]
proof fn lemma_decode_vex2_vmovdqu_sib_disp32_ntt(
    code: Seq<u8>,
    off: int,
    rip: u64,
    is_store: bool,
    reg: u8,
    base: u8,
    index: u8,
    disp32: u32,
)
    requires
        0 <= off && off + 9 <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 8u8, base < 8u8, index < 8u8, index != 4u8,
        code[off] == 0xc5u8,
        code[off + 1] == 0xfeu8,
        code[off + 2] == (if is_store { 0x7fu8 } else { 0x6fu8 }),
        code[off + 3] == spec_modrm_byte(2u8, reg, 4u8),
        code[off + 4] == spec_sib_byte(0u8, index, base),
        code[off + 5] == (disp32 & 0xffu32) as u8,
        code[off + 6] == ((disp32 >> 8u32) & 0xffu32) as u8,
        code[off + 7] == ((disp32 >> 16u32) & 0xffu32) as u8,
        code[off + 8] == ((disp32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((
            X86Inst::Simd(
                if is_store {
                    SimdInst::VmovdquStore { is_256: true, dst: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false }, src: reg }
                } else {
                    SimdInst::VmovdquLoad { is_256: true, dst: reg, src: MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false } }
                }
            ),
            9usize,
        )),
{
    let op_b = if is_store { 0x7fu8 } else { 0x6fu8 };
    assert(0xfeu8 == (((if false { 0u8 } else { 0x80u8 }) | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 2u8)) as u8) by (bit_vector);
    lemma_vex2_header(0xfeu8, false, 0u8, true, 2u8);
    assert((1u8 << 0u8) == 1u8) by (bit_vector);
    lemma_decode_modrm_sib_disp32(code, off + 3, false, false, false, reg, base, index, 0u8, disp32);
    assert(spec_read_u8(code, off + 2) == Some((op_b, (off + 3) as usize)));
    let mem = MemAddr { base: Some(base), index: Some((index, 1u8)), disp: spec_sext_u32_to_i64(disp32), rip_rel: false };
    let inst = X86Inst::Simd(if is_store {
        SimdInst::VmovdquStore { is_256: true, dst: mem, src: reg }
    } else {
        SimdInst::VmovdquLoad { is_256: true, dst: reg, src: mem }
    });
    assert(spec_finish_decode(inst, off, (off + 9) as usize, code.len() as int) == Some((inst, 9usize)));
    lemma_decode_vex2(code, off, rip, 0xfeu8, inst, 9usize);
}

// ============================================================================
// Layers 1..6 & Top-Level Theorem
// ============================================================================

/// Layer 1 (`len=64`, `i=2..4`, `2*(5 + 4*24) = 202` steps after `xor rdi, rdi`, `0x010a..0x019a`).
#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4, idx + 2 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x011eu64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.mem == s0.mem, s2.flags == s0.flags,
        s2.ymm.len() == 512, s2.rip == code_base.wrapping_add(0x012cu64),
        spec_perms_eq(s_blk, s2),
        spec_mlkem_const_ymms(s2),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int]
        ),
{
    let blk_base = (f_ptr + (rdi * 256) as u64) as u64;
    let rsi = (iter * 32) as u64;
    let ea0 = (blk_base + rsi) as u64;
    let ea1 = (blk_base + rsi + 128) as u64;
    lemma_ntt_l1_inner_code(code);
    assert(code[0x011e] == 0xc5u8 && code[0x011f] == 0xfeu8 && code[0x0120] == 0x6fu8 && code[0x0121] == 0x04u8 && code[0x0122] == 0x30u8);
    assert(code[0x0123] == 0xc5u8 && code[0x0124] == 0xfeu8 && code[0x0125] == 0x6fu8 && code[0x0126] == 0x8cu8 && code[0x0127] == 0x30u8
        && code[0x0128] == 0x80u8 && code[0x0129] == 0x00u8 && code[0x012a] == 0x00u8 && code[0x012b] == 0x00u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x80u8 == (0x0080u32 & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0080u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0080u32) == 0x0080u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x011e, s0.rip, false, 0u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RAX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib_disp32_ntt(code, 0x0123, s1.rip, false, 1u8, REG_RAX, REG_RSI, 128u32);
    lemma_eval_addr_sib1_disp(s1, REG_RAX, REG_RSI, 128i64, s1.rip.wrapping_add(9u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 9usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 128i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int]
    ) by {
        lemma_ymm_mem_load_i16(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16(s0.mem, ea1, k);
        assert(spec_read_ymm_concrete(s2.ymm, 0u8) == spec_read_ymm_concrete(s1.ymm, 0u8));
        assert(spec_read_ymm_concrete(s2.ymm, 2u8) == spec_read_ymm_concrete(s0.ymm, 2u8));
    };
    s2
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s19: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s24: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4, idx + 5 <= exts.len(),
        s19.regs.len() == 128 && s19.ymm.len() == 512, s19.rip == code_base.wrapping_add(0x0172u64),
        spec_perms_eq(s_blk, s19),
        spec_reg64(s19, REG_RCX) == f_ptr,
        spec_reg64(s19, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s19, REG_RDI) == rdi as u64,
        spec_reg64(s19, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s19, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s19, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s19),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s19, 5) == Some(s24),
        s24.regs.len() == 128 && s24.ymm.len() == 512,
        s24.rip == if iter < 3 { code_base.wrapping_add(0x011eu64) } else { code_base.wrapping_add(0x018du64) },
        spec_perms_eq(s_blk, s24),
        spec_reg64(s24, REG_RCX) == f_ptr,
        spec_reg64(s24, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s24, REG_RDI) == rdi as u64,
        spec_reg64(s24, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s24, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s24, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_ntt_gprs_eq(s19, s24),
        spec_mlkem_const_ymms(s24),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s24.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        forall|a: u64|
            !(((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) + 32)
                ==> #[trigger] s24.mem[a] == s19.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
            && spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
        ),
{
    let blk_base = (f_ptr + (rdi * 256) as u64) as u64;
    let rsi = (iter * 32) as u64;
    let ea0 = (blk_base + rsi) as u64;
    let ea1 = (blk_base + rsi + 128) as u64;
    lemma_ntt_l1_inner_code(code);
    assert(code[0x0172] == 0xc5u8 && code[0x0173] == 0xfeu8 && code[0x0174] == 0x7fu8 && code[0x0175] == 0x0cu8 && code[0x0176] == 0x30u8);
    assert(code[0x0177] == 0xc5u8 && code[0x0178] == 0xfeu8 && code[0x0179] == 0x7fu8 && code[0x017a] == 0x84u8 && code[0x017b] == 0x30u8
        && code[0x017c] == 0x80u8 && code[0x017d] == 0x00u8 && code[0x017e] == 0x00u8 && code[0x017f] == 0x00u8);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x80u8 == (0x0080u32 & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0080u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0080u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0080u32) == 0x0080u64) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0172, s19.rip, true, 1u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s19, REG_RAX, REG_RSI, 0i64, s19.rip.wrapping_add(5u64));
    let s20 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s19, 5usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 1u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s19, s20);
    lemma_decode_vex2_vmovdqu_sib_disp32_ntt(code, 0x0177, s20.rip, true, 0u8, REG_RAX, REG_RSI, 128u32);
    lemma_eval_addr_sib1_disp(s20, REG_RAX, REG_RSI, 128i64, s20.rip.wrapping_add(9u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s20, 9usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 128i64, rip_rel: false }, 0u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s20, s21, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0180, s21.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s22 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s21, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s22, REG_RCX) == f_ptr && spec_reg64(s22, REG_RDX) == spec_reg64(s_blk, REG_RDX)
        && spec_reg64(s22, REG_RDI) == rdi as u64 && spec_reg64(s22, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64
        && spec_reg64(s22, REG_RSP) == spec_reg64(s_blk, REG_RSP));
    assert(spec_ntt_gprs_eq(s19, s22)) by { assert(spec_ntt_gprs_eq(s19, s21) && spec_ntt_gprs_eq(s21, s22)); };
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s22, REG_RSI) == ((iter + 1) * 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s21, s22, 2);
    assert((0x0080u64 & 0xffff_ffff_ffff_ffffu64) == 0x0080u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0184, s22.rip, REG_RSI, 7u8, 0x0080u32);
    let s23 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s22, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0080u64), 0x0080u64);
    assert(s23.flags.cf == (spec_reg64(s22, REG_RSI) < 0x0080u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s22, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0080u64 & 0xffff_ffff_ffff_ffffu64) == 0x0080u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s19, s22, s23, 3);
    lemma_decode_jb_rel8(code, 0x018b, s23.rip, 0x91u8);
    assert(spec_sext_u8_to_u64(0x91u8) == 0xffff_ffff_ffff_ff91u64) by (bit_vector);
    assert(s23.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff91u64) == code_base.wrapping_add(0x011eu64));
    let s24 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s23, 2usize, code_base.wrapping_add(0x011eu64));
    lemma_exec_snoc(code, code_base, exts, idx, s19, s23, s24, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
    by {
        lemma_ymm_mem_store_i16(s20.mem, ea0, spec_read_ymm_concrete(s19.ymm, 1u8), k);
        lemma_mem_i16_eq_outside_ntt(s20.mem, s21.mem, ea1, 32, f_ptr, (rdi * 128 + iter * 16) as int + k);
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s20.mem, ea0, k) == spec_mem_i16(s20.mem, f_ptr, (rdi * 128 + iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
    by {
        lemma_ymm_mem_store_i16(s21.mem, ea1, spec_read_ymm_concrete(s20.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s20.ymm, 0u8) == spec_read_ymm_concrete(s19.ymm, 0u8));
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s21.mem, ea1, k) == spec_mem_i16(s21.mem, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k));
    };
    s24
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_math(mem_blk: Map<u64, u8>, mem24: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat)
    requires
        rdi < 2 && iter < 4,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 128) as int <= m < ((rdi + 1) * 128) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem_blk, f_ptr, m) as int
            && spec_mem_i16(mem_blk, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem_blk, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k + 64), ZETAS_MONT_HS@[2 + rdi as int])))
            && spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k + 64)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 128 + iter * 16) as int + k + 64), ZETAS_MONT_HS@[2 + rdi as int])))
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int
            && spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + k) as int
            && -1664 <= spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int
            && spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + 64 + k) as int
        ),
{
    let zi = 2 + rdi as int;
    lemma_zetas_mont_prop(zi);
    assert forall|k: int| 0 <= k < 16 implies (
        -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int
        && spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + k) as int
        && -1664 <= spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int
        && spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, (rdi * 128 + iter * 16) as int + 64 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + 64 + k) as int
    ) by {
        let m = (rdi * 128 + iter * 16) as int + k;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 128, rdi as int, (iter * 16) as int + k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 64, 128, rdi as int, (iter * 16) as int + k + 64);
        lemma_ntt_bfly_lane_math(spec_mem_i16(mem_blk, f_ptr, m), spec_mem_i16(mem_blk, f_ptr, m + 64), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 64], spec_zeta(zi));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l1_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>,
    rdi: nat, iter: nat,
) -> (s24: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4,
        idx + 24 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x011eu64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s_blk, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 128) as int <= m < ((rdi + 1) * 128) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s_blk.mem, f_ptr, m) as int
            && spec_mem_i16(s_blk.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s_blk.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        spec_mem_eq_outside(s_blk.mem, s0.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|m: int| 0 <= m < 256 ==> (
            if ((0 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < ((iter * 16) as int)))
                || ((64 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < (64 + (iter * 16) as int))) {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 24) == Some(s24),
        s24.regs.len() == 128 && s24.ymm.len() == 512,
        s24.rip == if iter < 3 { code_base.wrapping_add(0x011eu64) } else { code_base.wrapping_add(0x018du64) },
        spec_perms_eq(s_blk, s24),
        spec_reg64(s24, REG_RCX) == f_ptr,
        spec_reg64(s24, REG_RDX) == z_ptr,
        spec_reg64(s24, REG_RDI) == rdi as u64,
        spec_reg64(s24, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s24, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s24, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_ntt_gprs_eq(s0, s24),
        spec_mlkem_const_ymms(s24),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s24.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        spec_mem_eq_outside(s_blk.mem, s24.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|a: u64|
            !(((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 256 + iter * 32 + 128) as u64) as nat) + 32)
                ==> #[trigger] s24.mem[a] == s0.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) as int
            && spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) as int <= 1664
            && (spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + k) as int
            && -1664 <= spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int
            && spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int <= 1664
            && (spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, (rdi * 128 + iter * 16) as int + k + 64) as int
        ),
{
    let s2 = lemma_ntt_l1_p1(code, code_base, exts, idx, s_blk, s0, f_ptr, rdi, iter);
    let s19 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 2, s2, 0x012c);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s19, 2, 17);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int] by {
        assert(spec_read_ymm_concrete(s19.ymm, 2u8) == spec_read_ymm_concrete(s2.ymm, 2u8));
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
    };
    let s24 = lemma_ntt_l1_p2(code, code_base, exts, idx + 19, s_blk, s19, f_ptr, rdi, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s19, s24, 19, 5);
    assert(s2.mem == s0.mem && s19.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k)
            == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64), ZETAS_MONT_HS@[2 + rdi as int])))
        && spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64)
            == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 128 + iter * 16) as int + k + 64), ZETAS_MONT_HS@[2 + rdi as int])))
    ) by {
        let m = (rdi * 128 + iter * 16) as int + k;
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
        assert(spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m));
        assert(spec_mem_i16(s0.mem, f_ptr, m + 64) == spec_mem_i16(s_blk.mem, f_ptr, m + 64));
    };
    lemma_ntt_l1_math(s_blk.mem, s24.mem, f_ptr, f_in, rdi, iter);
    s24
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l1_inner(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>,
    rdi: nat, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 2 && iter < 4,
        idx + (4 - iter) * 24 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x011eu64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s_blk, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 256) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 128) as int <= m < ((rdi + 1) * 128) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s_blk.mem, f_ptr, m) as int
            && spec_mem_i16(s_blk.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s_blk.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        spec_mem_eq_outside(s_blk.mem, s0.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|m: int| 0 <= m < 256 ==> (
            if ((0 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < ((iter * 16) as int)))
                || ((64 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < (64 + (iter * 16) as int))) {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((4 - iter) * 24) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x018du64),
        spec_perms_eq(s_blk, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RDI) == rdi as u64,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_blk.mem, s_out.mem, (f_ptr + (rdi * 256) as u64) as u64, 256),
        forall|m: int| 0 <= m < 256 ==> (
            if (rdi * 128) as int <= m < ((rdi + 1) * 128) as int {
                -1664 <= #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) as int
                && spec_mem_i16(s_out.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s_out.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ),
    decreases 4 - iter,
{
    let s24 = lemma_ntt_l1_step(code, code_base, exts, idx, s_blk, s0, f_ptr, z_ptr, f_in, rdi, iter);
    if iter == 3 {
        assert forall|m: int| 0 <= m < 256 implies (
            if (rdi * 128) as int <= m < ((rdi + 1) * 128) as int {
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                #[trigger] spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ) by {
            let b = (rdi * 128) as int;
            if b <= m && m < b + 128 {
                if m < b + 48 || (b + 64 <= m && m < b + 112) {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                } else {
                    let k = if m < b + 64 { m - (b + 48) } else { m - (b + 112) };
                    assert(0 <= k < 16);
                    let _ = spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + 3 * 16) as int + k);
                }
            } else {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        s24
    } else {
        assert forall|m: int| 0 <= m < 256 implies (
            if ((0 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < (((iter + 1) * 16) as int)))
                || ((64 <= (m - (rdi * 128) as int)) && ((m - (rdi * 128) as int) < (64 + ((iter + 1) * 16) as int))) {
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                #[trigger] spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ) by {
            let off = m - (rdi * 128) as int;
            let it = (iter * 16) as int;
            if (it <= off && off < it + 16) || (64 + it <= off && off < 64 + it + 16) {
                let k = if off < it + 16 { off - it } else { off - (64 + it) };
                assert(0 <= k < 16);
                let _ = spec_mem_i16(s24.mem, f_ptr, (rdi * 128 + iter * 16) as int + k);
            } else {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s24.mem[a] == s0.mem[a] && s24.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l1_inner(code, code_base, exts, idx + 24, s_blk, s24, f_ptr, z_ptr, f_in, rdi, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s24, s_end, 24, ((3 - iter) * 24) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l1_outer(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 2,
        idx + (2 - rdi) * 104 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x010au64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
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
            if m < (rdi * 128) as int {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((2 - rdi) * 104) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x019au64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f_in, 64, 2, 0).0, -1664, 1664),
    decreases 2 - rdi,
{
    let ea_z = (z_ptr + (rdi * 2 + 4) as u64) as u64;
    lemma_ntt_l1_outer_code(code);
    lemma_ntt_l1_inner_code(code);
    assert(code[0x010a] == 0xc4u8 && code[0x010b] == 0xe2u8 && code[0x010c] == 0x7du8 && code[0x010d] == 0x79u8 && code[0x010e] == 0x54u8 && code[0x010f] == 0x7au8 && code[0x0110] == 0x04u8);
    assert(0xc2u8 == (0x80u8 | 0x40u8 | 0x00u8 | 2u8) as u8) by (bit_vector);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x010a, s0.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RDI, 1u8, 4i8, true);
    lemma_eval_addr_sib2_disp(s0, REG_RDX, REG_RDI, 4i64, s0.rip.wrapping_add(7u64));
    lemma_mem_range_readable_subrange(s0, z_ptr, 256, ea_z, 2);
    let s1 = lemma_step_vpbroadcastw_mem(code, code_base, exts[idx as int], s0, 7usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RDI, 2u8)), disp: 4i64, rip_rel: false }, ea_z);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_mov_rr64(code, 0x0111, s1.rip, REG_RAX, REG_RDI);
    let s2 = lemma_step_mov_rr64(code, code_base, exts[(idx + 1) as int], s1, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_shift_ri64(code, 0x0114, s2.rip, ShiftOp::Shl, 4u8, REG_RAX, 8u8, false);
    let s3 = lemma_step_shift_imm64(code, code_base, exts[(idx + 2) as int], s2, 4usize, ShiftOp::Shl, REG_RAX, 8u8);
    assert((rdi as u64) << 8u64 == (rdi * 256) as u64) by { let rv = rdi as u64; assert((rv << 8u64) == rv * 256u64) by (bit_vector) requires rv < 2u64; };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_alu_rr64(code, 0x0118, s3.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s1, REG_RCX) == f_ptr && spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s3, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s3.regs, REG_RCX, Width::W64, true) == f_ptr);
    assert(spec_ntt_gprs_eq(s0, s3)) by {
        assert(spec_ntt_gprs_eq(s0, s1) && spec_ntt_gprs_eq(s1, s2) && spec_ntt_gprs_eq(s2, s3));
    };
    let s4 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s3, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s4, REG_RCX) == f_ptr && spec_reg64(s4, REG_RDX) == z_ptr && spec_reg64(s4, REG_RDI) == rdi as u64 && spec_reg64(s4, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s0, s4)) by { assert(spec_ntt_gprs_eq(s0, s3) && spec_ntt_gprs_eq(s3, s4)); };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_alu_rr64(code, 0x011b, s4.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s5 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s4, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s4, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    // Note: s5 has f_in on [rdi*128 .. (rdi+1)*128); build s_blk view via f_in.
    assert(spec_reg64(s5, REG_RCX) == f_ptr && spec_reg64(s5, REG_RDX) == z_ptr && spec_reg64(s5, REG_RDI) == rdi as u64 && spec_reg64(s5, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s0, s5)) by { assert(spec_ntt_gprs_eq(s4, s5)); };
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k) == ZETAS_MONT_HS@[2 + rdi as int] by {
        assert(s5.ymm == s1.ymm);
        lemma_mem_i16_eq_outside_ntt(s_entry.mem, s0.mem, f_ptr, 512, z_ptr, 2 + rdi as int);
        assert(spec_mem_i16(s0.mem, z_ptr, 2 + rdi as int) == spec_mem_i16(s_entry.mem, z_ptr, 2 + rdi as int));
    };
    let s101 = lemma_ntt_l1_inner(code, code_base, exts, idx + 5, s0, s5, f_ptr, z_ptr, f_in, rdi, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s101, 5, 96);

    lemma_decode_inc_r64(code, 0x018d, s101.rip, REG_RDI);
    let s102 = lemma_step_inc_r64(code, code_base, exts[(idx + 101) as int], s101, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s101.regs, REG_RDI, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_R8, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_R9, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_R12, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s101.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s101, REG_RDI).wrapping_add(1u64));
    assert(spec_ntt_gprs_eq(s0, s102));
    assert(spec_reg64(s102, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s102, REG_RCX) == f_ptr
        && spec_reg64(s102, REG_RDX) == z_ptr && spec_reg64(s102, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s101, s102, 101);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0190, s102.rip, 7u8, AluOp::Cmp, REG_RDI, 2u8);
    assert(spec_sign_extend(2u64, Width::W8, Width::W64) == 2u64) by (bit_vector);
    assert((2u64 & 0xffff_ffff_ffff_ffffu64) == 2u64) by (bit_vector);
    let s103 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 102) as int], s102, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(2u64), 2u64);
    assert(s103.flags.cf == (spec_reg64(s102, REG_RDI) < 2u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s102, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (2u64 & 0xffff_ffff_ffff_ffffu64) == 2u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s102, s103, 102);

    assert(0x70u8 == (0xffff_ff70u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff70u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff70u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff70u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0196, 0xffff_ff70u32);
    lemma_decode_jb_rel32(code, 0x0194, s103.rip, 0xffff_ff70u32);
    assert(spec_sext_u32_to_u64(0xffff_ff70u32) == 0xffff_ffff_ffff_ff70u64) by (bit_vector);
    assert(s103.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff70u64) == code_base.wrapping_add(0x010au64));
    let s104 = lemma_step_jb(code, code_base, exts[(idx + 103) as int], s103, 6usize, code_base.wrapping_add(0x010au64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s103, s104, 103);

    if rdi == 1 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 64, 2, 2, 0);
        lemma_ntt_layer_spec_canon(f_in, 64, 2);
        let f_res = spec_ntt_blocks(f_in, 64, 2, 0).0;
        assert(spec_ntt_repr(s104.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 64, 2, m));
            };
            assert forall|m: int| 0 <= m < 256 implies -1664 <= #[trigger] spec_mem_i16(s104.mem, f_ptr, m) as int && spec_mem_i16(s104.mem, f_ptr, m) as int <= 1664 by {
                assert(s104.mem == s101.mem);
            };
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s104.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(s104.mem == s101.mem && f_res[m] == spec_ntt_layer_fn(f_in, 64, 2, m));
            };
        };
        s104
    } else {
        assert(s104.mem == s101.mem);
        assert(spec_mem_eq_outside(s_entry.mem, s104.mem, f_ptr, 512)) by {
            lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s101.mem, f_ptr, 512);
        };
        assert forall|m: int| 0 <= m < 256 implies (
            if m < ((rdi + 1) * 128) as int {
                -1664 <= #[trigger] spec_mem_i16(s104.mem, f_ptr, m) as int
                && spec_mem_i16(s104.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s104.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 64, 2, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s104.mem, f_ptr, m) as int
                && spec_mem_i16(s104.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s104.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ) by {
            if m < (rdi * 128) as int {
                assert(spec_mem_i16(s101.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            } else if m < ((rdi + 1) * 128) as int {
            } else {
                assert(spec_mem_i16(s101.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l1_outer(code, code_base, exts, idx + 104, s_entry, s104, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s104, s_end, 104, ((1 - rdi) * 104) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2, idx + 2 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x01b1u64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.mem == s0.mem, s2.flags == s0.flags,
        s2.ymm.len() == 512, s2.rip == code_base.wrapping_add(0x01bcu64),
        spec_perms_eq(s_blk, s2),
        spec_mlkem_const_ymms(s2),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int]
        ),
{
    let blk_base = (f_ptr + (rdi * 128) as u64) as u64;
    let rsi = (iter * 32) as u64;
    let ea0 = (blk_base + rsi) as u64;
    let ea1 = (blk_base + rsi + 64) as u64;
    lemma_ntt_l2_inner_code(code);
    assert(code[0x01b1] == 0xc5u8 && code[0x01b2] == 0xfeu8 && code[0x01b3] == 0x6fu8 && code[0x01b4] == 0x04u8 && code[0x01b5] == 0x30u8);
    assert(code[0x01b6] == 0xc5u8 && code[0x01b7] == 0xfeu8 && code[0x01b8] == 0x6fu8 && code[0x01b9] == 0x4cu8 && code[0x01ba] == 0x30u8 && code[0x01bb] == 0x40u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x01b1, s0.rip, false, 0u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RAX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x01b6, s1.rip, false, 1u8, REG_RAX, REG_RSI, 64i8, true);
    lemma_eval_addr_sib1_disp(s1, REG_RAX, REG_RSI, 64i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 64i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int]
    ) by {
        lemma_ymm_mem_load_i16(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16(s0.mem, ea1, k);
        assert(spec_read_ymm_concrete(s2.ymm, 0u8) == spec_read_ymm_concrete(s1.ymm, 0u8));
        assert(spec_read_ymm_concrete(s2.ymm, 2u8) == spec_read_ymm_concrete(s0.ymm, 2u8));
    };
    s2
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s19: SpecConcreteState, f_ptr: u64, rdi: nat, iter: nat,
) -> (s24: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2, idx + 5 <= exts.len(),
        s19.regs.len() == 128 && s19.ymm.len() == 512, s19.rip == code_base.wrapping_add(0x0202u64),
        spec_perms_eq(s_blk, s19),
        spec_reg64(s19, REG_RCX) == f_ptr,
        spec_reg64(s19, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s19, REG_RDI) == rdi as u64,
        spec_reg64(s19, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s19, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s19, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s19),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s19, 5) == Some(s24),
        s24.regs.len() == 128 && s24.ymm.len() == 512,
        s24.rip == if iter < 1 { code_base.wrapping_add(0x01b1u64) } else { code_base.wrapping_add(0x0217u64) },
        spec_perms_eq(s_blk, s24),
        spec_reg64(s24, REG_RCX) == f_ptr,
        spec_reg64(s24, REG_RDX) == spec_reg64(s_blk, REG_RDX),
        spec_reg64(s24, REG_RDI) == rdi as u64,
        spec_reg64(s24, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s24, REG_RSI) == ((iter + 1) * 32) as u64,
        spec_reg64(s24, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_ntt_gprs_eq(s19, s24),
        spec_mlkem_const_ymms(s24),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s24.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int],
        forall|a: u64|
            !(((f_ptr + (rdi * 128 + iter * 32) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 128 + iter * 32) as u64) as nat) + 32)
            && !(((f_ptr + (rdi * 128 + iter * 32 + 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 128 + iter * 32 + 64) as u64) as nat) + 32)
                ==> #[trigger] s24.mem[a] == s19.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
            && spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
        ),
{
    let blk_base = (f_ptr + (rdi * 128) as u64) as u64;
    let rsi = (iter * 32) as u64;
    let ea0 = (blk_base + rsi) as u64;
    let ea1 = (blk_base + rsi + 64) as u64;
    lemma_ntt_l2_inner_code(code);
    assert(code[0x0202] == 0xc5u8 && code[0x0203] == 0xfeu8 && code[0x0204] == 0x7fu8 && code[0x0205] == 0x0cu8 && code[0x0206] == 0x30u8);
    assert(code[0x0207] == 0xc5u8 && code[0x0208] == 0xfeu8 && code[0x0209] == 0x7fu8 && code[0x020a] == 0x44u8 && code[0x020b] == 0x30u8 && code[0x020c] == 0x40u8);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s19, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0202, s19.rip, true, 1u8, REG_RAX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s19, REG_RAX, REG_RSI, 0i64, s19.rip.wrapping_add(5u64));
    let s20 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s19, 5usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 1u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s19, s20);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0207, s20.rip, true, 0u8, REG_RAX, REG_RSI, 64i8, true);
    lemma_eval_addr_sib1_disp(s20, REG_RAX, REG_RSI, 64i64, s20.rip.wrapping_add(6u64));
    let s21 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s20, 6usize, true, MemAddr { base: Some(REG_RAX), index: Some((REG_RSI, 1u8)), disp: 64i64, rip_rel: false }, 0u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s20, s21, 1);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x020d, s21.rip, 0u8, AluOp::Add, REG_RSI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s22 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s21, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s22, REG_RCX) == f_ptr && spec_reg64(s22, REG_RDX) == spec_reg64(s_blk, REG_RDX)
        && spec_reg64(s22, REG_RDI) == rdi as u64 && spec_reg64(s22, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64
        && spec_reg64(s22, REG_RSP) == spec_reg64(s_blk, REG_RSP));
    assert(spec_ntt_gprs_eq(s19, s22)) by { assert(spec_ntt_gprs_eq(s19, s21) && spec_ntt_gprs_eq(s21, s22)); };
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s22, REG_RSI) == ((iter + 1) * 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s19, s21, s22, 2);
    lemma_decode_alu_ri64_s8(code, 0x0211, s22.rip, 7u8, AluOp::Cmp, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64 && (0x40u64 & 0xffff_ffff_ffff_ffffu64) == 0x40u64) by (bit_vector);
    let s23 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s22, 4usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64);
    assert(s23.flags.cf == (spec_reg64(s22, REG_RSI) < 0x40u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s22, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x40u64 & 0xffff_ffff_ffff_ffffu64) == 0x40u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s19, s22, s23, 3);
    lemma_decode_jb_rel8(code, 0x0215, s23.rip, 0x9au8);
    assert(spec_sext_u8_to_u64(0x9au8) == 0xffff_ffff_ffff_ff9au64) by (bit_vector);
    assert(s23.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff9au64) == code_base.wrapping_add(0x01b1u64));
    let s24 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s23, 2usize, code_base.wrapping_add(0x01b1u64));
    lemma_exec_snoc(code, code_base, exts, idx, s19, s23, s24, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 1u8), k)
    by {
        lemma_ymm_mem_store_i16(s20.mem, ea0, spec_read_ymm_concrete(s19.ymm, 1u8), k);
        lemma_mem_i16_eq_outside_ntt(s20.mem, s21.mem, ea1, 32, f_ptr, (rdi * 64 + iter * 16) as int + k);
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s20.mem, ea0, k) == spec_mem_i16(s20.mem, f_ptr, (rdi * 64 + iter * 16) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) == spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 0u8), k)
    by {
        lemma_ymm_mem_store_i16(s21.mem, ea1, spec_read_ymm_concrete(s20.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s20.ymm, 0u8) == spec_read_ymm_concrete(s19.ymm, 0u8));
        assert(s24.mem == s21.mem);
        assert(spec_mem_i16(s21.mem, ea1, k) == spec_mem_i16(s21.mem, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k));
    };
    s24
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_math(mem_blk: Map<u64, u8>, mem24: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat, iter: nat)
    requires
        rdi < 4 && iter < 2,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 64) as int <= m < ((rdi + 1) * 64) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem_blk, f_ptr, m) as int
            && spec_mem_i16(mem_blk, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem_blk, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k + 32), ZETAS_MONT_HS@[4 + rdi as int])))
            && spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k + 32)
                == spec_barrett_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(mem_blk, f_ptr, (rdi * 64 + iter * 16) as int + k + 32), ZETAS_MONT_HS@[4 + rdi as int])))
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int
            && spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, (rdi * 64 + iter * 16) as int + k) as int
            && -1664 <= spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int
            && spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int <= 1664
            && (spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, (rdi * 64 + iter * 16) as int + 32 + k) as int
        ),
{
    let zi = 4 + rdi as int;
    lemma_zetas_mont_prop(zi);
    assert forall|k: int| 0 <= k < 16 implies (
        -1664 <= #[trigger] spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int
        && spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, (rdi * 64 + iter * 16) as int + k) as int
        && -1664 <= spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int
        && spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int <= 1664
        && (spec_mem_i16(mem24, f_ptr, (rdi * 64 + iter * 16) as int + 32 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, (rdi * 64 + iter * 16) as int + 32 + k) as int
    ) by {
        let m = (rdi * 64 + iter * 16) as int + k;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 64, rdi as int, (iter * 16) as int + k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 32, 64, rdi as int, (iter * 16) as int + k + 32);
        lemma_ntt_bfly_lane_math(spec_mem_i16(mem_blk, f_ptr, m), spec_mem_i16(mem_blk, f_ptr, m + 32), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 32], spec_zeta(zi));
    };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_inner(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_blk: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>,
    rdi: nat, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 4 && iter < 2,
        idx + (2 - iter) * 24 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x01b1u64),
        spec_perms_eq(s_blk, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s_blk, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RAX) == (f_ptr + (rdi * 128) as u64) as u64,
        spec_reg64(s0, REG_RSI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_mlkem_const_ymms(s0),
        forall|k: int| 0 <= k < 16 ==> #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s0.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int],
        spec_mem_range_rws(s_blk, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 64) as int <= m < ((rdi + 1) * 64) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s_blk.mem, f_ptr, m) as int
            && spec_mem_i16(s_blk.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s_blk.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        spec_mem_eq_outside(s_blk.mem, s0.mem, (f_ptr + (rdi * 128) as u64) as u64, 128),
        forall|m: int| 0 <= m < 256 ==> (
            if ((0 <= (m - (rdi * 64) as int)) && ((m - (rdi * 64) as int) < ((iter * 16) as int)))
                || ((32 <= (m - (rdi * 64) as int)) && ((m - (rdi * 64) as int) < (32 + (iter * 16) as int))) {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((2 - iter) * 24) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0217u64),
        spec_perms_eq(s_blk, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RDI) == rdi as u64,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_blk, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_blk.mem, s_out.mem, (f_ptr + (rdi * 128) as u64) as u64, 128),
        forall|m: int| 0 <= m < 256 ==> (
            if (rdi * 64) as int <= m < ((rdi + 1) * 64) as int {
                -1664 <= #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) as int
                && spec_mem_i16(s_out.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s_out.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                #[trigger] spec_mem_i16(s_out.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ),
    decreases 2 - iter,
{
    let s2 = lemma_ntt_l2_p1(code, code_base, exts, idx, s_blk, s0, f_ptr, rdi, iter);
    let s19 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 2, s2, 0x01bc);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s19, 2, 17);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s19.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int] by {
        assert(spec_read_ymm_concrete(s19.ymm, 2u8) == spec_read_ymm_concrete(s2.ymm, 2u8));
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
    };
    let s24 = lemma_ntt_l2_p2(code, code_base, exts, idx + 19, s_blk, s19, f_ptr, rdi, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s19, s24, 19, 5);
    assert(s2.mem == s0.mem && s19.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + k)
            == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32), ZETAS_MONT_HS@[4 + rdi as int])))
        && spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32)
            == spec_barrett_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s_blk.mem, f_ptr, (rdi * 64 + iter * 16) as int + k + 32), ZETAS_MONT_HS@[4 + rdi as int])))
    ) by {
        let m = (rdi * 64 + iter * 16) as int + k;
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s2.ymm, 0u8), k);
        assert(spec_mem_i16(s0.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m));
        assert(spec_mem_i16(s0.mem, f_ptr, m + 32) == spec_mem_i16(s_blk.mem, f_ptr, m + 32));
    };
    lemma_ntt_l2_math(s_blk.mem, s24.mem, f_ptr, f_in, rdi, iter);
    if iter == 1 {
        assert forall|m: int| 0 <= m < 256 implies (
            if (rdi * 64) as int <= m < ((rdi + 1) * 64) as int {
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                #[trigger] spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ) by {
            let b = (rdi * 64) as int;
            if b <= m && m < b + 64 {
                if m < b + 16 || (b + 32 <= m && m < b + 48) {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s24.mem[a] == s19.mem[a] && s24.mem[(a + 1u64) as u64] == s19.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                } else {
                    let k = if m < b + 32 { m - (b + 16) } else { m - (b + 48) };
                    assert(0 <= k < 16);
                    let _ = spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + 16) as int + k);
                }
            } else {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s24.mem[a] == s19.mem[a] && s24.mem[(a + 1u64) as u64] == s19.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        s24
    } else {
        assert forall|m: int| 0 <= m < 256 implies (
            if ((0 <= (m - (rdi * 64) as int)) && ((m - (rdi * 64) as int) < (((iter + 1) * 16) as int)))
                || ((32 <= (m - (rdi * 64) as int)) && ((m - (rdi * 64) as int) < (32 + ((iter + 1) * 16) as int))) {
                -1664 <= #[trigger] spec_mem_i16(s24.mem, f_ptr, m) as int
                && spec_mem_i16(s24.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s24.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                #[trigger] spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s_blk.mem, f_ptr, m)
            }
        ) by {
            let off = m - (rdi * 64) as int;
            let it = (iter * 16) as int;
            if (it <= off && off < it + 16) || (32 + it <= off && off < 32 + it + 16) {
                let k = if off < it + 16 { off - it } else { off - (32 + it) };
                assert(0 <= k < 16);
                let _ = spec_mem_i16(s24.mem, f_ptr, (rdi * 64 + iter * 16) as int + k);
            } else {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s24.mem[a] == s19.mem[a] && s24.mem[(a + 1u64) as u64] == s19.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s24.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l2_inner(code, code_base, exts, idx + 24, s_blk, s24, f_ptr, z_ptr, f_in, rdi, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s24, s_end, 24, ((1 - iter) * 24) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l2_outer(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 4,
        idx + (4 - rdi) * 56 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x019du64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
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
            if m < (rdi * 64) as int {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((4 - rdi) * 56) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0224u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f_in, 32, 4, 0).0, -1664, 1664),
    decreases 4 - rdi,
{
    let ea_z = (z_ptr + (rdi * 2 + 8) as u64) as u64;
    lemma_ntt_l2_outer_code(code);
    lemma_ntt_l2_inner_code(code);
    assert(code[0x019d] == 0xc4u8 && code[0x019e] == 0xe2u8 && code[0x019f] == 0x7du8 && code[0x01a0] == 0x79u8 && code[0x01a1] == 0x54u8 && code[0x01a2] == 0x7au8 && code[0x01a3] == 0x08u8);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x019d, s0.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RDI, 1u8, 8i8, true);
    lemma_eval_addr_sib2_disp(s0, REG_RDX, REG_RDI, 8i64, s0.rip.wrapping_add(7u64));
    lemma_mem_range_readable_subrange(s0, z_ptr, 256, ea_z, 2);
    let s1 = lemma_step_vpbroadcastw_mem(code, code_base, exts[idx as int], s0, 7usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RDI, 2u8)), disp: 8i64, rip_rel: false }, ea_z);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_mov_rr64(code, 0x01a4, s1.rip, REG_RAX, REG_RDI);
    let s2 = lemma_step_mov_rr64(code, code_base, exts[(idx + 1) as int], s1, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_shift_ri64(code, 0x01a7, s2.rip, ShiftOp::Shl, 4u8, REG_RAX, 7u8, false);
    let s3 = lemma_step_shift_imm64(code, code_base, exts[(idx + 2) as int], s2, 4usize, ShiftOp::Shl, REG_RAX, 7u8);
    assert((rdi as u64) << 7u64 == (rdi * 128) as u64) by { let rv = rdi as u64; assert((rv << 7u64) == rv * 128u64) by (bit_vector) requires rv < 4u64; };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_alu_rr64(code, 0x01ab, s3.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s1, REG_RCX) == f_ptr && spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s3, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s3.regs, REG_RCX, Width::W64, true) == f_ptr);
    assert(spec_ntt_gprs_eq(s0, s3)) by {
        assert(spec_ntt_gprs_eq(s0, s1) && spec_ntt_gprs_eq(s1, s2) && spec_ntt_gprs_eq(s2, s3));
    };
    let s4 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s3, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s4, REG_RCX) == f_ptr && spec_reg64(s4, REG_RDX) == z_ptr && spec_reg64(s4, REG_RDI) == rdi as u64 && spec_reg64(s4, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s0, s4)) by { assert(spec_ntt_gprs_eq(s0, s3) && spec_ntt_gprs_eq(s3, s4)); };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_alu_rr64(code, 0x01ae, s4.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s5 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s4, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s4, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    assert(spec_reg64(s5, REG_RCX) == f_ptr && spec_reg64(s5, REG_RDX) == z_ptr && spec_reg64(s5, REG_RDI) == rdi as u64 && spec_reg64(s5, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s0, s5)) by { assert(spec_ntt_gprs_eq(s4, s5)); };
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k) == ZETAS_MONT_HS@[4 + rdi as int] by {
        assert(s5.ymm == s1.ymm);
        lemma_mem_i16_eq_outside_ntt(s_entry.mem, s0.mem, f_ptr, 512, z_ptr, 4 + rdi as int);
        assert(spec_mem_i16(s0.mem, z_ptr, 4 + rdi as int) == spec_mem_i16(s_entry.mem, z_ptr, 4 + rdi as int));
    };
    let s53 = lemma_ntt_l2_inner(code, code_base, exts, idx + 5, s0, s5, f_ptr, z_ptr, f_in, rdi, 0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s53, 5, 48);

    lemma_decode_inc_r64(code, 0x0217, s53.rip, REG_RDI);
    let s54 = lemma_step_inc_r64(code, code_base, exts[(idx + 53) as int], s53, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s53.regs, REG_RDI, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_R8, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_R9, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_R12, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s53.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s53, REG_RDI).wrapping_add(1u64));
    assert(spec_ntt_gprs_eq(s0, s54));
    assert(spec_reg64(s54, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s54, REG_RCX) == f_ptr
        && spec_reg64(s54, REG_RDX) == z_ptr && spec_reg64(s54, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s53, s54, 53);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x021a, s54.rip, 7u8, AluOp::Cmp, REG_RDI, 4u8);
    assert(spec_sign_extend(4u64, Width::W8, Width::W64) == 4u64) by (bit_vector);
    assert((4u64 & 0xffff_ffff_ffff_ffffu64) == 4u64) by (bit_vector);
    let s55 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 54) as int], s54, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(4u64), 4u64);
    assert(s55.flags.cf == (spec_reg64(s54, REG_RDI) < 4u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s54, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (4u64 & 0xffff_ffff_ffff_ffffu64) == 4u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s54, s55, 54);

    assert(0x79u8 == (0xffff_ff79u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff79u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff79u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff79u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0220, 0xffff_ff79u32);
    lemma_decode_jb_rel32(code, 0x021e, s55.rip, 0xffff_ff79u32);
    assert(spec_sext_u32_to_u64(0xffff_ff79u32) == 0xffff_ffff_ffff_ff79u64) by (bit_vector);
    assert(s55.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff79u64) == code_base.wrapping_add(0x019du64));
    let s56 = lemma_step_jb(code, code_base, exts[(idx + 55) as int], s55, 6usize, code_base.wrapping_add(0x019du64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s55, s56, 55);

    if rdi == 3 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 32, 4, 4, 0);
        lemma_ntt_layer_spec_canon(f_in, 32, 4);
        let f_res = spec_ntt_blocks(f_in, 32, 4, 0).0;
        assert(spec_ntt_repr(s56.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 32, 4, m));
            };
            assert forall|m: int| 0 <= m < 256 implies -1664 <= #[trigger] spec_mem_i16(s56.mem, f_ptr, m) as int && spec_mem_i16(s56.mem, f_ptr, m) as int <= 1664 by {
                assert(s56.mem == s53.mem);
            };
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s56.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(s56.mem == s53.mem && f_res[m] == spec_ntt_layer_fn(f_in, 32, 4, m));
            };
        };
        s56
    } else {
        assert(s56.mem == s53.mem);
        assert(spec_mem_eq_outside(s_entry.mem, s56.mem, f_ptr, 512)) by {
            lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s53.mem, f_ptr, 512);
        };
        assert forall|m: int| 0 <= m < 256 implies (
            if m < ((rdi + 1) * 64) as int {
                -1664 <= #[trigger] spec_mem_i16(s56.mem, f_ptr, m) as int
                && spec_mem_i16(s56.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s56.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 32, 4, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s56.mem, f_ptr, m) as int
                && spec_mem_i16(s56.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s56.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ) by {
            if m < (rdi * 64) as int {
                assert(spec_mem_i16(s53.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            } else if m < ((rdi + 1) * 64) as int {
            } else {
                assert(spec_mem_i16(s53.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l2_outer(code, code_base, exts, idx + 56, s_entry, s56, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s56, s_end, 56, ((3 - rdi) * 56) as nat);
        s_end
    }
}

/// Layer 3 (`len=16`, `i=8..16`, `8 * 28 = 224` steps after `xor rdi, rdi`, `0x0227..0x0299`).
#[verifier::spinoff_prover]
proof fn lemma_ntt_l3_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, rdi: nat,
) -> (s6: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 8, idx + 6 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0227u64),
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
        spec_exec_n_from(code, code_base, exts, idx, s0, 6) == Some(s6),
        s6.regs.len() == 128 && s6.ymm.len() == 512, s6.rip == code_base.wrapping_add(0x0241u64),
        s6.mem == s0.mem, spec_perms_eq(s_entry, s6),
        spec_reg64(s6, REG_RCX) == f_ptr, spec_reg64(s6, REG_RDX) == z_ptr,
        spec_reg64(s6, REG_RDI) == rdi as u64,
        spec_reg64(s6, REG_RAX) == (f_ptr + (rdi * 64) as u64) as u64,
        spec_reg64(s6, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s6),
        spec_mlkem_const_ymms(s6),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + 16 + k)
            && spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 2u8), k) == ZETAS_MONT_HS@[8 + rdi as int]
        ),
{
    let ea_z = (z_ptr + (rdi * 2 + 16) as u64) as u64;
    let ea0 = (f_ptr + (rdi * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_ntt_l3_code(code);
    assert(code[0x0227] == 0xc4u8 && code[0x0228] == 0xe2u8 && code[0x0229] == 0x7du8 && code[0x022a] == 0x79u8 && code[0x022b] == 0x54u8 && code[0x022c] == 0x7au8 && code[0x022d] == 0x10u8);
    assert(code[0x0238] == 0xc5u8 && code[0x0239] == 0xfeu8 && code[0x023a] == 0x6fu8 && code[0x023b] == 0x00u8);
    assert(code[0x023c] == 0xc5u8 && code[0x023d] == 0xfeu8 && code[0x023e] == 0x6fu8 && code[0x023f] == 0x48u8 && code[0x0240] == 0x20u8);
    assert(0xe2u8 == (0x80u8 | 0x40u8 | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert((1u8 << 1u8) == 2u8) by (bit_vector);
    lemma_decode_vpbroadcast_mem_sib(code, 0x0227, s0.rip, SimdElemWidth::W16, 0x79u8, 2u8, REG_RDX, REG_RDI, 1u8, 16i8, true);
    lemma_eval_addr_sib2_disp(s0, REG_RDX, REG_RDI, 16i64, s0.rip.wrapping_add(7u64));
    lemma_mem_range_readable_subrange(s0, z_ptr, 256, ea_z, 2);
    let s1 = lemma_step_vpbroadcastw_mem(code, code_base, exts[idx as int], s0, 7usize, 2u8, MemAddr { base: Some(REG_RDX), index: Some((REG_RDI, 2u8)), disp: 16i64, rip_rel: false }, ea_z);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_mov_rr64(code, 0x022e, s1.rip, REG_RAX, REG_RDI);
    let s2 = lemma_step_mov_rr64(code, code_base, exts[(idx + 1) as int], s1, 3usize, REG_RAX, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_shift_ri64(code, 0x0231, s2.rip, ShiftOp::Shl, 4u8, REG_RAX, 6u8, false);
    let s3 = lemma_step_shift_imm64(code, code_base, exts[(idx + 2) as int], s2, 4usize, ShiftOp::Shl, REG_RAX, 6u8);
    assert((rdi as u64) << 6u64 == (rdi * 64) as u64) by { let rv = rdi as u64; assert((rv << 6u64) == rv * 64u64) by (bit_vector) requires rv < 8u64; };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_alu_rr64(code, 0x0235, s3.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    assert(spec_reg64(s1, REG_RCX) == f_ptr && spec_reg64(s2, REG_RCX) == f_ptr && spec_reg64(s3, REG_RCX) == f_ptr);
    assert(spec_read_reg_concrete(s3.regs, REG_RCX, Width::W64, true) == f_ptr);
    assert(spec_ntt_gprs_eq(s0, s3)) by {
        assert(spec_ntt_gprs_eq(s0, s1) && spec_ntt_gprs_eq(s1, s2) && spec_ntt_gprs_eq(s2, s3));
    };
    let s4 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s3, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), f_ptr, None);
    assert(spec_reg64(s4, REG_RCX) == f_ptr && spec_reg64(s4, REG_RDX) == z_ptr && spec_reg64(s4, REG_RDI) == rdi as u64 && spec_reg64(s4, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s0, s4)) by { assert(spec_ntt_gprs_eq(s0, s3) && spec_ntt_gprs_eq(s3, s4)); };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_mem_range_rws_subrange(s4, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s4, f_ptr, 512, ea1, 32);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x0238, s4.rip, false, 0u8, REG_RAX, 0i8, false);
    lemma_eval_addr_base_disp_ntt(s4, REG_RAX, 0i64, s4.rip.wrapping_add(4u64));
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s4, 4usize, true, 0u8, MemAddr { base: Some(REG_RAX), index: None, disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x023c, s5.rip, false, 1u8, REG_RAX, 32i8, true);
    lemma_eval_addr_base_disp_ntt(s5, REG_RAX, 32i64, s5.rip.wrapping_add(5u64));
    let s6 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 5) as int], s5, 5usize, true, 1u8, MemAddr { base: Some(REG_RAX), index: None, disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 0u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 1u8), k) == spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + 16 + k)
        && spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 2u8), k) == ZETAS_MONT_HS@[8 + rdi as int]
    ) by {
        lemma_ymm_mem_load_i16(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16(s0.mem, ea1, k);
        assert(spec_read_ymm_concrete(s6.ymm, 0u8) == spec_read_ymm_concrete(s5.ymm, 0u8));
        assert(spec_read_ymm_concrete(s6.ymm, 2u8) == spec_read_ymm_concrete(s1.ymm, 2u8));
        assert(spec_mem_i16(s0.mem, z_ptr, 8 + rdi as int) == spec_mem_i16(s_entry.mem, z_ptr, 8 + rdi as int));
    };
    s6
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l3_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s23: SpecConcreteState, f_ptr: u64, z_ptr: u64, rdi: nat,
) -> (s28: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 8, idx + 5 <= exts.len(),
        s23.regs.len() == 128 && s23.ymm.len() == 512, s23.rip == code_base.wrapping_add(0x0287u64),
        spec_perms_eq(s_entry, s23),
        spec_reg64(s23, REG_RCX) == f_ptr, spec_reg64(s23, REG_RDX) == z_ptr,
        spec_reg64(s23, REG_RDI) == rdi as u64,
        spec_reg64(s23, REG_RAX) == (f_ptr + (rdi * 64) as u64) as u64,
        spec_reg64(s23, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s23),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s23, 5) == Some(s28),
        s28.regs.len() == 128 && s28.ymm.len() == 512,
        s28.rip == if rdi < 7 { code_base.wrapping_add(0x0227u64) } else { code_base.wrapping_add(0x0299u64) },
        spec_perms_eq(s_entry, s28),
        spec_reg64(s28, REG_RCX) == f_ptr, spec_reg64(s28, REG_RDX) == z_ptr,
        spec_reg64(s28, REG_RDI) == (rdi + 1) as u64,
        spec_reg64(s28, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s23, s28),
        spec_mlkem_const_ymms(s28),
        spec_mem_eq_outside(s23.mem, s28.mem, (f_ptr + (rdi * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s23.ymm, 1u8), k)
            && spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + 16 + k) == spec_ymm_i16(spec_read_ymm_concrete(s23.ymm, 0u8), k)
        ),
{
    let ea0 = (f_ptr + (rdi * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_ntt_l3_code(code);
    assert(code[0x0287] == 0xc5u8 && code[0x0288] == 0xfeu8 && code[0x0289] == 0x7fu8 && code[0x028a] == 0x08u8);
    assert(code[0x028b] == 0xc5u8 && code[0x028c] == 0xfeu8 && code[0x028d] == 0x7fu8 && code[0x028e] == 0x40u8 && code[0x028f] == 0x20u8);
    lemma_mem_range_rws_subrange(s23, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s23, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 0u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x0287, s23.rip, true, 1u8, REG_RAX, 0i8, false);
    lemma_eval_addr_base_disp_ntt(s23, REG_RAX, 0i64, s23.rip.wrapping_add(4u64));
    let s24 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 0) as int], s23, 4usize, true, MemAddr { base: Some(REG_RAX), index: None, disp: 0i64, rip_rel: false }, 1u8, ea0);
    lemma_exec_one(code, code_base, exts, idx, s23, s24);
    lemma_decode_vex2_vmovdqu_base_disp(code, 0x028b, s24.rip, true, 0u8, REG_RAX, 32i8, true);
    lemma_eval_addr_base_disp_ntt(s24, REG_RAX, 32i64, s24.rip.wrapping_add(5u64));
    let s25 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 1) as int], s24, 5usize, true, MemAddr { base: Some(REG_RAX), index: None, disp: 32i64, rip_rel: false }, 0u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s23, s24, s25, 1);
    lemma_decode_inc_r64(code, 0x0290, s25.rip, REG_RDI);
    let s26 = lemma_step_inc_r64(code, code_base, exts[(idx + 2) as int], s25, 3usize, REG_RDI);
    lemma_read_write_reg64_same(s25.regs, REG_RDI, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_RCX, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_RDX, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_RSP, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_RBP, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_RBX, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_R8, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_R9, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_R12, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_R14, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s25.regs, REG_RDI, REG_R15, Width::W64, true, spec_reg64(s25, REG_RDI).wrapping_add(1u64));
    assert(spec_ntt_gprs_eq(s23, s26));
    assert(spec_reg64(s26, REG_RDI) == (rdi + 1) as u64 && spec_reg64(s26, REG_RCX) == f_ptr
        && spec_reg64(s26, REG_RDX) == z_ptr && spec_reg64(s26, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    lemma_exec_snoc(code, code_base, exts, idx, s23, s25, s26, 2);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0293, s26.rip, 7u8, AluOp::Cmp, REG_RDI, 8u8);
    assert(spec_sign_extend(8u64, Width::W8, Width::W64) == 8u64 && (8u64 & 0xffff_ffff_ffff_ffffu64) == 8u64) by (bit_vector);
    let s27 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s26, 4usize, AluOp::Cmp, Width::W64, true, REG_RDI, Operand::Imm(8u64), 8u64);
    assert(s27.flags.cf == (spec_reg64(s26, REG_RDI) < 8u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s26, REG_RDI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (8u64 & 0xffff_ffff_ffff_ffffu64) == 8u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s23, s26, s27, 3);
    lemma_decode_jb_rel8(code, 0x0297, s27.rip, 0x8eu8);
    assert(spec_sext_u8_to_u64(0x8eu8) == 0xffff_ffff_ffff_ff8eu64) by (bit_vector);
    assert(s27.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ff8eu64) == code_base.wrapping_add(0x0227u64));
    let s28 = lemma_step_jb(code, code_base, exts[(idx + 4) as int], s27, 2usize, code_base.wrapping_add(0x0227u64));
    lemma_exec_snoc(code, code_base, exts, idx, s23, s27, s28, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s23.ymm, 1u8), k)
    by {
        lemma_ymm_mem_store_i16(s24.mem, ea0, spec_read_ymm_concrete(s23.ymm, 1u8), k);
        lemma_mem_i16_eq_outside_ntt(s24.mem, s25.mem, ea1, 32, f_ptr, (rdi * 32) as int + k);
        assert(s28.mem == s25.mem);
        assert(spec_mem_i16(s24.mem, ea0, k) == spec_mem_i16(s24.mem, f_ptr, (rdi * 32) as int + k));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + 16 + k) == spec_ymm_i16(spec_read_ymm_concrete(s23.ymm, 0u8), k)
    by {
        lemma_ymm_mem_store_i16(s25.mem, ea1, spec_read_ymm_concrete(s24.ymm, 0u8), k);
        assert(spec_read_ymm_concrete(s24.ymm, 0u8) == spec_read_ymm_concrete(s23.ymm, 0u8));
        assert(s28.mem == s25.mem);
        assert(spec_mem_i16(s25.mem, ea1, k) == spec_mem_i16(s25.mem, f_ptr, (rdi * 32) as int + 16 + k));
    };
    s28
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l3_math(mem0: Map<u64, u8>, mem28: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, rdi: nat)
    requires
        rdi < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
            && spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k + 16)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
        ),
    ensures
        forall|k: int| 0 <= k < 16 ==> (
            -1664 <= #[trigger] spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int && spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int <= 1664
            && (spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, (rdi * 32) as int + k) as int
            && -1664 <= spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int && spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int <= 1664
            && (spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, (rdi * 32) as int + 16 + k) as int
        ),
{
    let zi = 8 + rdi as int;
    lemma_zetas_mont_prop(zi);
    assert forall|k: int| 0 <= k < 16 implies (
        -1664 <= #[trigger] spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int && spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int <= 1664
        && (spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, (rdi * 32) as int + k) as int
        && -1664 <= spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int && spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int <= 1664
        && (spec_mem_i16(mem28, f_ptr, (rdi * 32) as int + 16 + k) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, (rdi * 32) as int + 16 + k) as int
    ) by {
        let m = (rdi * 32) as int + k;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 32, rdi as int, k);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 16, 32, rdi as int, k + 16);
        lemma_ntt_bfly_lane_math(spec_mem_i16(mem0, f_ptr, m), spec_mem_i16(mem0, f_ptr, m + 16), ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 16], spec_zeta(zi));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l3_exec(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, rdi: nat,
) -> (s28: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 8,
        idx + 28 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0227u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 28) == Some(s28),
        s28.regs.len() == 128 && s28.ymm.len() == 512,
        s28.rip == if rdi < 7 { code_base.wrapping_add(0x0227u64) } else { code_base.wrapping_add(0x0299u64) },
        spec_perms_eq(s_entry, s28),
        spec_reg64(s28, REG_RCX) == f_ptr,
        spec_reg64(s28, REG_RDX) == z_ptr,
        spec_reg64(s28, REG_RDI) == (rdi + 1) as u64,
        spec_reg64(s28, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s28),
        spec_mlkem_const_ymms(s28),
        forall|a: u64|
            !(((f_ptr + (rdi * 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 64) as u64) as nat) + 64)
                ==> #[trigger] s28.mem[a] == s0.mem[a],
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
            && spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k + 16)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
        ),
{
    let s6 = lemma_ntt_l3_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, rdi);
    let s23 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 6, s6, 0x0241);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s23, 6, 17);
    let s28 = lemma_ntt_l3_p2(code, code_base, exts, idx + 23, s_entry, s23, f_ptr, z_ptr, rdi);
    lemma_exec_seq(code, code_base, exts, idx, s0, s23, s28, 23, 5);
    assert(s6.mem == s0.mem && s23.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
        && spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k + 16)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (rdi * 32) as int + k + 16), ZETAS_MONT_HS@[8 + rdi as int])))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s6.ymm, 0u8), k);
    };
    s28
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l3_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s28: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 8,
        idx + 28 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0227u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
        spec_reg64(s0, REG_RDI) == rdi as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
            && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 28) == Some(s28),
        s28.regs.len() == 128 && s28.ymm.len() == 512,
        s28.rip == if rdi < 7 { code_base.wrapping_add(0x0227u64) } else { code_base.wrapping_add(0x0299u64) },
        spec_perms_eq(s_entry, s28),
        spec_reg64(s28, REG_RCX) == f_ptr,
        spec_reg64(s28, REG_RDX) == z_ptr,
        spec_reg64(s28, REG_RDI) == (rdi + 1) as u64,
        spec_reg64(s28, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s28),
        spec_mlkem_const_ymms(s28),
        spec_mem_eq_outside(s_entry.mem, s28.mem, f_ptr, 512),
        forall|a: u64|
            !(((f_ptr + (rdi * 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (rdi * 64) as u64) as nat) + 64)
                ==> #[trigger] s28.mem[a] == s0.mem[a],
        forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s28.mem, f_ptr, m) as int
            && spec_mem_i16(s28.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s28.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, m) as int
        ),
{
    let s28 = lemma_ntt_l3_exec(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, rdi);
    lemma_ntt_l3_math(s0.mem, s28.mem, f_ptr, f_in, rdi);
    assert forall|m: int| (rdi * 32) as int <= m < ((rdi + 1) * 32) as int implies (
        -1664 <= #[trigger] spec_mem_i16(s28.mem, f_ptr, m) as int
        && spec_mem_i16(s28.mem, f_ptr, m) as int <= 1664
        && (spec_mem_i16(s28.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, m) as int
    ) by {
        let k = if m < (rdi * 32) as int + 16 { m - (rdi * 32) as int } else { m - (rdi * 32) as int - 16 };
        let _ = spec_mem_i16(s28.mem, f_ptr, (rdi * 32) as int + k);
    };
    assert(spec_mem_eq_outside(s_entry.mem, s28.mem, f_ptr, 512)) by {
        lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s28.mem, f_ptr, 512);
    };
    s28
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l3_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, z_ptr: u64, f_in: Seq<u16>, rdi: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        rdi < 8,
        idx + (8 - rdi) * 28 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0227u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_RDX) == z_ptr,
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
            if m < (rdi * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - rdi) * 28) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0299u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == z_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f_in, 16, 8, 0).0, -1664, 1664),
    decreases 8 - rdi,
{
    let s28 = lemma_ntt_l3_step(code, code_base, exts, idx, s_entry, s0, f_ptr, z_ptr, f_in, rdi);
    if rdi == 7 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 16, 8, 8, 0);
        lemma_ntt_layer_spec_canon(f_in, 16, 8);
        let f_res = spec_ntt_blocks(f_in, 16, 8, 0).0;
        assert(spec_ntt_repr(s28.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 16, 8, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (
                -1664 <= #[trigger] spec_mem_i16(s28.mem, f_ptr, m) as int
                && spec_mem_i16(s28.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s28.mem, f_ptr, m) as int) % 3329 == f_res[m] as int
            ) by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 16, 8, m));
                if m < 224 {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s28.mem[a] == s0.mem[a] && s28.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s28.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
        };
        s28
    } else {
        assert forall|m: int| 0 <= m < 256 implies (
            if m < ((rdi + 1) * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s28.mem, f_ptr, m) as int
                && spec_mem_i16(s28.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s28.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 16, 8, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s28.mem, f_ptr, m) as int
                && spec_mem_i16(s28.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s28.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ) by {
            if m < (rdi * 32) as int || m >= ((rdi + 1) * 32) as int {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s28.mem[a] == s0.mem[a] && s28.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s28.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l3_loop(code, code_base, exts, idx + 28, s_entry, s28, f_ptr, z_ptr, f_in, rdi + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s28, s_end, 28, ((7 - rdi) * 28) as nat);
        s_end
    }
}

/// Layer 4 (`len=8`, `i=16..32`, `8 * 30 = 240` steps after `xor rsi; xor rdi`, `0x029f..0x032e`).
#[verifier::spinoff_prover]
proof fn lemma_ntt_l4_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, iter: nat,
) -> (s5: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x029fu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_NTT_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s5),
        s5.regs == s0.regs, s5.mem == s0.mem, s5.flags == s0.flags,
        s5.ymm.len() == 512, s5.rip == code_base.wrapping_add(0x02bcu64),
        spec_perms_eq(s_entry, s5),
        spec_mlkem_const_ymms(s5),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }))
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }) + 8)
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
                == ZETAS_MONT_HS@[16 + 2 * (iter as int) + (if k < 8 { 0int } else { 1int })]
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r8_ptr + (iter * 32) as u64) as u64;
    lemma_ntt_l4_code(code);
    assert(code[0x029f] == 0xc5u8 && code[0x02a0] == 0xfeu8 && code[0x02a1] == 0x6fu8 && code[0x02a2] == 0x34u8 && code[0x02a3] == 0x31u8);
    assert(code[0x02a4] == 0xc5u8 && code[0x02a5] == 0xfeu8 && code[0x02a6] == 0x6fu8 && code[0x02a7] == 0x7cu8 && code[0x02a8] == 0x31u8 && code[0x02a9] == 0x20u8);
    assert(code[0x02aa] == 0xc4u8 && code[0x02ab] == 0xe3u8 && code[0x02ac] == 0x4du8 && code[0x02ad] == 0x46u8 && code[0x02ae] == 0xc7u8 && code[0x02af] == 0x20u8);
    assert(code[0x02b0] == 0xc4u8 && code[0x02b1] == 0xe3u8 && code[0x02b2] == 0x4du8 && code[0x02b3] == 0x46u8 && code[0x02b4] == 0xcfu8 && code[0x02b5] == 0x31u8);
    assert(code[0x02b6] == 0xc4u8 && code[0x02b7] == 0xc1u8 && code[0x02b8] == 0x7eu8 && code[0x02b9] == 0x6fu8 && code[0x02ba] == 0x14u8 && code[0x02bb] == 0x38u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r8_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by { assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by { assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64); } };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x4du8 == (((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 8u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x029f, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x02a4, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vperm2i128_rr(code, 0x02aa, s2.rip, 0u8, 6u8, 7u8, 0x20u8);
    let s3 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 2) as int], s2, 6usize, 0u8, 6u8, 7u8, 0x20u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vperm2i128_rr(code, 0x02b0, s3.rip, 1u8, 6u8, 7u8, 0x31u8);
    let s4 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 3) as int], s3, 6usize, 1u8, 6u8, 7u8, 0x31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_sib(code, 0x02b6, s4.rip, false, 2u8, REG_R8, REG_RDI);
    lemma_eval_addr_sib1_disp(s4, REG_R8, REG_RDI, 0i64, s4.rip.wrapping_add(6u64));
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s4, 6usize, true, 2u8, MemAddr { base: Some(REG_R8), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }))
    by {
        let lo_i = if k < 8 { k } else { k - 8 };
        lemma_ymm_mem_load_i16(s0.mem, ea0, k);
        lemma_ymm_mem_load_i16(s0.mem, ea1, lo_i);
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x20u8, k);
        assert(spec_read_ymm_concrete(s5.ymm, 0u8) == spec_read_ymm_concrete(s3.ymm, 0u8));
        assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_read_ymm_concrete(s2.ymm, 6u8));
        assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + (if k < 8 { k } else { k + 8 }) + 8)
    by {
        let hi_i = if k < 8 { k + 8 } else { k };
        lemma_ymm_mem_load_i16(s0.mem, ea0, hi_i);
        lemma_ymm_mem_load_i16(s0.mem, ea1, k);
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), 0x31u8, k);
        assert(spec_read_ymm_concrete(s5.ymm, 1u8) == spec_read_ymm_concrete(s4.ymm, 1u8));
        assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_read_ymm_concrete(s2.ymm, 6u8));
        assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
        assert(spec_read_ymm_concrete(s4.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
        assert(spec_read_ymm_concrete(s4.ymm, 7u8) == spec_read_ymm_concrete(s2.ymm, 7u8));
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
            == ZETAS_MONT_HS@[16 + 2 * (iter as int) + (if k < 8 { 0int } else { 1int })]
    by {
        lemma_ymm_mem_load_i16(s0.mem, ea_z, k);
        lemma_layer_tables_prop((iter * 16) as int + k);
        lemma_mem_i16_eq_outside_ntt(s_entry.mem, s0.mem, f_ptr, 512, r8_ptr, (iter * 16) as int + k);
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s_entry.mem, r8_ptr, (iter * 16) as int + k));
    };
    s5
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l4_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s22: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s30: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 8 <= exts.len(),
        s22.regs.len() == 128 && s22.ymm.len() == 512, s22.rip == code_base.wrapping_add(0x0302u64),
        spec_perms_eq(s_entry, s22),
        spec_reg64(s22, REG_RCX) == f_ptr,
        spec_reg64(s22, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s22, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s22),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s22, 8) == Some(s30),
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == if iter < 7 { code_base.wrapping_add(0x029fu64) } else { code_base.wrapping_add(0x032eu64) },
        spec_perms_eq(s_entry, s30),
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_RDX) == spec_reg64(s22, REG_RDX),
        spec_reg64(s30, REG_R8) == spec_reg64(s22, REG_R8),
        spec_reg64(s30, REG_R9) == spec_reg64(s22, REG_R9),
        spec_reg64(s30, REG_R12) == spec_reg64(s22, REG_R12),
        spec_reg64(s30, REG_RSP) == spec_reg64(s22, REG_RSP),
        spec_ntt_gprs_eq(s22, s30),
        spec_reg64(s30, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s30, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_mlkem_const_ymms(s30),
        spec_mem_eq_outside(s22.mem, s30.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
            && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
        ),
        forall|k: int| 8 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
            && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 16) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_ntt_l4_code(code);
    assert(code[0x0302] == 0xc4u8 && code[0x0303] == 0xe3u8 && code[0x0304] == 0x75u8 && code[0x0305] == 0x46u8 && code[0x0306] == 0xf0u8 && code[0x0307] == 0x20u8);
    assert(code[0x0308] == 0xc4u8 && code[0x0309] == 0xe3u8 && code[0x030a] == 0x75u8 && code[0x030b] == 0x46u8 && code[0x030c] == 0xf8u8 && code[0x030d] == 0x31u8);
    assert(code[0x030e] == 0xc5u8 && code[0x030f] == 0xfeu8 && code[0x0310] == 0x7fu8 && code[0x0311] == 0x34u8 && code[0x0312] == 0x31u8);
    assert(code[0x0313] == 0xc5u8 && code[0x0314] == 0xfeu8 && code[0x0315] == 0x7fu8 && code[0x0316] == 0x7cu8 && code[0x0317] == 0x31u8 && code[0x0318] == 0x20u8);
    lemma_mem_range_rws_subrange(s22, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s22, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0x75u8 == (((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vperm2i128_rr(code, 0x0302, s22.rip, 6u8, 1u8, 0u8, 0x20u8);
    let s23 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 0) as int], s22, 6usize, 6u8, 1u8, 0u8, 0x20u8);
    lemma_exec_one(code, code_base, exts, idx, s22, s23);
    lemma_decode_vperm2i128_rr(code, 0x0308, s23.rip, 7u8, 1u8, 0u8, 0x31u8);
    let s24 = lemma_step_vperm2i128_rr(code, code_base, exts[(idx + 1) as int], s23, 6usize, 7u8, 1u8, 0u8, 0x31u8);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s23, s24, 1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x030e, s24.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s24, REG_RCX, REG_RSI, 0i64, s24.rip.wrapping_add(5u64));
    let s25 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s24, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s24, s25, 2);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0313, s25.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s25, REG_RCX, REG_RSI, 32i64, s25.rip.wrapping_add(6u64));
    let s26 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s25, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s25, s26, 3);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0319, s26.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s27 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s26, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s27, REG_RSI) == (iter * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s26, s27, 4);
    lemma_decode_alu_ri64_s8(code, 0x031d, s27.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s28 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s27, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_reg64(s28, REG_RCX) == f_ptr && spec_reg64(s28, REG_RDX) == spec_reg64(s22, REG_RDX)
        && spec_reg64(s28, REG_R8) == spec_reg64(s22, REG_R8) && spec_reg64(s28, REG_R9) == spec_reg64(s22, REG_R9)
        && spec_reg64(s28, REG_R12) == spec_reg64(s22, REG_R12) && spec_reg64(s28, REG_RSP) == spec_reg64(s22, REG_RSP)
        && spec_ntt_gprs_eq(s22, s28));
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s28, REG_RDI) == ((iter + 1) * 32) as u64);
    assert(spec_reg64(s28, REG_RSI) == ((iter + 1) * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s27, s28, 5);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0321, s28.rip, REG_RSI, 7u8, 0x0200u32);
    let s29 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 6) as int], s28, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s29.flags.cf == (spec_reg64(s28, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s28, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s22, s28, s29, 6);
    assert(0x71u8 == (0xffff_ff71u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff71u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff71u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff71u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x032a, 0xffff_ff71u32);
    lemma_decode_jb_rel32(code, 0x0328, s29.rip, 0xffff_ff71u32);
    assert(spec_sext_u32_to_u64(0xffff_ff71u32) == 0xffff_ffff_ffff_ff71u64) by (bit_vector);
    assert(s29.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff71u64) == code_base.wrapping_add(0x029fu64));
    let s30 = lemma_step_jb(code, code_base, exts[(idx + 7) as int], s29, 6usize, code_base.wrapping_add(0x029fu64));
    lemma_exec_snoc(code, code_base, exts, idx, s22, s29, s30, 7);
    assert forall|k: int| 0 <= k < 8 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
    by {
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), 0x20u8, k);
        lemma_ymm_mem_store_i16(s25.mem, ea0, spec_read_ymm_concrete(s23.ymm, 6u8), k);
        lemma_mem_i16_eq_outside_ntt(s25.mem, s26.mem, ea1, 32, f_ptr, (iter * 32) as int + k);
        assert(spec_read_ymm_concrete(s24.ymm, 6u8) == spec_read_ymm_concrete(s23.ymm, 6u8));
        assert(s30.mem == s26.mem);
    };
    assert forall|k: int| 0 <= k < 8 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
    by {
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), 0x20u8, k + 8);
        lemma_ymm_mem_store_i16(s25.mem, ea0, spec_read_ymm_concrete(s23.ymm, 6u8), k + 8);
        lemma_mem_i16_eq_outside_ntt(s25.mem, s26.mem, ea1, 32, f_ptr, (iter * 32) as int + k + 8);
        assert(spec_read_ymm_concrete(s24.ymm, 6u8) == spec_read_ymm_concrete(s23.ymm, 6u8));
        assert(s30.mem == s26.mem);
    };
    assert forall|k: int| 8 <= k < 16 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
    by {
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), 0x31u8, k - 8);
        lemma_ymm_mem_store_i16(s26.mem, ea1, spec_read_ymm_concrete(s24.ymm, 7u8), k - 8);
        assert(s30.mem == s26.mem);
    };
    assert forall|k: int| 8 <= k < 16 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 16) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
    by {
        lemma_vperm2i128_i16(spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), 0x31u8, k);
        lemma_ymm_mem_store_i16(s26.mem, ea1, spec_read_ymm_concrete(s24.ymm, 7u8), k);
        assert(s30.mem == s26.mem);
    };
    s30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l4_math_lane(
    a_i16: i16, b_i16: i16, r_lo: i16, r_hi: i16,
    f_in: Seq<u16>, base: int, k: int, iter: nat, hi_half: bool,
)
    requires
        iter < 8, f_in.len() == 256,
        forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16,
        base == (iter * 32) as int,
        if !hi_half { 0 <= k && k < 8 } else { 8 <= k && k < 16 },
        ({
            let m = if !hi_half { base + k } else { base + k + 8 };
            let zi = 16 + 2 * (iter as int) + (if !hi_half { 0int } else { 1int });
            -1664 <= a_i16 as int && a_i16 as int <= 1664
            && -1664 <= b_i16 as int && b_i16 as int <= 1664
            && (a_i16 as int) % 3329 == f_in[m] as int
            && (b_i16 as int) % 3329 == f_in[m + 8] as int
            && r_lo == spec_barrett_i16(a_i16.wrapping_add(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi])))
            && r_hi == spec_barrett_i16(a_i16.wrapping_sub(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi])))
        }),
    ensures ({
        let m = if !hi_half { base + k } else { base + k + 8 };
        -1664 <= r_lo as int && r_lo as int <= 1664
        && (r_lo as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
        && -1664 <= r_hi as int && r_hi as int <= 1664
        && (r_hi as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m + 8) as int
    }),
{
    let m = if !hi_half { base + k } else { base + k + 8 };
    let zi = 16 + 2 * (iter as int) + (if !hi_half { 0int } else { 1int });
    let rem = if !hi_half { k } else { k - 8 };
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m, 16, 2 * (iter as int) + (if !hi_half { 0int } else { 1int }), rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(m + 8, 16, 2 * (iter as int) + (if !hi_half { 0int } else { 1int }), rem + 8);
    lemma_zetas_mont_prop(zi);
    lemma_ntt_bfly_lane_math(a_i16, b_i16, ZETAS_MONT_HS@[zi], f_in[m], f_in[m + 8], spec_zeta(zi));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l4_math(mem0: Map<u64, u8>, mem30: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] spec_mem_i16(mem30, f_ptr, (iter * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
            && spec_mem_i16(mem30, f_ptr, (iter * 32) as int + k + 8)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
        ),
        forall|k: int| 8 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem30, f_ptr, (iter * 32) as int + k + 8)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8).wrapping_add(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
            && spec_mem_i16(mem30, f_ptr, (iter * 32) as int + k + 16)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 8).wrapping_sub(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem30, f_ptr, m) as int && spec_mem_i16(mem30, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem30, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
        ),
{
    let base = (iter * 32) as int;
    assert forall|m: int| base <= m < base + 32 implies (
        -1664 <= #[trigger] spec_mem_i16(mem30, f_ptr, m) as int && spec_mem_i16(mem30, f_ptr, m) as int <= 1664
        && (spec_mem_i16(mem30, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
    ) by {
        if m < base + 16 {
            let k = if m < base + 8 { m - base } else { m - base - 8 };
            lemma_ntt_l4_math_lane(spec_mem_i16(mem0, f_ptr, base + k), spec_mem_i16(mem0, f_ptr, base + k + 8), spec_mem_i16(mem30, f_ptr, base + k), spec_mem_i16(mem30, f_ptr, base + k + 8), f_in, base, k, iter, false);
        } else {
            let k = if m < base + 24 { m - base - 8 } else { m - base - 16 };
            lemma_ntt_l4_math_lane(spec_mem_i16(mem0, f_ptr, base + k + 8), spec_mem_i16(mem0, f_ptr, base + k + 16), spec_mem_i16(mem30, f_ptr, base + k + 8), spec_mem_i16(mem30, f_ptr, base + k + 16), f_in, base, k, iter, true);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l4_exec(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, iter: nat,
) -> (s30: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 30 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x029fu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s0, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_NTT_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 30) == Some(s30),
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == if iter < 7 { code_base.wrapping_add(0x029fu64) } else { code_base.wrapping_add(0x032eu64) },
        spec_perms_eq(s_entry, s30),
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s30, REG_R8) == r8_ptr,
        spec_reg64(s30, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s30, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s30, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s30, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_reg64(s30, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s30),
        spec_mlkem_const_ymms(s30),
        forall|a: u64|
            !(((f_ptr + (iter * 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 64) as u64) as nat) + 64)
                ==> #[trigger] s30.mem[a] == s0.mem[a],
        forall|k: int| 0 <= k < 8 ==> (
            #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
            && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
        ),
        forall|k: int| 8 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
            && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 16)
                == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
        ),
{
    let s5 = lemma_ntt_l4_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r8_ptr, iter);
    let s22 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 5, s5, 0x02bc);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s22, 5, 17);
    let s30 = lemma_ntt_l4_p2(code, code_base, exts, idx + 22, s_entry, s22, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s22, s30, 22, 8);
    assert(s5.mem == s0.mem && s22.mem == s0.mem);
    assert forall|k: int| 0 <= k < 8 implies (
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
        && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8), ZETAS_MONT_HS@[16 + 2 * (iter as int)])))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k);
    };
    assert forall|k: int| 8 <= k < 16 implies (
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 8)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
        && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + k + 16)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 8).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + k + 16), ZETAS_MONT_HS@[16 + 2 * (iter as int) + 1])))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k);
    };
    s30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l4_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s30: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 30 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x029fu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s0, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_NTT_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
            && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 30) == Some(s30),
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == if iter < 7 { code_base.wrapping_add(0x029fu64) } else { code_base.wrapping_add(0x032eu64) },
        spec_perms_eq(s_entry, s30),
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s30, REG_R8) == r8_ptr,
        spec_reg64(s30, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s30, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s30, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s30, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_reg64(s30, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s30),
        spec_mlkem_const_ymms(s30),
        spec_mem_eq_outside(s_entry.mem, s30.mem, f_ptr, 512),
        forall|a: u64|
            !(((f_ptr + (iter * 64) as u64) as nat) <= (a as nat) && (a as nat) < ((f_ptr + (iter * 64) as u64) as nat) + 64)
                ==> #[trigger] s30.mem[a] == s0.mem[a],
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
            && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
        ),
{
    let s30 = lemma_ntt_l4_exec(code, code_base, exts, idx, s_entry, s0, f_ptr, r8_ptr, iter);
    lemma_ntt_l4_math(s0.mem, s30.mem, f_ptr, f_in, iter);
    assert(spec_mem_eq_outside(s_entry.mem, s30.mem, f_ptr, 512)) by {
        lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s30.mem, f_ptr, 512);
    };
    s30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l4_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r8_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + (8 - iter) * 30 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x029fu64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s0, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s0, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r8_ptr, k) == ZETAS_NTT_L4_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            if m < (iter * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 30) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x032eu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RDX) == spec_reg64(s_entry, REG_RDX),
        spec_reg64(s_out, REG_R8) == r8_ptr,
        spec_reg64(s_out, REG_R9) == spec_reg64(s_entry, REG_R9),
        spec_reg64(s_out, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f_in, 8, 16, 0).0, -1664, 1664),
    decreases 8 - iter,
{
    let s30 = lemma_ntt_l4_step(code, code_base, exts, idx, s_entry, s0, f_ptr, r8_ptr, f_in, iter);
    if iter == 7 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 8, 16, 16, 0);
        lemma_ntt_layer_spec_canon(f_in, 8, 16);
        let f_res = spec_ntt_blocks(f_in, 8, 16, 0).0;
        assert(spec_ntt_repr(s30.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 8, 16, m));
            };
            assert forall|m: int| 0 <= m < 256 implies (
                -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
                && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == f_res[m] as int
            ) by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 8, 16, m));
                if m < 224 {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s30.mem[a] == s0.mem[a] && s30.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s30.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
        };
        s30
    } else {
        assert forall|m: int| 0 <= m < 256 implies (
            if m < ((iter + 1) * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
                && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 8, 16, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
                && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ) by {
            if m < (iter * 32) as int || m >= ((iter + 1) * 32) as int {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s30.mem[a] == s0.mem[a] && s30.mem[(a + 1u64) as u64] == s0.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s30.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l4_loop(code, code_base, exts, idx + 30, s_entry, s30, f_ptr, r8_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s30, s_end, 30, ((7 - iter) * 30) as nat);
        s_end
    }
}

/// Layer 5 (`len=4`, `i=32..64`, `8 * 30 = 240` steps after `xor rsi; xor rdi`, `0x0334..0x03bb`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l5_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r9_ptr: u64, iter: nat,
) -> (s5: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 5 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512, s0.rip == code_base.wrapping_add(0x0334u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr, spec_reg64(s0, REG_R9) == r9_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r9_ptr, k) == ZETAS_NTT_L5_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s5),
        s5.regs == s0.regs, s5.mem == s0.mem, s5.flags == s0.flags,
        s5.ymm.len() == 512, s5.rip == code_base.wrapping_add(0x034du64),
        spec_perms_eq(s_entry, s5),
        spec_mlkem_const_ymms(s5),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
            && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
                == ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)]
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r9_ptr + (iter * 32) as u64) as u64;
    lemma_ntt_l5_code(code);
    assert(code[0x0334] == 0xc5u8 && code[0x0335] == 0xfeu8 && code[0x0336] == 0x6fu8 && code[0x0337] == 0x34u8 && code[0x0338] == 0x31u8);
    assert(code[0x0339] == 0xc5u8 && code[0x033a] == 0xfeu8 && code[0x033b] == 0x6fu8 && code[0x033c] == 0x7cu8 && code[0x033d] == 0x31u8 && code[0x033e] == 0x20u8);
    assert(code[0x033f] == 0xc5u8 && code[0x0340] == 0xcdu8 && code[0x0341] == 0x6cu8 && code[0x0342] == 0xc7u8);
    assert(code[0x0343] == 0xc5u8 && code[0x0344] == 0xcdu8 && code[0x0345] == 0x6du8 && code[0x0346] == 0xcfu8);
    assert(code[0x0347] == 0xc4u8 && code[0x0348] == 0xc1u8 && code[0x0349] == 0x7eu8 && code[0x034a] == 0x6fu8 && code[0x034b] == 0x14u8 && code[0x034c] == 0x39u8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r9_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by { assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by { assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64); } };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xcdu8 == (0x80u8 | ((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 9u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0334, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0339, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vex2_bin_rr(code, 0x033f, s2.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 0u8, 6u8, 7u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 4usize, SimdAluOp::Vpunpcklqdq, true, 0u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, 0x0343, s3.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 1u8, 6u8, 7u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpunpckhqdq, true, 1u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_sib(code, 0x0347, s4.rip, false, 2u8, REG_R9, REG_RDI);
    lemma_eval_addr_sib1_disp(s4, REG_R9, REG_RDI, 0i64, s4.rip.wrapping_add(6u64));
    let s5 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 4) as int], s4, 6usize, true, 2u8, MemAddr { base: Some(REG_R9), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
        && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
        && spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 2u8), k)
            == ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)]
    ) by {
        let p_lo = spec_l5_perm(k / 4) * 8 + (k % 4);
        let p_hi = p_lo + 4;
        lemma_ymm_mem_load_i16(s0.mem, ea0, if p_lo < 16 { p_lo } else { p_lo - 16 });
        lemma_ymm_mem_load_i16(s0.mem, ea1, if p_lo < 16 { p_lo } else { p_lo - 16 });
        lemma_ymm_mem_load_i16(s0.mem, ea0, if p_hi < 16 { p_hi } else { p_hi - 16 });
        lemma_ymm_mem_load_i16(s0.mem, ea1, if p_hi < 16 { p_hi } else { p_hi - 16 });
        lemma_ymm_mem_load_i16(s0.mem, ea_z, k);
        lemma_layer_tables_prop((iter * 16) as int + k);
        lemma_vpunpckqdq_i16(false, spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        lemma_vpunpckqdq_i16(true, spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        assert(spec_read_ymm_concrete(s5.ymm, 0u8) == spec_read_ymm_concrete(s3.ymm, 0u8));
        assert(spec_read_ymm_concrete(s5.ymm, 1u8) == spec_read_ymm_concrete(s4.ymm, 1u8));
        assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_read_ymm_concrete(s2.ymm, 6u8));
        assert(spec_read_ymm_concrete(s2.ymm, 6u8) == spec_read_ymm_concrete(s1.ymm, 6u8));
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s_entry.mem, r9_ptr, (iter * 16) as int + k));
    };
    s5
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l5_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s22: SpecConcreteState, f_ptr: u64, iter: nat,
) -> (s30: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8, idx + 8 <= exts.len(),
        s22.regs.len() == 128 && s22.ymm.len() == 512, s22.rip == code_base.wrapping_add(0x0393u64),
        spec_perms_eq(s_entry, s22),
        spec_reg64(s22, REG_RCX) == f_ptr,
        spec_reg64(s22, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s22, REG_RDI) == (iter * 32) as u64,
        spec_mlkem_const_ymms(s22),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s22, 8) == Some(s30),
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == if iter < 7 { code_base.wrapping_add(0x0334u64) } else { code_base.wrapping_add(0x03bbu64) },
        spec_perms_eq(s_entry, s30),
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_R9) == spec_reg64(s22, REG_R9),
        spec_reg64(s30, REG_R12) == spec_reg64(s22, REG_R12),
        spec_reg64(s30, REG_RSP) == spec_reg64(s22, REG_RSP),
        spec_ntt_gprs_eq(s22, s30),
        spec_reg64(s30, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s30, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_mlkem_const_ymms(s30),
        spec_mem_eq_outside(s22.mem, s30.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
            && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_ntt_l5_code(code);
    assert(code[0x0393] == 0xc5u8 && code[0x0394] == 0xf5u8 && code[0x0395] == 0x6cu8 && code[0x0396] == 0xf0u8);
    assert(code[0x0397] == 0xc5u8 && code[0x0398] == 0xf5u8 && code[0x0399] == 0x6du8 && code[0x039a] == 0xf8u8);
    assert(code[0x039b] == 0xc5u8 && code[0x039c] == 0xfeu8 && code[0x039d] == 0x7fu8 && code[0x039e] == 0x34u8 && code[0x039f] == 0x31u8);
    assert(code[0x03a0] == 0xc5u8 && code[0x03a1] == 0xfeu8 && code[0x03a2] == 0x7fu8 && code[0x03a3] == 0x7cu8 && code[0x03a4] == 0x31u8 && code[0x03a5] == 0x20u8);
    lemma_mem_range_rws_subrange(s22, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s22, f_ptr, 512, ea1, 32);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x0393, s22.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 6u8, 1u8, 0u8);
    let s23 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s22, 4usize, SimdAluOp::Vpunpcklqdq, true, 6u8, 1u8, 0u8);
    lemma_exec_one(code, code_base, exts, idx, s22, s23);
    lemma_decode_vex2_bin_rr(code, 0x0397, s23.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 7u8, 1u8, 0u8);
    let s24 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s23, 4usize, SimdAluOp::Vpunpckhqdq, true, 7u8, 1u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s23, s24, 1);
    lemma_decode_vex2_vmovdqu_sib(code, 0x039b, s24.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s24, REG_RCX, REG_RSI, 0i64, s24.rip.wrapping_add(5u64));
    let s25 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s24, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s24, s25, 2);
    lemma_decode_vex2_vmovdqu_sib(code, 0x03a0, s25.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s25, REG_RCX, REG_RSI, 32i64, s25.rip.wrapping_add(6u64));
    let s26 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 3) as int], s25, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s25, s26, 3);
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x03a6, s26.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s27 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s26, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(spec_reg64(s27, REG_RSI) == (iter * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s26, s27, 4);
    lemma_decode_alu_ri64_s8(code, 0x03aa, s27.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s28 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s27, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_reg64(s28, REG_RCX) == f_ptr && spec_reg64(s28, REG_R9) == spec_reg64(s22, REG_R9)
        && spec_reg64(s28, REG_R12) == spec_reg64(s22, REG_R12) && spec_reg64(s28, REG_RSP) == spec_reg64(s22, REG_RSP)
        && spec_ntt_gprs_eq(s22, s28));
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s28, REG_RDI) == ((iter + 1) * 32) as u64);
    assert(spec_reg64(s28, REG_RSI) == ((iter + 1) * 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s22, s27, s28, 5);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x03ae, s28.rip, REG_RSI, 7u8, 0x0200u32);
    let s29 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 6) as int], s28, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s29.flags.cf == (spec_reg64(s28, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s28, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s22, s28, s29, 6);
    assert(0x79u8 == (0xffff_ff79u32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff79u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff79u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff79u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x03b7, 0xffff_ff79u32);
    lemma_decode_jb_rel32(code, 0x03b5, s29.rip, 0xffff_ff79u32);
    assert(spec_sext_u32_to_u64(0xffff_ff79u32) == 0xffff_ffff_ffff_ff79u64) by (bit_vector);
    assert(s29.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff79u64) == code_base.wrapping_add(0x0334u64));
    let s30 = lemma_step_jb(code, code_base, exts[(idx + 7) as int], s29, 6usize, code_base.wrapping_add(0x0334u64));
    lemma_exec_snoc(code, code_base, exts, idx, s22, s29, s30, 7);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 1u8), k)
    by {
        let q = k / 4; let rem = k % 4;
        let idx_l = spec_l5_perm(q) * 8 + rem;
        let lane = if idx_l < 16 { idx_l } else { idx_l - 16 };
        lemma_vpunpckqdq_i16(false, spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), lane);
        lemma_vpunpckqdq_i16(true, spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), lane);
        assert(spec_read_ymm_concrete(s24.ymm, 6u8) == spec_read_ymm_concrete(s23.ymm, 6u8));
        if idx_l < 16 {
            lemma_ymm_mem_store_i16(s25.mem, ea0, spec_read_ymm_concrete(s23.ymm, 6u8), lane);
            lemma_mem_i16_eq_outside_ntt(s25.mem, s26.mem, ea1, 32, f_ptr, (iter * 32) as int + idx_l);
        } else {
            lemma_ymm_mem_store_i16(s26.mem, ea1, spec_read_ymm_concrete(s24.ymm, 7u8), lane);
        }
        assert(s30.mem == s26.mem);
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4) == spec_ymm_i16(spec_read_ymm_concrete(s22.ymm, 0u8), k)
    by {
        let q = k / 4; let rem = k % 4;
        let idx_h = spec_l5_perm(q) * 8 + rem + 4;
        let lane = if idx_h < 16 { idx_h } else { idx_h - 16 };
        lemma_vpunpckqdq_i16(false, spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), lane);
        lemma_vpunpckqdq_i16(true, spec_read_ymm_concrete(s22.ymm, 1u8), spec_read_ymm_concrete(s22.ymm, 0u8), lane);
        assert(spec_read_ymm_concrete(s24.ymm, 6u8) == spec_read_ymm_concrete(s23.ymm, 6u8));
        if idx_h < 16 {
            lemma_ymm_mem_store_i16(s25.mem, ea0, spec_read_ymm_concrete(s23.ymm, 6u8), lane);
            lemma_mem_i16_eq_outside_ntt(s25.mem, s26.mem, ea1, 32, f_ptr, (iter * 32) as int + idx_h);
        } else {
            lemma_ymm_mem_store_i16(s26.mem, ea1, spec_read_ymm_concrete(s24.ymm, 7u8), lane);
        }
        assert(s30.mem == s26.mem);
    };
    s30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l5_math_lane(a_i16: i16, b_i16: i16, r_lo: i16, r_hi: i16, f_in: Seq<u16>, base: int, k: int, iter: nat)
    requires
        iter < 8, f_in.len() == 256,
        forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16,
        base == (iter * 32) as int, 0 <= k < 16,
        ({
            let pq = spec_l5_perm(k / 4);
            let p = pq * 8 + (k % 4);
            let zi = 32 + 4 * (iter as int) + pq;
            -1664 <= a_i16 as int && a_i16 as int <= 1664
            && -1664 <= b_i16 as int && b_i16 as int <= 1664
            && (a_i16 as int) % 3329 == f_in[base + p] as int
            && (b_i16 as int) % 3329 == f_in[base + p + 4] as int
            && r_lo == spec_barrett_i16(a_i16.wrapping_add(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi])))
            && r_hi == spec_barrett_i16(a_i16.wrapping_sub(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi])))
        }),
    ensures ({
        let p = spec_l5_perm(k / 4) * 8 + (k % 4);
        -1664 <= r_lo as int && r_lo as int <= 1664
        && (r_lo as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, base + p) as int
        && -1664 <= r_hi as int && r_hi as int <= 1664
        && (r_hi as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, base + p + 4) as int
    }),
{
    let q = k / 4; let rem = k % 4;
    let pq = spec_l5_perm(q);
    let p = pq * 8 + rem;
    let zi = 32 + 4 * (iter as int) + pq;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(base + p, 8, 4 * (iter as int) + pq, rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(base + p + 4, 8, 4 * (iter as int) + pq, rem + 4);
    lemma_zetas_mont_prop(zi);
    lemma_ntt_bfly_lane_math(a_i16, b_i16, ZETAS_MONT_HS@[zi], f_in[base + p], f_in[base + p + 4], spec_zeta(zi));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l5_math(mem0: Map<u64, u8>, mem30: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int && spec_mem_i16(mem0, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem30, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_add(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4), ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)])))
            && spec_mem_i16(mem30, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
                == spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_sub(spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4), ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)])))
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem30, f_ptr, m) as int && spec_mem_i16(mem30, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem30, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, m) as int
        ),
{
    let base = (iter * 32) as int;
    assert forall|m: int| base <= m < base + 32 implies (
        -1664 <= #[trigger] spec_mem_i16(mem30, f_ptr, m) as int && spec_mem_i16(mem30, f_ptr, m) as int <= 1664
        && (spec_mem_i16(mem30, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, m) as int
    ) by {
        let off = m - base;
        let blk = off / 8;
        let r = off % 8;
        let q = spec_l5_perm(blk);
        let rem = if r < 4 { r } else { r - 4 };
        let k = q * 4 + rem;
        assert(0 <= k < 16 && k / 4 == q && k % 4 == rem && spec_l5_perm(q) == blk);
        let p = blk * 8 + rem;
        assert(spec_l5_perm(k / 4) == blk && k % 4 == rem && base + p == base + spec_l5_perm(k / 4) * 8 + (k % 4));
        let _ = spec_mem_i16(mem30, f_ptr, base + spec_l5_perm(k / 4) * 8 + (k % 4));
        lemma_ntt_l5_math_lane(spec_mem_i16(mem0, f_ptr, base + p), spec_mem_i16(mem0, f_ptr, base + p + 4), spec_mem_i16(mem30, f_ptr, base + p), spec_mem_i16(mem30, f_ptr, base + p + 4), f_in, base, k, iter);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_l5_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r9_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + (8 - iter) * 30 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0334u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R9) == r9_ptr,
        spec_reg64(s0, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r9_ptr, k) == ZETAS_NTT_L5_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < 256 ==> (
            if m < (iter * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
                && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 30) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x03bbu64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_R9) == r9_ptr,
        spec_reg64(s_out, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        spec_ntt_repr(s_out.mem, f_ptr, spec_ntt_blocks(f_in, 4, 32, 0).0, -1664, 1664),
    decreases 8 - iter,
{
    let s5 = lemma_ntt_l5_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r9_ptr, iter);
    let s22 = lemma_step_ntt_bfly_ymm(code, code_base, exts, idx + 5, s5, 0x034d);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s22, 5, 17);
    let s30 = lemma_ntt_l5_p2(code, code_base, exts, idx + 22, s_entry, s22, f_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s22, s30, 22, 8);
    assert(s5.mem == s0.mem && s22.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4))
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_add(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4), ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)])))
        && spec_mem_i16(s30.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4)
            == spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4)).wrapping_sub(spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l5_perm(k / 4) * 8 + (k % 4) + 4), ZETAS_MONT_HS@[32 + 4 * (iter as int) + spec_l5_perm(k / 4)])))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s5.ymm, 0u8), k);
    };
    lemma_ntt_l5_math(s0.mem, s30.mem, f_ptr, f_in, iter);
    if iter == 7 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 4, 32, 32, 0);
        lemma_ntt_layer_spec_canon(f_in, 4, 32);
        let f_res = spec_ntt_blocks(f_in, 4, 32, 0).0;
        assert(spec_ntt_repr(s30.mem, f_ptr, f_res, -1664, 1664)) by {
            assert(f_res.len() == 256);
            assert forall|m: int| 0 <= m < 256 implies #[trigger] f_res[m] < 3329u16 by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 4, 32, m));
            };
            assert forall|m: int| 0 <= m < 256 implies -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664 by {
                if m < 224 {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s30.mem[a] == s22.mem[a] && s30.mem[(a + 1u64) as u64] == s22.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s30.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
            assert forall|m: int| 0 <= m < 256 implies (#[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == f_res[m] as int by {
                assert(f_res[m] == spec_ntt_layer_fn(f_in, 4, 32, m));
                if m < 224 {
                    let a = ((f_ptr as int) + m * 2) as u64;
                    assert(s30.mem[a] == s22.mem[a] && s30.mem[(a + 1u64) as u64] == s22.mem[(a + 1u64) as u64]);
                    assert(spec_mem_i16(s30.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
                }
            };
        };
        s30
    } else {
        assert(spec_mem_eq_outside(s_entry.mem, s30.mem, f_ptr, 512)) by {
            lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s30.mem, f_ptr, 512);
        };
        assert forall|m: int| 0 <= m < 256 implies (
            if m < ((iter + 1) * 32) as int {
                -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
                && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == spec_ntt_layer_fn(f_in, 4, 32, m) as int
            } else {
                -1664 <= #[trigger] spec_mem_i16(s30.mem, f_ptr, m) as int
                && spec_mem_i16(s30.mem, f_ptr, m) as int <= 1664
                && (spec_mem_i16(s30.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
            }
        ) by {
            if m < (iter * 32) as int || m >= ((iter + 1) * 32) as int {
                let a = ((f_ptr as int) + m * 2) as u64;
                assert(s30.mem[a] == s22.mem[a] && s30.mem[(a + 1u64) as u64] == s22.mem[(a + 1u64) as u64]);
                assert(spec_mem_i16(s30.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
            }
        };
        let s_end = lemma_ntt_l5_loop(code, code_base, exts, idx + 30, s_entry, s30, f_ptr, r9_ptr, f_in, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s30, s_end, 30, ((7 - iter) * 30) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_gather_lane(a: Seq<u8>, b: Seq<u8>, k: int)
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
    lemma_vpunpckqdq_i16(false, sa, sb, k);
    lemma_vpunpckqdq_i16(true, sa, sb, k);
    let src_lo = if k < 4 { k } else if k < 8 { k - 4 } else if k < 12 { k } else { k - 4 };
    let src_hi = if k < 4 { k + 4 } else if k < 8 { k } else if k < 12 { k + 4 } else { k };
    lemma_vpshufd_d8_i16(a, src_lo);
    lemma_vpshufd_d8_i16(b, src_lo);
    lemma_vpshufd_d8_i16(a, src_hi);
    lemma_vpshufd_d8_i16(b, src_hi);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_scatter_lane(lo: Seq<u8>, hi: Seq<u8>, k: int)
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
    lemma_vpshufd_d8_i16(u0, d0);
    lemma_vpshufd_d8_i16(u1, d0);
    lemma_vpshufd_d8_i16(u0, d1);
    lemma_vpshufd_d8_i16(u1, d1);
    lemma_vpunpckqdq_i16(false, lo, hi, s0);
    lemma_vpunpckqdq_i16(true, lo, hi, s0);
    lemma_vpunpckqdq_i16(false, lo, hi, s1);
    lemma_vpunpckqdq_i16(true, lo, hi, s1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r12_ptr: u64, iter: nat,
) -> (s7: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 7 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x03c1u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R12) == r12_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r12_ptr, k) == ZETAS_NTT_L6_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s7),
        s7.regs.len() == 128 && s7.ymm.len() == 512,
        s7.rip == code_base.wrapping_add(0x03e4u64),
        spec_perms_eq(s_entry, s7),
        s7.mem == s0.mem,
        spec_reg64(s7, REG_RCX) == f_ptr,
        spec_reg64(s7, REG_R12) == r12_ptr,
        spec_reg64(s7, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s7, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s7, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s7),
        spec_mlkem_const_ymms(s7),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
                == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)
                == ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    let ea_z = (r12_ptr + (iter * 32) as u64) as u64;
    lemma_ntt_l6_code(code);
    assert(code[0x03c1] == 0xc5u8 && code[0x03c2] == 0xfeu8 && code[0x03c3] == 0x6fu8 && code[0x03c4] == 0x34u8 && code[0x03c5] == 0x31u8);
    assert(code[0x03c6] == 0xc5u8 && code[0x03c7] == 0xfeu8 && code[0x03c8] == 0x6fu8 && code[0x03c9] == 0x7cu8 && code[0x03ca] == 0x31u8 && code[0x03cb] == 0x20u8);
    assert(code[0x03cc] == 0xc5u8 && code[0x03cd] == 0xfdu8 && code[0x03ce] == 0x70u8 && code[0x03cf] == 0xf6u8 && code[0x03d0] == 0xd8u8);
    assert(code[0x03d1] == 0xc5u8 && code[0x03d2] == 0xfdu8 && code[0x03d3] == 0x70u8 && code[0x03d4] == 0xffu8 && code[0x03d5] == 0xd8u8);
    assert(code[0x03d6] == 0xc5u8 && code[0x03d7] == 0xcdu8 && code[0x03d8] == 0x6cu8 && code[0x03d9] == 0xc7u8);
    assert(code[0x03da] == 0xc5u8 && code[0x03db] == 0xcdu8 && code[0x03dc] == 0x6du8 && code[0x03dd] == 0xcfu8);
    assert(code[0x03de] == 0xc4u8 && code[0x03df] == 0xc1u8 && code[0x03e0] == 0x7eu8 && code[0x03e1] == 0x6fu8 && code[0x03e2] == 0x14u8 && code[0x03e3] == 0x3cu8);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s0, f_ptr, 512, ea1, 32);
    lemma_mem_range_readable_subrange(s0, r12_ptr, 256, ea_z, 32);
    assert(spec_mem_bytes_readable(s0.mem_readable, ea_z, 32nat)) by {
        assert forall|k: int| 0 <= k < 32 implies #[trigger] s0.mem_readable[((ea_z as int) + k) as u64] by {
            assert(((ea_z as nat) + (k as nat)) as u64 == ((ea_z as int) + k) as u64);
        }
    };
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xcdu8 == (0x80u8 | ((6u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == ((if 2u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x40u8 | (if 12u8 >= 8u8 { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);

    lemma_decode_vex2_vmovdqu_sib(code, 0x03c1, s0.rip, false, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s0, REG_RCX, REG_RSI, 0i64, s0.rip.wrapping_add(5u64));
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[idx as int], s0, 5usize, true, 6u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, ea0);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    lemma_decode_vex2_vmovdqu_sib(code, 0x03c6, s1.rip, false, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s1, REG_RCX, REG_RSI, 32i64, s1.rip.wrapping_add(6u64));
    let s2 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 1) as int], s1, 6usize, true, 7u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    lemma_decode_vpshufd_rr(code, 0x03cc, s2.rip, 6u8, 6u8, 0xd8u8);
    let s3 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 2) as int], s2, 5usize, 6u8, 6u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_vpshufd_rr(code, 0x03d1, s3.rip, 7u8, 7u8, 0xd8u8);
    let s4 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 3) as int], s3, 5usize, 7u8, 7u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    lemma_decode_vex2_bin_rr(code, 0x03d6, s4.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 0u8, 6u8, 7u8);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 4usize, SimdAluOp::Vpunpcklqdq, true, 0u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);

    lemma_decode_vex2_bin_rr(code, 0x03da, s5.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 1u8, 6u8, 7u8);
    let s6 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s5, 4usize, SimdAluOp::Vpunpckhqdq, true, 1u8, 6u8, 7u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);

    lemma_decode_vex3_vmovdqu_sib(code, 0x03de, s6.rip, false, 2u8, REG_R12, REG_RDI);
    lemma_eval_addr_sib1_disp(s6, REG_R12, REG_RDI, 0i64, s6.rip.wrapping_add(6u64));
    let s7 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 6) as int], s6, 6usize, true, 2u8, MemAddr { base: Some(REG_R12), index: Some((REG_RDI, 1u8)), disp: 0i64, rip_rel: false }, ea_z);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);

    assert(spec_read_ymm_concrete(s7.ymm, 0u8) == spec_read_ymm_concrete(s5.ymm, 0u8));
    assert(spec_read_ymm_concrete(s7.ymm, 1u8) == spec_read_ymm_concrete(s6.ymm, 1u8));
    assert(spec_read_ymm_concrete(s3.ymm, 6u8) == spec_read_ymm_concrete(s4.ymm, 6u8));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k)
            == spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
        && spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)
            == ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]
    ) by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_ntt_l6_gather_lane(spec_read_ymm_concrete(s1.ymm, 6u8), spec_read_ymm_concrete(s2.ymm, 7u8), k);
        if p < 16 { lemma_ymm_mem_load_i16(s0.mem, ea0, p); } else { lemma_ymm_mem_load_i16(s0.mem, ea1, p - 16); }
        if p + 2 < 16 { lemma_ymm_mem_load_i16(s0.mem, ea0, p + 2); } else { lemma_ymm_mem_load_i16(s0.mem, ea1, p + 2 - 16); }
        lemma_ymm_mem_load_i16(s0.mem, ea_z, k);
        lemma_layer_tables_prop((iter * 16) as int + k);
        lemma_mem_i16_eq_outside_ntt(s_entry.mem, s0.mem, f_ptr, 512, r12_ptr, (iter * 16) as int + k);
        assert(spec_mem_i16(s0.mem, ea_z, k) == spec_mem_i16(s_entry.mem, r12_ptr, (iter * 16) as int + k));
    };
    s7
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_mid(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s7: SpecConcreteState, f_ptr: u64, r12_ptr: u64, iter: nat,
) -> (s30: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 23 <= exts.len(),
        s7.regs.len() == 128 && s7.ymm.len() == 512,
        s7.rip == code_base.wrapping_add(0x03e4u64),
        spec_perms_eq(s_entry, s7),
        spec_reg64(s7, REG_RCX) == f_ptr,
        spec_reg64(s7, REG_R12) == r12_ptr,
        spec_reg64(s7, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s7, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s7, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s7),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s7, 23) == Some(s30),
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == code_base.wrapping_add(0x0444u64),
        spec_perms_eq(s_entry, s30),
        s30.mem == s7.mem,
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_R12) == r12_ptr,
        spec_reg64(s30, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s30, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s30, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s7, s30),
        spec_mlkem_const_ymms(s30),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 1u8), k)
                == spec_caddq_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k).wrapping_add(
                    spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)))))
            && spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 0u8), k)
                == spec_caddq_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k).wrapping_sub(
                    spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)))))
        ),
{
    lemma_ntt_l6_code(code);
    assert(code.subrange(0x03ec, 0x03f4) =~= seq![0xc5u8, 0x95u8, 0xd5u8, 0xdbu8, 0xc5u8, 0x9du8, 0xe5u8, 0xdbu8]);
    assert(code.subrange(0x0404, 0x0411) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(code.subrange(0x041a, 0x041e) =~= seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8]);
    assert(code.subrange(0x0426, 0x0433) =~= seq![0xc5u8, 0x85u8, 0xfdu8, 0xdbu8, 0xc5u8, 0xe5u8, 0x71u8, 0xe3u8, 0x0au8, 0xc5u8, 0x9du8, 0xd5u8, 0xdbu8]);
    assert(code.subrange(0x043c, 0x0440) =~= seq![0xc5u8, 0x9du8, 0xdbu8, 0xdbu8]);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (0x80u8 | ((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);

    let s12 = lemma_step_mont_mul_ymm(code, code_base, exts, idx, s7, 0x03e4, 5u8, 1u8, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x03f8, s12.rip, true, 0xfdu8, SimdAluOp::Vpaddw, 1u8, 0u8, 5u8);
    let s13 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 5) as int], s12, 4usize, SimdAluOp::Vpaddw, true, 1u8, 0u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s7, s12, s13, 5);
    lemma_decode_vex2_bin_rr(code, 0x03fc, s13.rip, true, 0xf9u8, SimdAluOp::Vpsubw, 0u8, 0u8, 5u8);
    let s14 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s13, 4usize, SimdAluOp::Vpsubw, true, 0u8, 0u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s7, s13, s14, 6);
    let s19 = lemma_step_barrett_ymm(code, code_base, exts, idx + 7, s14, 0x0400, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s7, s14, s19, 7, 5);
    let s22 = lemma_step_caddq_ymm(code, code_base, exts, idx + 12, s19, 0x0415, 1u8);
    lemma_exec_seq(code, code_base, exts, idx, s7, s19, s22, 12, 3);
    let s27 = lemma_step_barrett_ymm(code, code_base, exts, idx + 15, s22, 0x0422, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s7, s22, s27, 15, 5);
    let s30 = lemma_step_caddq_ymm(code, code_base, exts, idx + 20, s27, 0x0437, 0u8);
    lemma_exec_seq(code, code_base, exts, idx, s7, s27, s30, 20, 3);

    assert(spec_read_ymm_concrete(s12.ymm, 0u8) == spec_read_ymm_concrete(s7.ymm, 0u8));
    assert(spec_read_ymm_concrete(s13.ymm, 0u8) == spec_read_ymm_concrete(s7.ymm, 0u8));
    assert(spec_read_ymm_concrete(s13.ymm, 5u8) == spec_read_ymm_concrete(s12.ymm, 5u8));
    assert(spec_read_ymm_concrete(s14.ymm, 1u8) == spec_read_ymm_concrete(s13.ymm, 1u8));
    assert(spec_read_ymm_concrete(s22.ymm, 0u8) == spec_read_ymm_concrete(s14.ymm, 0u8));
    assert(spec_read_ymm_concrete(s30.ymm, 1u8) == spec_read_ymm_concrete(s22.ymm, 1u8));
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 1u8), k)
            == spec_caddq_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k).wrapping_add(
                spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)))))
        && spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 0u8), k)
            == spec_caddq_i16(spec_barrett_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k).wrapping_sub(
                spec_mont_i16(spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 1u8), k), spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 2u8), k)))))
    ) by {
        lemma_ymm_i16_bin_op(SimdAluOp::Vpaddw, spec_read_ymm_concrete(s7.ymm, 0u8), spec_read_ymm_concrete(s12.ymm, 5u8), k);
        lemma_ymm_i16_bin_op(SimdAluOp::Vpsubw, spec_read_ymm_concrete(s7.ymm, 0u8), spec_read_ymm_concrete(s12.ymm, 5u8), k);
    };
    s30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, s30: SpecConcreteState,
    f_ptr: u64, r12_ptr: u64, iter: nat,
) -> (s40: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 10 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s30.regs.len() == 128 && s30.ymm.len() == 512,
        s30.rip == code_base.wrapping_add(0x0444u64),
        spec_perms_eq(s_entry, s30),
        s30.mem == s0.mem,
        spec_reg64(s30, REG_RCX) == f_ptr,
        spec_reg64(s30, REG_R12) == r12_ptr,
        spec_reg64(s30, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s30, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s30, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s30),
        spec_mem_range_rws(s_entry, f_ptr, 512),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s30, 10) == Some(s40),
        s40.regs.len() == 128 && s40.ymm.len() == 512,
        s40.rip == code_base.wrapping_add(if iter == 7 { 0x0476u64 } else { 0x03c1u64 }),
        spec_perms_eq(s_entry, s40),
        spec_reg64(s40, REG_RCX) == f_ptr,
        spec_reg64(s40, REG_R12) == r12_ptr,
        spec_reg64(s40, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s40, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_reg64(s40, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s30, s40),
        spec_mlkem_const_ymms(s40),
        spec_mem_eq_outside(s0.mem, s40.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
                == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 1u8), k)
            && spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
                == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 0u8), k)
        ),
{
    let ea0 = (f_ptr + (iter * 64) as u64) as u64;
    let ea1 = (ea0 + 32) as u64;
    lemma_ntt_l6_code(code);
    assert(code[0x0444] == 0xc5u8 && code[0x0445] == 0xf5u8 && code[0x0446] == 0x6cu8 && code[0x0447] == 0xf0u8);
    assert(code[0x0448] == 0xc5u8 && code[0x0449] == 0xf5u8 && code[0x044a] == 0x6du8 && code[0x044b] == 0xf8u8);
    assert(code[0x044c] == 0xc5u8 && code[0x044d] == 0xfdu8 && code[0x044e] == 0x70u8 && code[0x044f] == 0xf6u8 && code[0x0450] == 0xd8u8);
    assert(code[0x0451] == 0xc5u8 && code[0x0452] == 0xfdu8 && code[0x0453] == 0x70u8 && code[0x0454] == 0xffu8 && code[0x0455] == 0xd8u8);
    assert(code[0x0456] == 0xc5u8 && code[0x0457] == 0xfeu8 && code[0x0458] == 0x7fu8 && code[0x0459] == 0x34u8 && code[0x045a] == 0x31u8);
    assert(code[0x045b] == 0xc5u8 && code[0x045c] == 0xfeu8 && code[0x045d] == 0x7fu8 && code[0x045e] == 0x7cu8 && code[0x045f] == 0x31u8 && code[0x0460] == 0x20u8);
    assert(0xf5u8 == (0x80u8 | ((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfdu8 == (((if 7u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7du8)) as u8) by (bit_vector);
    assert(0xfeu8 == (((if 6u8 >= 8u8 { 0u8 } else { 0x80u8 }) | 0x7eu8)) as u8) by (bit_vector);
    lemma_mem_range_rws_subrange(s30, f_ptr, 512, ea0, 32);
    lemma_mem_range_rws_subrange(s30, f_ptr, 512, ea1, 32);

    lemma_decode_vex2_bin_rr(code, 0x0444, s30.rip, true, 0x6cu8, SimdAluOp::Vpunpcklqdq, 6u8, 1u8, 0u8);
    let s31 = lemma_step_simd_bin_rr(code, code_base, exts[idx as int], s30, 4usize, SimdAluOp::Vpunpcklqdq, true, 6u8, 1u8, 0u8);
    lemma_exec_one(code, code_base, exts, idx, s30, s31);
    lemma_decode_vex2_bin_rr(code, 0x0448, s31.rip, true, 0x6du8, SimdAluOp::Vpunpckhqdq, 7u8, 1u8, 0u8);
    let s32 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s31, 4usize, SimdAluOp::Vpunpckhqdq, true, 7u8, 1u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s31, s32, 1);
    lemma_decode_vpshufd_rr(code, 0x044c, s32.rip, 6u8, 6u8, 0xd8u8);
    let s33 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 2) as int], s32, 5usize, 6u8, 6u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s32, s33, 2);
    lemma_decode_vpshufd_rr(code, 0x0451, s33.rip, 7u8, 7u8, 0xd8u8);
    let s34 = lemma_step_vpshufd_rr(code, code_base, exts[(idx + 3) as int], s33, 5usize, 7u8, 7u8, 0xd8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s33, s34, 3);
    lemma_decode_vex2_vmovdqu_sib(code, 0x0456, s34.rip, true, 6u8, REG_RCX, REG_RSI, 0i8, false);
    lemma_eval_addr_sib1_disp(s34, REG_RCX, REG_RSI, 0i64, s34.rip.wrapping_add(5u64));
    let s35 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s34, 5usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 0i64, rip_rel: false }, 6u8, ea0);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s34, s35, 4);
    lemma_decode_vex2_vmovdqu_sib(code, 0x045b, s35.rip, true, 7u8, REG_RCX, REG_RSI, 32i8, true);
    lemma_eval_addr_sib1_disp(s35, REG_RCX, REG_RSI, 32i64, s35.rip.wrapping_add(6u64));
    let s36 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 5) as int], s35, 6usize, true, MemAddr { base: Some(REG_RCX), index: Some((REG_RSI, 1u8)), disp: 32i64, rip_rel: false }, 7u8, ea1);
    lemma_exec_snoc(code, code_base, exts, idx, s30, s35, s36, 5);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0461, s36.rip, 0u8, AluOp::Add, REG_RDI, 0x20u8);
    assert(spec_sign_extend(0x20u64, Width::W8, Width::W64) == 0x20u64) by (bit_vector);
    let s37 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s36, 4usize, AluOp::Add, Width::W64, true, REG_RDI, Operand::Imm(0x20u64), 0x20u64, None);
    assert(p64() == 0x1_0000_0000_0000_0000nat);
    assert(spec_reg64(s37, REG_RDI) == ((iter + 1) * 32) as u64);
    assert(spec_reg64(s37, REG_RSI) == (iter * 64) as u64);
    assert(spec_reg64(s37, REG_RCX) == f_ptr);
    assert(spec_reg64(s37, REG_R12) == r12_ptr);
    assert(spec_reg64(s37, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s30, s37)) by { assert(spec_ntt_gprs_eq(s30, s36) && spec_ntt_gprs_eq(s36, s37)); };
    lemma_exec_snoc(code, code_base, exts, idx, s30, s36, s37, 6);
    lemma_decode_alu_ri64_s8(code, 0x0465, s37.rip, 0u8, AluOp::Add, REG_RSI, 0x40u8);
    assert(spec_sign_extend(0x40u64, Width::W8, Width::W64) == 0x40u64) by (bit_vector);
    let s38 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s37, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(0x40u64), 0x40u64, None);
    assert(spec_reg64(s38, REG_RDI) == ((iter + 1) * 32) as u64);
    assert(spec_reg64(s38, REG_RSI) == ((iter + 1) * 64) as u64);
    assert(spec_reg64(s38, REG_RCX) == f_ptr);
    assert(spec_reg64(s38, REG_R12) == r12_ptr);
    assert(spec_reg64(s38, REG_RSP) == spec_reg64(s_entry, REG_RSP));
    assert(spec_ntt_gprs_eq(s30, s38));
    lemma_exec_snoc(code, code_base, exts, idx, s30, s37, s38, 7);
    assert(0x00u8 == (0x0200u32 & 0xffu32) as u8 && 0x02u8 == ((0x0200u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x0200u32) == 0x0200u64 && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0469, s38.rip, REG_RSI, 7u8, 0x0200u32);
    let s39 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 8) as int], s38, 7usize, AluOp::Cmp, Width::W64, true, REG_RSI, Operand::Imm(0x0200u64), 0x0200u64);
    assert(s39.flags.cf == (spec_reg64(s38, REG_RSI) < 0x0200u64)) by {
        reveal(spec_compute_alu);
        let _a = spec_reg64(s38, REG_RSI);
        assert((_a & 0xffff_ffff_ffff_ffffu64) == _a && (0x0200u64 & 0xffff_ffff_ffff_ffffu64) == 0x0200u64) by (bit_vector);
    };
    lemma_exec_snoc(code, code_base, exts, idx, s30, s38, s39, 8);
    assert(0x4bu8 == (0xffff_ff4bu32 & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff4bu32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_ff4bu32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_ff4bu32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0472, 0xffff_ff4bu32);
    lemma_decode_jb_rel32(code, 0x0470, s39.rip, 0xffff_ff4bu32);
    assert(spec_sext_u32_to_u64(0xffff_ff4bu32) == 0xffff_ffff_ffff_ff4bu64) by (bit_vector);
    assert(s39.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_ff4bu64) == code_base.wrapping_add(0x03c1u64));
    let s40 = lemma_step_jb(code, code_base, exts[(idx + 9) as int], s39, 6usize, code_base.wrapping_add(0x03c1u64));
    lemma_exec_snoc(code, code_base, exts, idx, s30, s39, s40, 9);

    assert(spec_mem_eq_outside(s0.mem, s40.mem, ea0, 64)) by {
        assert forall|a: u64| !((ea0 as nat) <= (a as nat) && (a as nat) < (ea0 as nat) + 64)
            implies #[trigger] s40.mem[a] == s0.mem[a] by {
            assert(s40.mem[a] == s36.mem[a] && s36.mem[a] == s35.mem[a] && s35.mem[a] == s30.mem[a]);
        }
    };
    let lo_v = spec_read_ymm_concrete(s30.ymm, 1u8);
    let hi_v = spec_read_ymm_concrete(s30.ymm, 0u8);
    let u0_v = spec_eval_simd_bin(SimdAluOp::Vpunpcklqdq, lo_v, hi_v);
    let u1_v = spec_eval_simd_bin(SimdAluOp::Vpunpckhqdq, lo_v, hi_v);
    let r0_v = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, u0_v, 0xd8u8);
    let r1_v = spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, u1_v, 0xd8u8);
    assert(spec_read_ymm_concrete(s31.ymm, 1u8) == lo_v && spec_read_ymm_concrete(s31.ymm, 0u8) == hi_v);
    assert(spec_read_ymm_concrete(s31.ymm, 6u8) == u0_v);
    assert(spec_read_ymm_concrete(s32.ymm, 7u8) == u1_v && spec_read_ymm_concrete(s32.ymm, 6u8) == u0_v);
    assert(spec_read_ymm_concrete(s33.ymm, 6u8) == r0_v && spec_read_ymm_concrete(s33.ymm, 7u8) == u1_v);
    assert(spec_read_ymm_concrete(s34.ymm, 7u8) == r1_v && spec_read_ymm_concrete(s34.ymm, 6u8) == r0_v);
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 1u8), k)
    by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_ntt_l6_scatter_lane(lo_v, hi_v, k);
        assert(s40.mem == s36.mem);
        if p < 16 {
            lemma_ymm_mem_store_i16(s35.mem, ea0, r0_v, p);
            assert(spec_mem_i16(s35.mem, ea0, p) == spec_mem_i16(s35.mem, f_ptr, (iter * 32) as int + p));
            lemma_mem_i16_eq_outside_ntt(s35.mem, s36.mem, ea1, 32, f_ptr, (iter * 32) as int + p);
        } else {
            lemma_ymm_mem_store_i16(s36.mem, ea1, r1_v, p - 16);
            assert(spec_mem_i16(s36.mem, ea1, p - 16) == spec_mem_i16(s36.mem, f_ptr, (iter * 32) as int + p));
        }
    };
    assert forall|k: int| 0 <= k < 16 implies
        #[trigger] spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            == spec_ymm_i16(spec_read_ymm_concrete(s30.ymm, 0u8), k)
    by {
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        lemma_ntt_l6_scatter_lane(lo_v, hi_v, k);
        assert(s40.mem == s36.mem);
        if p + 2 < 16 {
            lemma_ymm_mem_store_i16(s35.mem, ea0, r0_v, p + 2);
            assert(spec_mem_i16(s35.mem, ea0, p + 2) == spec_mem_i16(s35.mem, f_ptr, (iter * 32) as int + p + 2));
            lemma_mem_i16_eq_outside_ntt(s35.mem, s36.mem, ea1, 32, f_ptr, (iter * 32) as int + p + 2);
        } else {
            lemma_ymm_mem_store_i16(s36.mem, ea1, r1_v, p + 2 - 16);
            assert(spec_mem_i16(s36.mem, ea1, p + 2 - 16) == spec_mem_i16(s36.mem, f_ptr, (iter * 32) as int + p + 2));
        }
    };
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_math_lane(a_i16: i16, b_i16: i16, r_lo_u: u16, r_hi_u: u16, f_in: Seq<u16>, base: int, k: int, iter: nat)
    requires
        iter < 8, f_in.len() == 256,
        forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16,
        base == (iter * 32) as int, 0 <= k < 16,
        ({
            let pq = spec_l6_perm(k / 2);
            let p = pq * 4 + (k % 2);
            let zi = 64 + 8 * (iter as int) + pq;
            -1664 <= a_i16 as int && a_i16 as int <= 1664
            && -1664 <= b_i16 as int && b_i16 as int <= 1664
            && (a_i16 as int) % 3329 == f_in[base + p] as int
            && (b_i16 as int) % 3329 == f_in[base + p + 2] as int
            && (r_lo_u as i16) == spec_caddq_i16(spec_barrett_i16(a_i16.wrapping_add(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi]))))
            && (r_hi_u as i16) == spec_caddq_i16(spec_barrett_i16(a_i16.wrapping_sub(spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi]))))
        }),
    ensures ({
        let p = spec_l6_perm(k / 2) * 4 + (k % 2);
        r_lo_u == spec_ntt_layer_fn(f_in, 2, 64, base + p)
        && r_hi_u == spec_ntt_layer_fn(f_in, 2, 64, base + p + 2)
    }),
{
    let pp = k / 2; let rem = k % 2;
    let pq = spec_l6_perm(pp);
    let p = pq * 4 + rem;
    let zi = 64 + 8 * (iter as int) + pq;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(base + p, 4, 8 * (iter as int) + pq, rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(base + p + 2, 4, 8 * (iter as int) + pq, rem + 2);
    lemma_zetas_mont_prop(zi);
    lemma_ntt_bfly_lane_math(a_i16, b_i16, ZETAS_MONT_HS@[zi], f_in[base + p], f_in[base + p + 2], spec_zeta(zi));
    let m_i = spec_mont_i16(b_i16, ZETAS_MONT_HS@[zi]);
    lemma_caddq_i16_math(spec_barrett_i16(a_i16.wrapping_add(m_i)));
    lemma_caddq_i16_math(spec_barrett_i16(a_i16.wrapping_sub(m_i)));
    assert((r_lo_u as i16) as u16 == r_lo_u && (r_hi_u as i16) as u16 == r_hi_u) by (bit_vector);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_math(mem0: Map<u64, u8>, mem40: Map<u64, u8>, f_ptr: u64, f_in: Seq<u16>, iter: nat)
    requires
        iter < 8,
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(mem0, f_ptr, m) as int
            && spec_mem_i16(mem0, f_ptr, m) as int <= 1664
            && (spec_mem_i16(mem0, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
        forall|k: int| 0 <= k < 16 ==> (
            #[trigger] spec_mem_i16(mem40, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
                == spec_caddq_i16(spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_add(
                    spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2), ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]))))
            && spec_mem_i16(mem40, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
                == spec_caddq_i16(spec_barrett_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_sub(
                    spec_mont_i16(spec_mem_i16(mem0, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2), ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]))))
        ),
    ensures
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            #[trigger] spec_mem_u16(mem40, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m)
        ),
{
    let base = (iter * 32) as int;
    assert forall|m: int| base <= m < base + 32 implies
        #[trigger] spec_mem_u16(mem40, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m)
    by {
        let off = m - base;
        let blk = off / 4;
        let r = off % 4;
        let q = spec_l6_perm(blk);
        let rem = if r < 2 { r } else { r - 2 };
        let k = q * 2 + rem;
        assert(0 <= k < 16 && k / 2 == q && k % 2 == rem && spec_l6_perm(q) == blk);
        let p = blk * 4 + rem;
        assert(spec_l6_perm(k / 2) == blk && k % 2 == rem && base + p == base + spec_l6_perm(k / 2) * 4 + (k % 2));
        let _ = spec_mem_i16(mem40, f_ptr, base + spec_l6_perm(k / 2) * 4 + (k % 2));
        let u0 = spec_mem_u16(mem40, f_ptr, base + p);
        let u1 = spec_mem_u16(mem40, f_ptr, base + p + 2);
        assert((u0 as i16) == spec_mem_i16(mem40, f_ptr, base + p) && (u1 as i16) == spec_mem_i16(mem40, f_ptr, base + p + 2));
        lemma_ntt_l6_math_lane(spec_mem_i16(mem0, f_ptr, base + p), spec_mem_i16(mem0, f_ptr, base + p + 2), u0, u1, f_in, base, k, iter);
    };
}

/// Single Layer-6 iteration (`40` steps, `0x03c1` -> `0x03c1` or `0x0476`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_iter_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r12_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s40: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x03c1u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R12) == r12_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r12_ptr, k) == ZETAS_NTT_L6_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
            && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s40),
        s40.regs.len() == 128 && s40.ymm.len() == 512,
        s40.rip == code_base.wrapping_add(if iter == 7 { 0x0476u64 } else { 0x03c1u64 }),
        spec_perms_eq(s_entry, s40),
        spec_reg64(s40, REG_RCX) == f_ptr,
        spec_reg64(s40, REG_R12) == r12_ptr,
        spec_reg64(s40, REG_RSI) == ((iter + 1) * 64) as u64,
        spec_reg64(s40, REG_RDI) == ((iter + 1) * 32) as u64,
        spec_reg64(s40, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s40),
        spec_mlkem_const_ymms(s40),
        spec_mem_eq_outside(s_entry.mem, s40.mem, f_ptr, 512),
        spec_mem_eq_outside(s0.mem, s40.mem, (f_ptr + (iter * 64) as u64) as u64, 64),
        forall|m: int| (iter * 32) as int <= m < ((iter + 1) * 32) as int ==> (
            #[trigger] spec_mem_u16(s40.mem, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m)
        ),
{
    let s7 = lemma_ntt_l6_p1(code, code_base, exts, idx, s_entry, s0, f_ptr, r12_ptr, iter);
    let s30 = lemma_ntt_l6_mid(code, code_base, exts, idx + 7, s_entry, s7, f_ptr, r12_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s30, 7, 23);
    let s40 = lemma_ntt_l6_p2(code, code_base, exts, idx + 30, s_entry, s0, s30, f_ptr, r12_ptr, iter);
    lemma_exec_seq(code, code_base, exts, idx, s0, s30, s40, 30, 10);
    assert(s7.mem == s0.mem && s30.mem == s0.mem);
    assert forall|k: int| 0 <= k < 16 implies (
        #[trigger] spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2))
            == spec_caddq_i16(spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_add(
                spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2), ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]))))
        && spec_mem_i16(s40.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2)
            == spec_caddq_i16(spec_barrett_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2)).wrapping_sub(
                spec_mont_i16(spec_mem_i16(s0.mem, f_ptr, (iter * 32) as int + spec_l6_perm(k / 2) * 4 + (k % 2) + 2), ZETAS_MONT_HS@[64 + 8 * (iter as int) + spec_l6_perm(k / 2)]))))
    ) by {
        let _ = spec_ymm_i16(spec_read_ymm_concrete(s7.ymm, 0u8), k);
    };
    lemma_ntt_l6_math(s0.mem, s40.mem, f_ptr, f_in, iter);
    assert(spec_mem_eq_outside(s_entry.mem, s40.mem, f_ptr, 512)) by {
        lemma_mem_eq_outside_trans_ntt(s_entry.mem, s0.mem, s40.mem, f_ptr, 512);
    };
    s40
}

/// Layer 6 (`len=2`, `i=64..128`, `8 * 40 = 320` steps after `xor rsi; xor rdi`, `0x03c1..0x0476`):
/// outputs canonical `[0, 3328]` coefficients via `caddq(barrett(...))`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_ntt_l6_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s_entry: SpecConcreteState, s0: SpecConcreteState, f_ptr: u64, r12_ptr: u64, f_in: Seq<u16>, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        iter < 8,
        idx + (8 - iter) * 40 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x03c1u64),
        spec_perms_eq(s_entry, s0),
        spec_reg64(s0, REG_RCX) == f_ptr,
        spec_reg64(s0, REG_R12) == r12_ptr,
        spec_reg64(s0, REG_RSI) == (iter * 64) as u64,
        spec_reg64(s0, REG_RDI) == (iter * 32) as u64,
        spec_reg64(s0, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_mlkem_const_ymms(s0),
        spec_mem_range_rws(s_entry, f_ptr, 512),
        spec_mem_range_readable(s_entry, r12_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s_entry.mem, r12_ptr, k) == ZETAS_NTT_L6_HS@[k],
        spec_mem_eq_outside(s_entry.mem, s0.mem, f_ptr, 512),
        f_in.len() == 256 && (forall|m: int| 0 <= m < 256 ==> f_in[m] < 3329u16),
        forall|m: int| 0 <= m < (iter * 32) as int ==> #[trigger] spec_mem_u16(s0.mem, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m),
        forall|m: int| (iter * 32) as int <= m < 256 ==> (
            -1664 <= #[trigger] spec_mem_i16(s0.mem, f_ptr, m) as int
            && spec_mem_i16(s0.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s0.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((8 - iter) * 40) as nat) == Some(s_out),
        s_out.regs.len() == 128 && s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0476u64),
        spec_perms_eq(s_entry, s_out),
        spec_reg64(s_out, REG_RCX) == f_ptr,
        spec_reg64(s_out, REG_RSP) == spec_reg64(s_entry, REG_RSP),
        spec_ntt_gprs_eq(s0, s_out),
        spec_mlkem_const_ymms(s_out),
        spec_mem_eq_outside(s_entry.mem, s_out.mem, f_ptr, 512),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_out.mem, f_ptr, m) == spec_ntt_blocks(f_in, 2, 64, 0).0[m],
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_out.mem, f_ptr, m) < 3329u16,
    decreases 8 - iter,
{
    let s40 = lemma_ntt_l6_iter_step(code, code_base, exts, idx, s_entry, s0, f_ptr, r12_ptr, f_in, iter);
    if iter == 7 {
        lemma_ntt_blocks_pointwise(f_in, f_in, 2, 64, 64, 0);
        lemma_ntt_layer_spec_canon(f_in, 2, 64);
        let f_res = spec_ntt_blocks(f_in, 2, 64, 0).0;
        assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_u16(s40.mem, f_ptr, m) == spec_ntt_blocks(f_in, 2, 64, 0).0[m] by {
            assert(f_res[m] == spec_ntt_layer_fn(f_in, 2, 64, m));
            if m < 224 {
                lemma_mem_i16_eq_outside_ntt(s0.mem, s40.mem, (f_ptr + 448) as u64, 64, f_ptr, m);
                assert(spec_mem_u16(s40.mem, f_ptr, m) == spec_mem_u16(s0.mem, f_ptr, m));
            }
            assert(spec_mem_u16(s40.mem, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m));
        };
        assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_u16(s40.mem, f_ptr, m) < 3329u16 by {
            assert(spec_mem_u16(s40.mem, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m));
        };
        s40
    } else {
        let next_iter: nat = iter + 1;
        assert forall|m: int| 0 <= m < (next_iter * 32) as int
            implies #[trigger] spec_mem_u16(s40.mem, f_ptr, m) == spec_ntt_layer_fn(f_in, 2, 64, m) by {
            if m < (iter * 32) as int {
                lemma_mem_i16_eq_outside_ntt(s0.mem, s40.mem, (f_ptr + (iter * 64) as u64) as u64, 64, f_ptr, m);
                assert(spec_mem_u16(s40.mem, f_ptr, m) == spec_mem_u16(s0.mem, f_ptr, m));
            }
        };
        assert forall|m: int| (next_iter * 32) as int <= m < 256 implies (
            -1664 <= #[trigger] spec_mem_i16(s40.mem, f_ptr, m) as int
            && spec_mem_i16(s40.mem, f_ptr, m) as int <= 1664
            && (spec_mem_i16(s40.mem, f_ptr, m) as int) % 3329 == f_in[m] as int
        ) by {
            lemma_mem_i16_eq_outside_ntt(s0.mem, s40.mem, (f_ptr + (iter * 64) as u64) as u64, 64, f_ptr, m);
            assert(spec_mem_i16(s40.mem, f_ptr, m) == spec_mem_i16(s0.mem, f_ptr, m));
        };
        let s_end = lemma_ntt_l6_loop(code, code_base, exts, idx + 40, s_entry, s40, f_ptr, r12_ptr, f_in, next_iter);
        lemma_exec_seq(code, code_base, exts, idx, s0, s40, s_end, 40, ((7 - iter) * 40) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_push_one(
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
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        code.len() == 1249,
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
        spec_ntt_gprs_eq(s, s_next),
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

#[verifier::spinoff_prover]
proof fn lemma_ntt_prologue_pushes(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s5: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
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
        spec_ntt_gprs_eq(s0, s5),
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
    lemma_ntt_thm_code(code);
    lemma_decode_push_r64(code, 0x0000, s0.rip, REG_RBX);
    lemma_mem_range_writable_subrange(s0, rsp_save, 200, (rsp0 - 8) as u64, 8);
    let s1 = lemma_ntt_push_one(code, code_base, exts, 0, s0, 1usize, REG_RBX);
    lemma_decode_push_r64(code, 0x0001, s1.rip, REG_RDI);
    lemma_mem_range_writable_subrange(s1, rsp_save, 200, (rsp0 - 16) as u64, 8);
    let s2 = lemma_ntt_push_one(code, code_base, exts, 1, s1, 1usize, REG_RDI);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, s2, 1, 1);
    lemma_decode_push_r64(code, 0x0002, s2.rip, REG_RSI);
    lemma_mem_range_writable_subrange(s2, rsp_save, 200, (rsp0 - 24) as u64, 8);
    let s3 = lemma_ntt_push_one(code, code_base, exts, 2, s2, 1usize, REG_RSI);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s3, 2, 1);
    lemma_decode_push_r64(code, 0x0003, s3.rip, REG_R12);
    lemma_mem_range_writable_subrange(s3, rsp_save, 200, (rsp0 - 32) as u64, 8);
    let s4 = lemma_ntt_push_one(code, code_base, exts, 3, s3, 2usize, REG_R12);
    lemma_exec_seq(code, code_base, exts, 0, s0, s3, s4, 3, 1);
    lemma_decode_push_r64(code, 0x0005, s4.rip, REG_R13);
    lemma_mem_range_writable_subrange(s4, rsp_save, 200, (rsp0 - 40) as u64, 8);
    let s5 = lemma_ntt_push_one(code, code_base, exts, 4, s4, 2usize, REG_R13);
    lemma_exec_seq(code, code_base, exts, 0, s0, s4, s5, 4, 1);
    s5
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_prologue_push(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s7: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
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
    lemma_ntt_thm_code(code);
    let s5 = lemma_ntt_prologue_pushes(code, code_base, exts, s0, ret_addr);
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
    lemma_eval_addr_base_disp_ntt(s6, REG_RSP, 240i64, s6.rip.wrapping_add(8u64));
    let s7 = lemma_step_mov_rm64(code, code_base, exts[6], s6, 8usize, REG_R12, MemAddr { base: Some(REG_RSP), index: None, disp: 240i64, rip_rel: false }, (rsp0 + 40) as u64);
    assert(spec_reg64(s7, REG_R12) == r12_ptr) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s6.mem[((rsp0 + 40) + k) as u64] == s0.mem[((rsp0 + 40) + k) as u64] by {};
    };
    lemma_exec_snoc(code, code_base, exts, 0, s0, s6, s7, 6);
    assert(s7.mem == s5.mem);
    s7
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_prologue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s29: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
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
        spec_reg64(s29, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s29, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s29, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s29, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mlkem_const_ymms(s29),
        spec_mem_eq_outside(s0.mem, s29.mem, spec_reg64(s0, REG_RSP).wrapping_sub(200u64), 200),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s29.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s29.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    lemma_ntt_thm_code(code);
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
    let s7 = lemma_ntt_prologue_push(code, code_base, exts, s0, ret_addr);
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

#[verifier::spinoff_prover]
proof fn lemma_ntt_epilogue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, s_l6: SpecConcreteState, ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == spec_ntt_code(),
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        idx + 24 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s_l6.regs.len() == 128 && s_l6.ymm.len() == 512,
        s_l6.rip == code_base.wrapping_add(0x0476u64),
        (spec_reg64(s0, REG_RSP) as nat) >= 200,
        (spec_reg64(s0, REG_RSP) as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_reg64(s_l6, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(200u64),
        spec_reg64(s_l6, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_l6, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s_l6, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_l6, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RSP).wrapping_sub(200u64), 200),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 8),
        spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_perms_eq(s0, s_l6),
        spec_read_u64_mem(s_l6.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_l6.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_l6.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_l6.mem, (spec_reg64(s0, REG_RSP) - 32) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_l6.mem, (spec_reg64(s0, REG_RSP) - 40) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_l6.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_l6.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(200u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s_l6, 24) == Some(s_end),
        s_end.rip == ret_addr,
        s_end.mem == s_l6.mem,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(200u64);
    lemma_ntt_thm_code(code);
    assert(code.subrange(0x0476, 0x04d2) =~= seq![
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
    lemma_mem_range_readable_subrange(s_l6, rsp_save, 200, rsp_save, 160);
    let s_rest = lemma_restore_scrub_vzeroupper(code, code_base, exts, idx, s_l6, 0x0476, s0);
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x04d2, s_rest.rip, REG_RSP, 0u8, 0x00a0u32);
    let s_e0 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 17) as int], s_rest, 7usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_rest, s_e0, 17);
    lemma_decode_pop_r64(code, 0x04d9, s_e0.rip, REG_R13);
    lemma_mem_range_readable_subrange(s_e0, rsp_save, 200, (rsp0 - 40) as u64, 8);
    let s_e1 = lemma_step_pop_reg(code, code_base, exts[(idx + 18) as int], s_e0, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e0, s_e1, 18);
    lemma_decode_pop_r64(code, 0x04db, s_e1.rip, REG_R12);
    lemma_mem_range_readable_subrange(s_e1, rsp_save, 200, (rsp0 - 32) as u64, 8);
    let s_e2 = lemma_step_pop_reg(code, code_base, exts[(idx + 19) as int], s_e1, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e1, s_e2, 19);
    lemma_decode_pop_r64(code, 0x04dd, s_e2.rip, REG_RSI);
    lemma_mem_range_readable_subrange(s_e2, rsp_save, 200, (rsp0 - 24) as u64, 8);
    let s_e3 = lemma_step_pop_reg(code, code_base, exts[(idx + 20) as int], s_e2, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e2, s_e3, 20);
    lemma_decode_pop_r64(code, 0x04de, s_e3.rip, REG_RDI);
    lemma_mem_range_readable_subrange(s_e3, rsp_save, 200, (rsp0 - 16) as u64, 8);
    let s_e4 = lemma_step_pop_reg(code, code_base, exts[(idx + 21) as int], s_e3, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e3, s_e4, 21);
    lemma_decode_pop_r64(code, 0x04df, s_e4.rip, REG_RBX);
    lemma_mem_range_readable_subrange(s_e4, rsp_save, 200, (rsp0 - 8) as u64, 8);
    let s_e5 = lemma_step_pop_reg(code, code_base, exts[(idx + 22) as int], s_e4, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e4, s_e5, 22);
    lemma_decode_ret(code, 0x04e0, s_e5.rip);
    let s_end = lemma_step_ret(code, code_base, exts[(idx + 23) as int], s_e5, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s_l6, s_e5, s_end, 23);
    s_end
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_run_l0_l3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s29: SpecConcreteState,
    f_ptr: u64, z_ptr: u64, r8_ptr: u64, r9_ptr: u64, r12_ptr: u64, rsp_save: u64, f0: Seq<u16>,
) -> (s_l3: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        exts.len() >= 882,
        s29.regs.len() == 128 && s29.ymm.len() == 512,
        s29.rip == code_base.wrapping_add(0x008fu64),
        spec_perms_eq(s0, s29),
        spec_reg64(s29, REG_RCX) == f_ptr,
        spec_reg64(s29, REG_RDX) == z_ptr,
        spec_reg64(s29, REG_R8) == r8_ptr,
        spec_reg64(s29, REG_R9) == r9_ptr,
        spec_reg64(s29, REG_R12) == r12_ptr,
        spec_reg64(s29, REG_RSP) == rsp_save,
        spec_reg64(s29, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s29, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s29, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s29, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mlkem_const_ymms(s29),
        spec_mem_range_rws(s0, f_ptr, 512),
        spec_mem_range_readable(s0, z_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, rsp_save, 200),
        spec_ranges_disjoint(z_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(f_ptr, 512, z_ptr, 256),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp_save, 200),
        spec_poly_canon(f0),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_i16(s0.mem, f_ptr, m) == f0[m] as i16,
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, z_ptr, k) == ZETAS_MONT_HS@[k],
    ensures
        spec_exec_n_from(code, code_base, exts, 29, s29, 853) == Some(s_l3),
        s_l3.regs.len() == 128 && s_l3.ymm.len() == 512,
        s_l3.rip == code_base.wrapping_add(0x0299u64),
        spec_perms_eq(s0, s_l3),
        spec_reg64(s_l3, REG_RCX) == f_ptr,
        spec_reg64(s_l3, REG_RDX) == z_ptr,
        spec_reg64(s_l3, REG_R8) == r8_ptr,
        spec_reg64(s_l3, REG_R9) == r9_ptr,
        spec_reg64(s_l3, REG_R12) == r12_ptr,
        spec_reg64(s_l3, REG_RSP) == rsp_save,
        spec_reg64(s_l3, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_l3, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s_l3, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_l3, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mlkem_const_ymms(s_l3),
        spec_mem_eq_outside(s29.mem, s_l3.mem, f_ptr, 512),
        spec_ntt_repr(
            s_l3.mem, f_ptr,
            spec_ntt_blocks(spec_ntt_blocks(spec_ntt_blocks(spec_ntt_blocks(f0, 128, 1, 0).0, 64, 2, 0).0, 32, 4, 0).0, 16, 8, 0).0,
            -1664, 1664,
        ),
{
    lemma_ntt_thm_code(code);
    assert forall|m: int| 0 <= m < 256 implies #[trigger] spec_mem_i16(s29.mem, f_ptr, m) == f0[m] as i16 by {
        lemma_mem_i16_eq_outside_ntt(s0.mem, s29.mem, rsp_save, 200, f_ptr, m);
    };
    lemma_mem_i16_table_eq_outside_ntt(s0.mem, s29.mem, rsp_save, 200, z_ptr, ZETAS_MONT_HS@);

    // Layer 0 (194 steps -> 223)
    assert(code[0x008f] == 0xc4u8 && code[0x0090] == 0xe2u8 && code[0x0091] == 0x7du8 && code[0x0092] == 0x79u8 && code[0x0093] == 0x52u8 && code[0x0094] == 0x02u8);
    lemma_decode_vpbroadcastw_mem_base_disp8(code, 0x008f, s29.rip, 2u8, REG_RDX, 2i8);
    lemma_eval_addr_base_disp_ntt(s29, REG_RDX, 2i64, s29.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s29, z_ptr, 256, (z_ptr + 2) as u64, 2);
    let s30 = lemma_step_vpbroadcastw_mem(code, code_base, exts[29], s29, 6usize, 2u8, MemAddr { base: Some(REG_RDX), index: None, disp: 2i64, rip_rel: false }, (z_ptr + 2) as u64);
    lemma_exec_one(code, code_base, exts, 29, s29, s30);
    lemma_decode_alu_rr64(code, 0x0095, s30.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s31 = lemma_step_alu_reg_dst(code, code_base, exts[30], s30, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s30, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s30, s31, 1);
    assert(s31.mem == s29.mem);
    assert(s31.ymm == s30.ymm);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] spec_ymm_i16(spec_read_ymm_concrete(s31.ymm, 2u8), k) == ZETAS_MONT_HS@[1] by {
        assert(spec_mem_i16(s29.mem, z_ptr, 1) == ZETAS_MONT_HS@[1]);
    };
    assert(spec_ntt_l0_inv(code_base, s31, s31, f_ptr, z_ptr, f0, 0)) by {
        assert(spec_reg64(s31, REG_RSI) == 0u64);
        assert forall|m: int| (0 <= m < 128 || 128 <= m < 256) implies #[trigger] spec_mem_i16(s31.mem, f_ptr, m) == f0[m] as i16 by {
            assert(spec_mem_i16(s29.mem, f_ptr, m) == f0[m] as i16);
        };
    };
    let s_l0 = lemma_ntt_l0_loop(code, code_base, exts, 31, s31, s31, f_ptr, z_ptr, f0, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s31, s_l0, 2, 192);
    let f1 = spec_ntt_blocks(f0, 128, 1, 0).0;

    // Layer 1 (209 steps -> 432)
    lemma_decode_alu_rr64(code, 0x0107, s_l0.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l1i = lemma_step_alu_reg_dst(code, code_base, exts[223], s_l0, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l0, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l0, s_l1i, 194);
    assert(s_l1i.mem == s_l0.mem);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l1i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l1 = lemma_ntt_l1_outer(code, code_base, exts, 224, s_l1i, s_l1i, f_ptr, z_ptr, f1, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l1i, s_l1, 195, 208);
    let f2 = spec_ntt_blocks(f1, 64, 2, 0).0;

    // Layer 2 (225 steps -> 657)
    lemma_decode_alu_rr64(code, 0x019a, s_l1.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l2i = lemma_step_alu_reg_dst(code, code_base, exts[432], s_l1, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l1, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l1, s_l2i, 403);
    assert(s_l2i.mem == s_l1.mem);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l1i.mem, s_l2i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l2i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l2 = lemma_ntt_l2_outer(code, code_base, exts, 433, s_l2i, s_l2i, f_ptr, z_ptr, f2, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l2i, s_l2, 404, 224);
    let f3 = spec_ntt_blocks(f2, 32, 4, 0).0;

    // Layer 3 (225 steps -> 882)
    lemma_decode_alu_rr64(code, 0x0224, s_l2.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l3i = lemma_step_alu_reg_dst(code, code_base, exts[657], s_l2, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l2, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 29, s29, s_l2, s_l3i, 628);
    assert(s_l3i.mem == s_l2.mem);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l2i.mem, s_l3i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l3i.mem, f_ptr, 512, z_ptr, ZETAS_MONT_HS@);
    let s_l3 = lemma_ntt_l3_loop(code, code_base, exts, 658, s_l3i, s_l3i, f_ptr, z_ptr, f3, 0);
    lemma_exec_seq(code, code_base, exts, 29, s29, s_l3i, s_l3, 629, 224);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l3i.mem, s_l3.mem, f_ptr, 512);
    s_l3
}

#[verifier::spinoff_prover]
proof fn lemma_ntt_run_l4_l6(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s29: SpecConcreteState, s_l3: SpecConcreteState,
    f_ptr: u64, r8_ptr: u64, r9_ptr: u64, r12_ptr: u64, rsp_save: u64, f4: Seq<u16>,
) -> (s_l6: SpecConcreteState)
    requires
        code == spec_ntt_code(), (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        exts.len() >= 1688,
        s_l3.regs.len() == 128 && s_l3.ymm.len() == 512,
        s_l3.rip == code_base.wrapping_add(0x0299u64),
        spec_perms_eq(s0, s_l3),
        spec_reg64(s_l3, REG_RCX) == f_ptr,
        spec_reg64(s_l3, REG_R8) == r8_ptr,
        spec_reg64(s_l3, REG_R9) == r9_ptr,
        spec_reg64(s_l3, REG_R12) == r12_ptr,
        spec_reg64(s_l3, REG_RSP) == rsp_save,
        spec_reg64(s_l3, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_l3, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s_l3, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_l3, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mlkem_const_ymms(s_l3),
        spec_mem_range_rws(s0, f_ptr, 512),
        spec_mem_range_readable(s0, r8_ptr, 256),
        spec_mem_range_readable(s0, r9_ptr, 256),
        spec_mem_range_readable(s0, r12_ptr, 256),
        spec_ranges_disjoint(r8_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(r9_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(r12_ptr, 256, rsp_save, 200),
        spec_ranges_disjoint(f_ptr, 512, r8_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r9_ptr, 256),
        spec_ranges_disjoint(f_ptr, 512, r12_ptr, 256),
        spec_mem_eq_outside(s0.mem, s29.mem, rsp_save, 200),
        spec_mem_eq_outside(s29.mem, s_l3.mem, f_ptr, 512),
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r8_ptr, k) == ZETAS_NTT_L4_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r9_ptr, k) == ZETAS_NTT_L5_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, r12_ptr, k) == ZETAS_NTT_L6_HS@[k],
        spec_ntt_repr(s_l3.mem, f_ptr, f4, -1664, 1664),
    ensures
        spec_exec_n_from(code, code_base, exts, 882, s_l3, 806) == Some(s_l6),
        s_l6.regs.len() == 128 && s_l6.ymm.len() == 512,
        s_l6.rip == code_base.wrapping_add(0x0476u64),
        spec_perms_eq(s0, s_l6),
        spec_reg64(s_l6, REG_RCX) == f_ptr,
        spec_reg64(s_l6, REG_RSP) == rsp_save,
        spec_reg64(s_l6, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_l6, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s_l6, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_l6, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mlkem_const_ymms(s_l6),
        spec_mem_eq_outside(s29.mem, s_l6.mem, f_ptr, 512),
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_l6.mem, f_ptr, m)
            == spec_ntt_blocks(spec_ntt_blocks(spec_ntt_blocks(f4, 8, 16, 0).0, 4, 32, 0).0, 2, 64, 0).0[m],
        forall|m: int| 0 <= m < 256 ==> #[trigger] spec_mem_u16(s_l6.mem, f_ptr, m) < 3329u16,
{
    lemma_ntt_thm_code(code);
    // Layer 4 (242 steps -> 1124)
    lemma_decode_alu_rr64(code, 0x0299, s_l3.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l4a = lemma_step_alu_reg_dst(code, code_base, exts[882], s_l3, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l3, REG_RSI), None);
    lemma_exec_one(code, code_base, exts, 882, s_l3, s_l4a);
    lemma_decode_alu_rr64(code, 0x029c, s_l4a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l4i = lemma_step_alu_reg_dst(code, code_base, exts[883], s_l4a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l4a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 882, s_l3, s_l4a, s_l4i, 1);
    assert(s_l4i.mem == s_l3.mem);
    lemma_mem_i16_table_eq_outside_ntt(s0.mem, s29.mem, rsp_save, 200, r8_ptr, ZETAS_NTT_L4_HS@);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l4i.mem, f_ptr, 512, r8_ptr, ZETAS_NTT_L4_HS@);
    let s_l4 = lemma_ntt_l4_loop(code, code_base, exts, 884, s_l4i, s_l4i, f_ptr, r8_ptr, f4, 0);
    lemma_exec_seq(code, code_base, exts, 882, s_l3, s_l4i, s_l4, 2, 240);
    let f5 = spec_ntt_blocks(f4, 8, 16, 0).0;

    // Layer 5 (242 steps -> 1366)
    lemma_decode_alu_rr64(code, 0x032e, s_l4.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l5a = lemma_step_alu_reg_dst(code, code_base, exts[1124], s_l4, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l4, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 882, s_l3, s_l4, s_l5a, 242);
    lemma_decode_alu_rr64(code, 0x0331, s_l5a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l5i = lemma_step_alu_reg_dst(code, code_base, exts[1125], s_l5a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l5a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 882, s_l3, s_l5a, s_l5i, 243);
    assert(s_l5i.mem == s_l4.mem);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l4i.mem, s_l5i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside_ntt(s0.mem, s29.mem, rsp_save, 200, r9_ptr, ZETAS_NTT_L5_HS@);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l5i.mem, f_ptr, 512, r9_ptr, ZETAS_NTT_L5_HS@);
    let s_l5 = lemma_ntt_l5_loop(code, code_base, exts, 1126, s_l5i, s_l5i, f_ptr, r9_ptr, f5, 0);
    lemma_exec_seq(code, code_base, exts, 882, s_l3, s_l5i, s_l5, 244, 240);
    let f6 = spec_ntt_blocks(f5, 4, 32, 0).0;

    // Layer 6 (322 steps -> 1688)
    lemma_decode_alu_rr64(code, 0x03bb, s_l5.rip, 0x31u8, AluOp::Xor, REG_RSI, REG_RSI);
    let s_l6a = lemma_step_alu_reg_dst(code, code_base, exts[1366], s_l5, 3usize, AluOp::Xor, Width::W64, true, REG_RSI, Operand::Reg(REG_RSI), spec_reg64(s_l5, REG_RSI), None);
    lemma_exec_snoc(code, code_base, exts, 882, s_l3, s_l5, s_l6a, 484);
    lemma_decode_alu_rr64(code, 0x03be, s_l6a.rip, 0x31u8, AluOp::Xor, REG_RDI, REG_RDI);
    let s_l6i = lemma_step_alu_reg_dst(code, code_base, exts[1367], s_l6a, 3usize, AluOp::Xor, Width::W64, true, REG_RDI, Operand::Reg(REG_RDI), spec_reg64(s_l6a, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 882, s_l3, s_l6a, s_l6i, 485);
    assert(s_l6i.mem == s_l5.mem);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l5i.mem, s_l6i.mem, f_ptr, 512);
    lemma_mem_i16_table_eq_outside_ntt(s0.mem, s29.mem, rsp_save, 200, r12_ptr, ZETAS_NTT_L6_HS@);
    lemma_mem_i16_table_eq_outside_ntt(s29.mem, s_l6i.mem, f_ptr, 512, r12_ptr, ZETAS_NTT_L6_HS@);
    let s_l6 = lemma_ntt_l6_loop(code, code_base, exts, 1368, s_l6i, s_l6i, f_ptr, r12_ptr, f6, 0);
    lemma_exec_seq(code, code_base, exts, 882, s_l3, s_l6i, s_l6, 486, 320);
    lemma_mem_eq_outside_trans_ntt(s29.mem, s_l6i.mem, s_l6.mem, f_ptr, 512);
    s_l6
}

/// Top-level functional equivalence theorem for `uws_mlkem_ntt_avx2`:
/// executes the exact linked `1,249`-byte machine code (`1,712` steps) over `uws-x86-ct`.
#[verifier::spinoff_prover]
pub proof fn theorem_uws_mlkem_ntt_avx2_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_MLKEM_NTT_AVX2_BYTES@,
        (code_base as nat) + 1249 <= (u64::MAX as nat) + 1,
        exts.len() >= 1712,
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
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_R8), k) == ZETAS_NTT_L4_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_reg64(s0, REG_R9), k) == ZETAS_NTT_L5_HS@[k],
        forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mem_i16(s0.mem, spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40) as u64), k) == ZETAS_NTT_L6_HS@[k],
    ensures
        spec_exec_n(code, code_base, exts, s0, 1712) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
        spec_read_poly_u16(s_end.mem, spec_reg64(s0, REG_RCX))
            == spec_ntt(spec_read_poly_u16(s0.mem, spec_reg64(s0, REG_RCX))),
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
    assert(code == spec_ntt_code()) by { reveal(spec_ntt_code); };
    lemma_ntt_thm_code(code);

    let s29 = lemma_ntt_prologue(code, code_base, exts, s0, ret_addr);
    let s_l3 = lemma_ntt_run_l0_l3(code, code_base, exts, s0, s29, f_ptr, z_ptr, r8_ptr, r9_ptr, r12_ptr, rsp_save, f0);
    lemma_exec_seq(code, code_base, exts, 0, s0, s29, s_l3, 29, 853);
    let f1 = spec_ntt_blocks(f0, 128, 1, 0).0;
    let f2 = spec_ntt_blocks(f1, 64, 2, 0).0;
    let f3 = spec_ntt_blocks(f2, 32, 4, 0).0;
    let f4 = spec_ntt_blocks(f3, 16, 8, 0).0;
    let s_l6 = lemma_ntt_run_l4_l6(code, code_base, exts, s0, s29, s_l3, f_ptr, r8_ptr, r9_ptr, r12_ptr, rsp_save, f4);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_l3, s_l6, 882, 806);
    let f5 = spec_ntt_blocks(f4, 8, 16, 0).0;
    let f6 = spec_ntt_blocks(f5, 4, 32, 0).0;

    // Epilogue (24 steps -> 1712)
    lemma_ntt_restore_saved_mem(s0, s29, s_l6, rsp0, f_ptr);
    let s_end = lemma_ntt_epilogue(code, code_base, exts, 1688, s0, s_l6, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_l6, s_end, 1688, 24);

    lemma_ntt_blocks_pointwise(f0, f0, 128, 1, 1, 0);
    lemma_ntt_blocks_pointwise(f1, f1, 64, 2, 2, 0);
    lemma_ntt_blocks_pointwise(f2, f2, 32, 4, 4, 0);
    lemma_ntt_blocks_pointwise(f3, f3, 16, 8, 8, 0);
    lemma_ntt_blocks_pointwise(f4, f4, 8, 16, 16, 0);
    lemma_ntt_blocks_pointwise(f5, f5, 4, 32, 32, 0);
    lemma_ntt_blocks_pointwise(f6, f6, 2, 64, 64, 0);
    assert(spec_ntt_layers(f0, 128, 1) == spec_ntt_layers(f1, 64, 2));
    assert(spec_ntt_layers(f1, 64, 2) == spec_ntt_layers(f2, 32, 4));
    assert(spec_ntt_layers(f2, 32, 4) == spec_ntt_layers(f3, 16, 8));
    assert(spec_ntt_layers(f3, 16, 8) == spec_ntt_layers(f4, 8, 16));
    assert(spec_ntt_layers(f4, 8, 16) == spec_ntt_layers(f5, 4, 32));
    assert(spec_ntt_layers(f5, 4, 32) == spec_ntt_layers(f6, 2, 64));
    assert(spec_ntt_layers(f6, 2, 64) == spec_ntt_layers(spec_ntt_blocks(f6, 2, 64, 0).0, 1, 128));
    assert(spec_ntt_layers(f0, 128, 1) == spec_ntt_blocks(f6, 2, 64, 0).0);
    assert(spec_read_poly_u16(s_end.mem, f_ptr) =~= spec_ntt(f0));
    s_end
}

} // verus!
