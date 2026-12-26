//! P-256 scalar multiplication, affine projection, and curve membership checks.

use vstd::prelude::*;

use super::arith32::*;
use super::arith64::*;
use super::curve::*;
use super::group_law::*;
use super::inv::*;
#[cfg(verus_only)]
use super::number_theory::*;
use super::precomp::*;
#[cfg(verus_only)]
use crate::math::*;

verus! {

#[inline(always)]
fn project_mont64_to_affine(acc: &P256Point64) -> (res: (U256, U256))
    ensures
        spec_u256_val(&res.0) < spec_p256_p(),
        spec_u256_val(&res.1) < spec_p256_p(),
        (spec_u256_val(&res.0), spec_u256_val(&res.1))
            == spec_affine_coords(spec_mont64_to_affine(acc)),
        spec_on_p256_mont64(acc) ==> (
            spec_affine_wf(spec_mont64_to_affine(acc))
            && ((spec_u256_val(&res.0) == 0 && spec_u256_val(&res.1) == 0)
                <==> (spec_mont64_to_affine(acc) == P256Affine::Infinity))
            && (spec_mont64_to_affine(acc) != P256Affine::Infinity
                ==> spec_on_p256_affine(spec_u256_val(&res.0), spec_u256_val(&res.1)))
        ),
{
    let z_inv_m = p256_fp_inv_mont64(&acc.z);
    let z_inv2_m = p256_fp_mont_mul64(&z_inv_m, &z_inv_m);
    let z_inv3_m = p256_fp_mont_mul64(&z_inv2_m, &z_inv_m);
    let ax_m = p256_fp_mont_mul64(&acc.x, &z_inv2_m);
    let ay_m = p256_fp_mont_mul64(&acc.y, &z_inv3_m);
    let ax64 = p256_fp_from_mont64(&ax_m);
    let ay64 = p256_fp_from_mont64(&ay_m);
    let res = (u64x4_to_u256(&ax64), u64x4_to_u256(&ay64));
    proof {
        lemma_p256_constants64_facts();
        let p = spec_p256_p();
        let (x, y, z) = spec_mont64_to_jac_vals(acc);
        let zi = spec_fp_inv(z);
        lemma_fp_mont_hom_mul(
            spec_u64x4_val(&z_inv_m),
            spec_u64x4_val(&z_inv_m),
            spec_u64x4_val(&z_inv2_m),
        );
        lemma_fp_mont_hom_mul(
            spec_u64x4_val(&z_inv2_m),
            spec_u64x4_val(&z_inv_m),
            spec_u64x4_val(&z_inv3_m),
        );
        lemma_fp_mont_hom_mul(
            spec_u64x4_val(&acc.x),
            spec_u64x4_val(&z_inv2_m),
            spec_u64x4_val(&ax_m),
        );
        lemma_fp_mont_hom_mul(
            spec_u64x4_val(&acc.y),
            spec_u64x4_val(&z_inv3_m),
            spec_u64x4_val(&ay_m),
        );
        lemma_fp_from_mont64_val(spec_u64x4_val(&ax_m), spec_u64x4_val(&ax64));
        lemma_fp_from_mont64_val(spec_u64x4_val(&ay_m), spec_u64x4_val(&ay64));

        lemma_mod_idem_nat(x, p);
        lemma_mod_idem_nat(y, p);
        lemma_mod_idem_nat(zi, p);
        lemma_mod_idem_nat(zi * zi, p);
        lemma_mod_mul_nat(x, x, (zi * zi) % p, zi * zi, p);
        assert(x * (zi * zi) == x * zi * zi) by (nonlinear_arith);

        lemma_mod_mul_nat((zi * zi) % p, zi * zi, zi, zi, p);
        lemma_mod_idem_nat(zi * zi * zi, p);
        lemma_mod_mul_nat(y, y, (((zi * zi) % p) * zi) % p, zi * zi * zi, p);
        assert(y * (zi * zi * zi) == y * zi * zi * zi) by (nonlinear_arith);

        if z == 0 {
            lemma_fp_inv_props(0);
            lemma_mod_small_int(0, p as int);
            assert(x * 0 * 0 == 0 && y * 0 * 0 * 0 == 0);
            assert(0nat % p == 0);
        }
        if spec_on_p256_mont64(acc) {
            if z != 0 {
                lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(&acc.x));
                lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(&acc.y));
                lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(&acc.z));
                lemma_jac_vals_on_curve_iff_affine(x, y, z);
            }
            lemma_affine_wf_coords_zero_iff_inf(spec_mont64_to_affine(acc));
        }
    }
    res
}

/// Project a Jacobian point `pt` to affine coordinates `(x, y)` in constant time.
pub fn point_to_affine(pt: &P256Point) -> (res: (U256, U256))
    ensures
        spec_u256_val(&res.0) < spec_p256_p(),
        spec_u256_val(&res.1) < spec_p256_p(),
        (spec_u256_val(&res.0), spec_u256_val(&res.1))
            == spec_affine_coords(spec_jac_to_affine(pt)),
        spec_on_p256_jacobian(pt) ==> (
            spec_affine_wf(spec_jac_to_affine(pt))
            && ((spec_u256_val(&res.0) == 0 && spec_u256_val(&res.1) == 0)
                <==> (spec_jac_to_affine(pt) == P256Affine::Infinity))
            && (spec_jac_to_affine(pt) != P256Affine::Infinity
                ==> spec_on_p256_affine(spec_u256_val(&res.0), spec_u256_val(&res.1)))
        ),
{
    let pt64 = point_to_point64(pt);
    let pt_m = P256Point64 {
        x: p256_fp_to_mont64(&pt64.x),
        y: p256_fp_to_mont64(&pt64.y),
        z: p256_fp_to_mont64(&pt64.z),
    };
    proof {
        lemma_point_to_mont64_vals(pt, &pt_m);
    }
    project_mont64_to_affine(&pt_m)
}

/// Exact power `16^e`.
pub open spec fn spec_pow16(e: nat) -> nat
    decreases e,
{
    if e == 0 {
        1
    } else {
        16 * spec_pow16((e - 1) as nat)
    }
}

/// Canonical `win`-th 4-bit nibble `(k / 16^win) % 16` (`win = 0` is least-significant nibble).
pub open spec fn spec_nibble_at(k: nat, win: nat) -> nat {
    (k / spec_pow16(win)) % 16
}

proof fn lemma_pow16_pos(e: nat)
    ensures
        spec_pow16(e) >= 1,
    decreases e,
{
    if e > 0 {
        lemma_pow16_pos((e - 1) as nat);
    }
}

proof fn lemma_pow16_add(a: nat, b: nat)
    ensures
        spec_pow16(a + b) == spec_pow16(a) * spec_pow16(b),
    decreases a,
{
    if a == 0 {
        assert(1nat * spec_pow16(b) == spec_pow16(b));
    } else {
        let am1 = (a - 1) as nat;
        lemma_pow16_add(am1, b);
        assert(((a + b) - 1) as nat == am1 + b);
        let pa = spec_pow16(am1);
        let pb = spec_pow16(b);
        assert(16 * (pa * pb) == (16 * pa) * pb) by (nonlinear_arith);
    }
}

proof fn lemma_pow32_add(a: nat, b: nat)
    ensures
        spec_pow32(a + b) == spec_pow32(a) * spec_pow32(b),
    decreases a,
{
    if a == 0 {
        assert(1nat * spec_pow32(b) == spec_pow32(b));
    } else {
        let am1 = (a - 1) as nat;
        lemma_pow32_add(am1, b);
        assert(((a + b) - 1) as nat == am1 + b);
        let pa = spec_pow32(am1);
        let pb = spec_pow32(b);
        assert(0x1_0000_0000 * (pa * pb) == (0x1_0000_0000 * pa) * pb) by (nonlinear_arith);
    }
}

proof fn lemma_pow32_eq_pow16_8(i: nat)
    ensures
        spec_pow32(i) == spec_pow16((8 * i) as nat),
    decreases i,
{
    if i > 0 {
        let im1 = (i - 1) as nat;
        lemma_pow32_eq_pow16_8(im1);
        lemma_pow16_add(8, (8 * im1) as nat);
        assert(spec_pow16(8) == 0x1_0000_0000nat) by (compute_only);
        assert((8 * i) as nat == (8 + 8 * im1) as nat);
    }
}

proof fn lemma_div_mod_decomp(lo: nat, mid: nat, p_lo: nat, base: nat)
    requires
        p_lo > 0,
        base > 0,
        lo < p_lo,
        mid < base,
    ensures
        ((lo + mid * p_lo) / p_lo) % base == mid,
{
    assert((lo + mid * p_lo) / p_lo == mid) by (nonlinear_arith)
        requires
            p_lo > 0,
            lo < p_lo,
    ;
    assert(mid % base == mid) by (nonlinear_arith)
        requires
            base > 0,
            mid < base,
    ;
}

proof fn lemma_div_linear_step(k: nat, r: nat, d: nat)
    requires
        d > 0,
        r < d,
    ensures
        (k * d + r) / d == k,
{
    assert((k * d + r) / d == k) by (nonlinear_arith)
        requires
            d > 0,
            r < d,
    ;
}

proof fn lemma_add_mul_div_mod(prev: nat, mul_hi: nat, p_lo: nat, base: nat)
    requires
        p_lo > 0,
        base > 0,
    ensures
        ((prev + mul_hi * (p_lo * base)) / p_lo) % base == (prev / p_lo) % base,
{
    lemma_mod_div_decomp_int(prev as int, p_lo as int);
    let q = prev / p_lo;
    let r = prev % p_lo;
    assert(prev == q * p_lo + r && r < p_lo);
    assert(prev + mul_hi * (p_lo * base) == (q + mul_hi * base) * p_lo + r) by (nonlinear_arith)
        requires
            prev == q * p_lo + r,
    ;
    lemma_div_linear_step(q + mul_hi * base, r, p_lo);
    assert(((q + mul_hi * base) as int) - (q as int) == (mul_hi as int) * (base as int))
        by (nonlinear_arith);
    lemma_mod_congruent_eq(q as int, (q + mul_hi * base) as int, mul_hi as int, base as int);
}

proof fn lemma_u256_prefix_word_extract(a: Seq<u32>, j: nat, n: nat)
    requires
        j < n,
        n <= a.len(),
    ensures
        (spec_u256_prefix(a, n) / spec_pow32(j)) % 0x1_0000_0000 == (a[j as int] as nat),
    decreases n - j,
{
    lemma_pow32_pos(j);
    let p_lo = spec_pow32(j);
    let base: nat = 0x1_0000_0000;
    if n == j + 1 {
        lemma_u256_prefix_step(a, j);
        lemma_u256_prefix_bound(a, j);
        lemma_div_mod_decomp(spec_u256_prefix(a, j), a[j as int] as nat, p_lo, base);
    } else {
        let nm1 = (n - 1) as nat;
        lemma_u256_prefix_word_extract(a, j, nm1);
        lemma_u256_prefix_step(a, nm1);
        let rem = (nm1 - (j + 1)) as nat;
        assert(nm1 == (j + 1) + rem);
        lemma_pow32_add(j + 1, rem);
        assert(spec_pow32(j + 1) == base * p_lo);
        let limb = a[nm1 as int] as nat;
        let p_rem = spec_pow32(rem);
        assert(limb * ((base * p_lo) * p_rem) == (limb * p_rem) * (p_lo * base))
            by (nonlinear_arith);
        lemma_add_mul_div_mod(spec_u256_prefix(a, nm1), limb * p_rem, p_lo, base);
    }
}

proof fn lemma_div_div_nat(x: nat, a: nat, b: nat)
    requires
        a > 0,
        b > 0,
    ensures
        (x / a) / b == x / (a * b),
{
    let q1 = x / a;
    let r1 = x % a;
    assert(x == q1 * a + r1 && r1 < a) by (nonlinear_arith)
        requires
            a > 0,
            q1 == x / a,
            r1 == x % a,
    ;
    let q2 = q1 / b;
    let r2 = q1 % b;
    assert(q1 == q2 * b + r2 && r2 < b) by (nonlinear_arith)
        requires
            b > 0,
            q2 == q1 / b,
            r2 == q1 % b,
    ;
    assert(x == q2 * (a * b) + (r2 * a + r1)) by (nonlinear_arith)
        requires
            x == q1 * a + r1,
            q1 == q2 * b + r2,
    ;
    assert(r2 * a + r1 < a * b) by (nonlinear_arith)
        requires
            a > 0,
            b > 0,
            r1 < a,
            r2 < b,
    ;
    assert((q2 * (a * b) + (r2 * a + r1)) / (a * b) == q2) by (nonlinear_arith)
        requires
            a > 0,
            b > 0,
            r2 * a + r1 < a * b,
    ;
}

proof fn lemma_u32_nibble_extract(w: u32, sub_nib: usize)
    requires
        sub_nib < 8,
    ensures
        ({
            let sh: u32 = (sub_nib * 4) as u32;
            let nib: u64 = ((w >> sh) & 0xfu32) as u64;
            nib < 16 && (nib as nat) == ((w as nat) / spec_pow16(sub_nib as nat)) % 16
        }),
{
    if sub_nib == 0 {
        assert(((w >> 0u32) & 0xfu32) < 16u32 && ((w >> 0u32) & 0xfu32) == (w / 1u32) % 16u32)
            by (bit_vector);
        assert(spec_pow16(0) == 1nat) by (compute_only);
    } else if sub_nib == 1 {
        assert(((w >> 4u32) & 0xfu32) < 16u32 && ((w >> 4u32) & 0xfu32) == (w / 16u32) % 16u32)
            by (bit_vector);
        assert(spec_pow16(1) == 16nat) by (compute_only);
    } else if sub_nib == 2 {
        assert(((w >> 8u32) & 0xfu32) < 16u32 && ((w >> 8u32) & 0xfu32) == (w / 256u32) % 16u32)
            by (bit_vector);
        assert(spec_pow16(2) == 256nat) by (compute_only);
    } else if sub_nib == 3 {
        assert(((w >> 12u32) & 0xfu32) < 16u32 && ((w >> 12u32) & 0xfu32) == (w / 4096u32) % 16u32)
            by (bit_vector);
        assert(spec_pow16(3) == 4096nat) by (compute_only);
    } else if sub_nib == 4 {
        assert(
            ((w >> 16u32) & 0xfu32) < 16u32 && ((w >> 16u32) & 0xfu32) == (w / 65536u32) % 16u32
        ) by (bit_vector);
        assert(spec_pow16(4) == 65536nat) by (compute_only);
    } else if sub_nib == 5 {
        assert(
            ((w >> 20u32) & 0xfu32) < 16u32 && ((w >> 20u32) & 0xfu32) == (w / 1048576u32) % 16u32
        ) by (bit_vector);
        assert(spec_pow16(5) == 1048576nat) by (compute_only);
    } else if sub_nib == 6 {
        assert(
            ((w >> 24u32) & 0xfu32) < 16u32
                && ((w >> 24u32) & 0xfu32) == (w / 16777216u32) % 16u32
        ) by (bit_vector);
        assert(spec_pow16(6) == 16777216nat) by (compute_only);
    } else {
        assert(sub_nib == 7);
        assert(
            ((w >> 28u32) & 0xfu32) < 16u32
                && ((w >> 28u32) & 0xfu32) == (w / 268435456u32) % 16u32
        ) by (bit_vector);
        assert(spec_pow16(7) == 268435456nat) by (compute_only);
    }
}

proof fn lemma_u256_nibble_at(k: &U256, win: usize)
    requires
        win < 64,
    ensures
        ({
            let word_idx: usize = win / 8;
            let sh: u32 = ((win % 8) * 4) as u32;
            let nib: u64 = ((k@[word_idx as int] >> sh) & 0xfu32) as u64;
            nib < 16
                && (nib as nat) == spec_nibble_at(spec_u256_val(k), win as nat)
                && (win == 0 ==> (((k@[0] & 0xfu32) as u64) == nib))
        }),
{
    let word_idx: usize = win / 8;
    let sub_nib: usize = win % 8;
    let kw: u32 = k@[word_idx as int];
    lemma_u32_nibble_extract(kw, sub_nib);
    if win == 0 {
        assert((kw & 0xfu32) == ((kw >> 0u32) & 0xfu32)) by (bit_vector);
    }
    lemma_u256_prefix_word_extract(k@, word_idx as nat, 8);
    let p_w = spec_pow32(word_idx as nat);
    lemma_pow32_pos(word_idx as nat);
    let y = spec_u256_val(k) / p_w;
    let w_nat = kw as nat;
    assert(y % 0x1_0000_0000 == w_nat);

    let d = spec_pow16(sub_nib as nat);
    lemma_pow16_pos(sub_nib as nat);
    let q_rem = spec_pow16((7 - sub_nib) as nat);
    lemma_pow16_add((sub_nib + 1) as nat, (7 - sub_nib) as nat);
    assert(spec_pow16((sub_nib + 1) as nat) == 16 * d);
    assert(((sub_nib + 1) + (7 - sub_nib)) as nat == 8nat);
    assert(spec_pow16(8) == 0x1_0000_0000nat) by (compute_only);
    assert(0x1_0000_0000nat == (d * 16) * q_rem) by (nonlinear_arith)
        requires
            spec_pow16(8) == (16 * d) * q_rem,
            spec_pow16(8) == 0x1_0000_0000nat,
    ;
    let q_y = y / 0x1_0000_0000;
    assert(y == q_y * 0x1_0000_0000 + w_nat) by (nonlinear_arith)
        requires
            q_y == y / 0x1_0000_0000,
            w_nat == y % 0x1_0000_0000,
    ;
    assert(y == w_nat + (q_y * q_rem) * (d * 16)) by (nonlinear_arith)
        requires
            y == q_y * 0x1_0000_0000 + w_nat,
            0x1_0000_0000nat == (d * 16) * q_rem,
    ;
    lemma_add_mul_div_mod(w_nat, q_y * q_rem, d, 16);
    assert((y / d) % 16 == (w_nat / d) % 16);
    lemma_div_div_nat(spec_u256_val(k), p_w, d);
    assert(y / d == spec_u256_val(k) / (p_w * d));
    lemma_pow32_eq_pow16_8(word_idx as nat);
    lemma_pow16_add((8 * (word_idx as nat)) as nat, sub_nib as nat);
    assert(((8 * (word_idx as nat)) + (sub_nib as nat)) as nat == (win as nat));
    assert(p_w * d == spec_pow16(win as nat));
}

proof fn lemma_nibble_zero_for_zero(win: nat)
    ensures
        spec_nibble_at(0, win) == 0,
{
    lemma_pow16_pos(win);
    let p = spec_pow16(win);
    assert(0nat / p == 0) by (nonlinear_arith)
        requires
            p >= 1,
    ;
    assert(0nat % 16 == 0);
}

/// Window-by-window accumulation `\sum_{w=0}^{wins-1} [16^w * nibble(k, w)]G` matching `point_base_scalar_mul_affine`.
pub open spec fn spec_p256_base_mul_upto(k: nat, wins: nat) -> P256Affine
    decreases wins,
{
    if wins == 0 {
        P256Affine::Infinity
    } else if wins == 1 {
        let nib = spec_nibble_at(k, 0);
        if nib == 0 {
            P256Affine::Infinity
        } else {
            spec_p256_pow16_mul_g(0, nib)
        }
    } else {
        let w = (wins - 1) as nat;
        let prev = spec_p256_base_mul_upto(k, w);
        let nib = spec_nibble_at(k, w);
        if nib == 0 {
            prev
        } else {
            spec_p256_add_affine(prev, spec_p256_pow16_mul_g(w, nib))
        }
    }
}

/// Canonical 256-bit base-point scalar multiplication `[k]G` (`64` 4-bit windows).
pub open spec fn spec_p256_base_mul(k: nat) -> P256Affine {
    spec_p256_base_mul_upto(k, 64)
}

pub proof fn lemma_p256_base_mul_upto_wf(k: nat, wins: nat)
    ensures
        spec_affine_wf(spec_p256_base_mul_upto(k, wins)),
    decreases wins,
{
    if wins == 0 {
    } else if wins == 1 {
        let nib = spec_nibble_at(k, 0);
        if nib != 0 {
            lemma_pow16_mul_g_wf(0, nib);
        }
    } else {
        let w = (wins - 1) as nat;
        lemma_p256_base_mul_upto_wf(k, w);
        let nib = spec_nibble_at(k, w);
        if nib != 0 {
            lemma_pow16_mul_g_wf(w, nib);
            lemma_p256_add_affine_preserves_wf(
                spec_p256_base_mul_upto(k, w),
                spec_p256_pow16_mul_g(w, nib),
            );
        }
    }
}

pub proof fn lemma_p256_base_mul_wf(k: nat)
    ensures
        spec_affine_wf(spec_p256_base_mul(k)),
{
    lemma_p256_base_mul_upto_wf(k, 64);
}

pub proof fn lemma_p256_base_mul_upto_zero(wins: nat)
    ensures
        spec_p256_base_mul_upto(0, wins) == P256Affine::Infinity,
    decreases wins,
{
    if wins == 0 {
    } else if wins == 1 {
        lemma_nibble_zero_for_zero(0);
    } else {
        let w = (wins - 1) as nat;
        lemma_p256_base_mul_upto_zero(w);
        lemma_nibble_zero_for_zero(w);
    }
}

pub proof fn lemma_p256_base_mul_zero()
    ensures
        spec_p256_base_mul(0) == P256Affine::Infinity,
{
    lemma_p256_base_mul_upto_zero(64);
}

proof fn lemma_nat_mul_zero_right(a: nat)
    ensures
        a * 0 == 0,
{
    assert(a * 0 == 0) by (nonlinear_arith);
}

proof fn lemma_nat_mul_one_right(a: nat)
    ensures
        a * 1 == a,
{
    assert(a * 1 == a) by (nonlinear_arith);
}

proof fn lemma_nat_mul_succ_right(a: nat, dm1: nat)
    ensures
        a * (dm1 + 1) == a * dm1 + a,
{
    assert(a * (dm1 + 1) == a * dm1 + a) by (nonlinear_arith);
}

proof fn lemma_nat_mul16_expand(p: nat)
    ensures
        16 * p == 2 * (2 * (2 * (2 * p))),
{
    assert(16 * p == 2 * (2 * (2 * (2 * p)))) by (nonlinear_arith);
}

proof fn lemma_nat_mul16_comm(pw: nat)
    ensures
        pw * 16 == 16 * pw,
{
    assert(pw * 16 == 16 * pw) by (nonlinear_arith);
}

pub(crate) proof fn lemma_div_mod_eq_nat(x: nat, d: nat)
    requires
        d > 0,
    ensures
        x == (x / d) * d + (x % d),
        (x % d) < d,
{
    lemma_mod_div_decomp_int(x as int, d as int);
}

proof fn lemma_mod_16pw_linear(q16: nat, nib: nat, rem: nat, pw: nat)
    requires
        pw > 0,
        nib < 16,
        rem < pw,
    ensures
        (q16 * 16 + nib) * pw + rem == q16 * (16 * pw) + (rem + pw * nib),
        rem + pw * nib < 16 * pw,
{
    assert(
        (q16 * 16 + nib) * pw + rem == q16 * (16 * pw) + (rem + pw * nib)
            && rem + pw * nib < 16 * pw
    ) by (nonlinear_arith)
        requires
            pw > 0,
            nib < 16,
            rem < pw,
    ;
}

proof fn lemma_mul_lt_cancel_pos(q: nat, r: nat, m: nat, d: nat)
    requires
        d > 0,
        q * d + r < m * d,
    ensures
        q < m,
{
    assert(q < m) by (nonlinear_arith)
        requires
            d > 0,
            q * d + r < m * d,
    ;
}

proof fn lemma_nibble_mod_step(k: nat, pw: nat)
    requires
        pw > 0,
    ensures
        k % (16 * pw) == (k % pw) + pw * ((k / pw) % 16),
{
    lemma_div_mod_eq_nat(k, pw);
    let q = k / pw;
    let rem = k % pw;
    lemma_div_mod_eq_nat(q, 16);
    let q16 = q / 16;
    let nib = q % 16;
    lemma_mod_16pw_linear(q16, nib, rem, pw);
    let m = 16 * pw;
    let r = rem + pw * nib;
    lemma_div_linear_step(q16, r, m);
    lemma_div_mod_eq_nat(k, m);
    assert(k / m == q16);
    assert(k == q16 * m + r);
    assert(k == (k / m) * m + (k % m));
    assert(k % m == r);
}

/// `[16^win * d]G` via the 4-bit comb table equals textbook `spec_p256_scalar_mul(16^win * d, G)`.
pub proof fn lemma_p256_pow16_mul_g_eq_scalar_mul(win: nat, d: nat)
    ensures
        spec_p256_pow16_mul_g(win, d) == spec_p256_scalar_mul(spec_pow16(win) * d, spec_p256_g()),
    decreases win, d,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_g_wf();
    let g = spec_p256_g();
    let pw = spec_pow16(win);
    if d == 0 {
        lemma_nat_mul_zero_right(pw);
    } else if d == 1 {
        lemma_nat_mul_one_right(pw);
        if win == 0 {
            assert(spec_pow16(0) == 1);
            lemma_p256_scalar_mul_one(g);
        } else {
            let wm1 = (win - 1) as nat;
            let pm1 = spec_pow16(wm1);
            lemma_p256_pow16_mul_g_eq_scalar_mul(wm1, 1);
            lemma_nat_mul_one_right(pm1);
            lemma_p256_scalar_mul_double(pm1, g);
            lemma_p256_scalar_mul_double(2 * pm1, g);
            lemma_p256_scalar_mul_double(2 * (2 * pm1), g);
            lemma_p256_scalar_mul_double(2 * (2 * (2 * pm1)), g);
            lemma_nat_mul16_expand(pm1);
            assert(pw == 16 * pm1);
        }
    } else {
        let dm1 = (d - 1) as nat;
        assert(d == dm1 + 1);
        lemma_p256_pow16_mul_g_eq_scalar_mul(win, dm1);
        lemma_p256_pow16_mul_g_eq_scalar_mul(win, 1);
        lemma_nat_mul_one_right(pw);
        lemma_nat_mul_succ_right(pw, dm1);
        lemma_p256_scalar_mul_add(pw * dm1, pw, g);
    }
}

/// Partial `wins`-window comb accumulation equals textbook `[k % 16^wins]G`.
pub proof fn lemma_p256_base_mul_upto_eq_scalar_mul(k: nat, wins: nat)
    ensures
        spec_p256_base_mul_upto(k, wins)
            == spec_p256_scalar_mul(k % spec_pow16(wins), spec_p256_g()),
    decreases wins,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_g_wf();
    let g = spec_p256_g();
    if wins == 0 {
        assert(spec_pow16(0) == 1);
        assert(k % 1 == 0);
    } else if wins == 1 {
        assert(spec_pow16(0) == 1);
        assert(spec_pow16(1) == 16 * spec_pow16(0));
        assert(spec_pow16(1) == 16);
        let nib = spec_nibble_at(k, 0);
        assert(k / 1 == k);
        assert(nib == k % 16);
        if nib != 0 {
            lemma_p256_pow16_mul_g_eq_scalar_mul(0, nib);
            assert(1nat * nib == nib);
        }
    } else {
        let w = (wins - 1) as nat;
        let pw = spec_pow16(w);
        lemma_pow16_pos(w);
        lemma_p256_base_mul_upto_eq_scalar_mul(k, w);
        lemma_nibble_mod_step(k, pw);
        let nib = spec_nibble_at(k, w);
        assert(spec_pow16(wins) == 16 * pw);
        assert(k % spec_pow16(wins) == (k % pw) + pw * nib);
        if nib == 0 {
            lemma_nat_mul_zero_right(pw);
            assert((k % pw) + 0 == k % pw);
        } else {
            lemma_p256_pow16_mul_g_eq_scalar_mul(w, nib);
            lemma_p256_scalar_mul_add(k % pw, pw * nib, g);
        }
    }
}

/// 64-window comb base-point multiplication refines textbook `spec_p256_scalar_mul(k, G)` for `k < 2^256`.
pub proof fn lemma_p256_base_mul_eq_scalar_mul(k: nat)
    requires
        k < pow_256(),
    ensures
        spec_p256_base_mul(k) == spec_p256_scalar_mul(k, spec_p256_g()),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_base_mul_upto_eq_scalar_mul(k, 64);
    lemma_pow32_eq_pow16_8(8);
    lemma_mod_small_int(k as int, spec_pow16(64) as int);
}

proof fn lemma_affine_mont64_z_one_on_curve(pt: &P256Point64)
    requires
        spec_u64x4_val(&pt.x) < spec_p256_p(),
        spec_u64x4_val(&pt.y) < spec_p256_p(),
        pt.z == spec_p256_r_mod_p64_limbs(),
        spec_on_p256_affine(
            spec_fp_from_mont(spec_u64x4_val(&pt.x)),
            spec_fp_from_mont(spec_u64x4_val(&pt.y)),
        ),
    ensures
        spec_jacobian64_wf(pt),
        spec_on_p256_mont64(pt),
        spec_mont64_to_affine(pt)
            == (P256Affine::Finite {
                x: spec_fp_from_mont(spec_u64x4_val(&pt.x)),
                y: spec_fp_from_mont(spec_u64x4_val(&pt.y)),
            }),
{
    lemma_p256_constants64_facts();
    lemma_fp_from_mont_consts();
    let qx = spec_fp_from_mont(spec_u64x4_val(&pt.x));
    let qy = spec_fp_from_mont(spec_u64x4_val(&pt.y));
    assert(spec_mont64_to_jac_vals(pt) == (qx, qy, 1nat));
    lemma_jac_vals_z1(qx, qy);
}

/// Constant-time base-point scalar multiplication `[k] * G` using the 64-window 4-bit `.rdata`
/// precomputed affine Montgomery table `G_PRECOMP_MONT` + `point_add_mixed_mont64` + `p256_fp_inv_mont64`.
#[inline(never)]
pub fn point_base_scalar_mul_affine(k: &U256) -> (res: (U256, U256))
    ensures
        spec_u256_val(&res.0) < spec_p256_p(),
        spec_u256_val(&res.1) < spec_p256_p(),
        (spec_u256_val(&res.0), spec_u256_val(&res.1))
            == spec_affine_coords(spec_p256_scalar_mul(spec_u256_val(k), spec_p256_g())),
        spec_affine_wf(spec_p256_scalar_mul(spec_u256_val(k), spec_p256_g())),
        ((spec_u256_val(&res.0) == 0 && spec_u256_val(&res.1) == 0)
            <==> (spec_p256_scalar_mul(spec_u256_val(k), spec_p256_g()) == P256Affine::Infinity)),
        (spec_p256_scalar_mul(spec_u256_val(k), spec_p256_g()) != P256Affine::Infinity
            ==> spec_on_p256_affine(spec_u256_val(&res.0), spec_u256_val(&res.1))),
{
    proof {
        lemma_p256_constants64_facts();
        lemma_u256_nibble_at(k, 0);
    }
    let nib0: u64 = (k[0] & 0xfu32) as u64;
    let inf0: u64 = 1u64 - ct_nonzero_u64(nib0);
    let (qx0, qy0) = select_base_precomp_ct(0, nib0);
    let q0_jac = P256Point64 {
        x: qx0,
        y: qy0,
        z: p256_r_mod_p64(),
    };
    let inf_pt = point_infinity_mont64();
    proof {
        if nib0 != 0 {
            lemma_affine_mont64_z_one_on_curve(&q0_jac);
        }
    }
    let mut acc = point64_cmov(&q0_jac, &inf_pt, inf0);
    proof {
        assert(1u64 == 1nat && 0u64 == 0nat);
        assert(spec_on_p256_mont64(&acc));
        assert(spec_mont64_to_affine(&acc) == spec_p256_base_mul_upto(spec_u256_val(k), 1));
    }

    let mut win: usize = 1;
    while win < 64
        invariant
            1 <= win <= 64,
            spec_jacobian64_wf(&acc),
            spec_on_p256_mont64(&acc),
            spec_mont64_to_affine(&acc) == spec_p256_base_mul_upto(spec_u256_val(k), win as nat),
        decreases 64 - win,
    {
        proof {
            lemma_u256_nibble_at(k, win);
        }
        let word_idx: usize = win / 8;
        let shift32: u32 = ((win % 8) * 4) as u32;
        let kw: u32 = k[word_idx];
        let nibble: u64 = ((kw >> shift32) & 0xfu32) as u64;
        let q_is_inf: u64 = 1u64 - ct_nonzero_u64(nibble);
        let (qx_m, qy_m) = select_base_precomp_ct(win, nibble);
        let ghost prev_aff = spec_mont64_to_affine(&acc);
        let next = point_add_mixed_mont64(&acc, &qx_m, &qy_m, q_is_inf);
        proof {
            let next_wins: nat = (win + 1) as nat;
            assert(next_wins > 1 && ((next_wins - 1) as nat) == (win as nat));
            if nibble == 0 {
                assert(q_is_inf == 1u64);
                assert(spec_p256_add_affine(prev_aff, P256Affine::Infinity) == prev_aff);
            } else {
                assert(q_is_inf == 0u64);
            }
            assert(spec_mont64_to_affine(&next) == spec_p256_base_mul_upto(spec_u256_val(k), next_wins));
        }
        acc = next;
        win += 1;
    }
    proof {
        lemma_u256_val_bound(k);
        lemma_p256_base_mul_eq_scalar_mul(spec_u256_val(k));
    }
    project_mont64_to_affine(&acc)
}

/// Constant-time Jacobian point doubling in Montgomery coordinates `(X*R, Y*R, Z*R)` mod `p`.
#[inline(never)]
pub fn point_double_mont(pt: &P256Point) -> (out: P256Point)
    ensures
        spec_jacobian_wf(pt) ==> spec_jacobian_wf(&out),
{
    let pt64 = point_to_point64(pt);
    let out64 = point_double_mont64(&pt64);
    point64_to_point(&out64)
}

/// Constant-time Jacobian point addition `p1 + p2` in Montgomery coordinates `(X*R, Y*R, Z*R)` mod `p`.
#[inline(never)]
pub fn point_add_mont(p1: &P256Point, p2: &P256Point) -> (out: P256Point)
    ensures
        (spec_jacobian_wf(p1) && spec_jacobian_wf(p2)) ==> spec_jacobian_wf(&out),
{
    let p1_64 = point_to_point64(p1);
    let p2_64 = point_to_point64(p2);
    let out64 = point_add_mont64(&p1_64, &p2_64);
    point64_to_point(&out64)
}

/// Constant-time Jacobian point doubling on `y^2 = x^3 - 3x + b (mod p)` (`a = -3`).
#[inline(never)]
pub fn point_double(pt: &P256Point) -> (out: P256Point)
    ensures
        spec_jacobian_wf(&out),
        spec_on_p256_jacobian(pt) ==> (
            spec_on_p256_jacobian(&out)
            && spec_jac_to_affine(&out)
                == spec_p256_add_affine(spec_jac_to_affine(pt), spec_jac_to_affine(pt))
        ),
{
    let pt64 = point_to_point64(pt);
    let pt_m = P256Point64 {
        x: p256_fp_to_mont64(&pt64.x),
        y: p256_fp_to_mont64(&pt64.y),
        z: p256_fp_to_mont64(&pt64.z),
    };
    let d_m = point_double_mont64(&pt_m);
    let d64 = P256Point64 {
        x: p256_fp_from_mont64(&d_m.x),
        y: p256_fp_from_mont64(&d_m.y),
        z: p256_fp_from_mont64(&d_m.z),
    };
    let out = point64_to_point(&d64);
    proof {
        lemma_point_to_mont64_vals(pt, &pt_m);
        lemma_point_from_mont64_vals(&d_m, &out);
    }
    out
}

/// Constant-time Jacobian point addition `p1 + p2` on P-256.
#[inline(never)]
pub fn point_add(p1: &P256Point, p2: &P256Point) -> (out: P256Point)
    ensures
        spec_jacobian_wf(&out),
        (spec_on_p256_jacobian(p1) && spec_on_p256_jacobian(p2)) ==> (
            spec_on_p256_jacobian(&out)
            && spec_jac_to_affine(&out)
                == spec_p256_add_affine(spec_jac_to_affine(p1), spec_jac_to_affine(p2))
        ),
{
    let p1_64 = point_to_point64(p1);
    let p2_64 = point_to_point64(p2);
    let p1_m = P256Point64 {
        x: p256_fp_to_mont64(&p1_64.x),
        y: p256_fp_to_mont64(&p1_64.y),
        z: p256_fp_to_mont64(&p1_64.z),
    };
    let p2_m = P256Point64 {
        x: p256_fp_to_mont64(&p2_64.x),
        y: p256_fp_to_mont64(&p2_64.y),
        z: p256_fp_to_mont64(&p2_64.z),
    };
    let sum_m = point_add_mont64(&p1_m, &p2_m);
    let sum64 = P256Point64 {
        x: p256_fp_from_mont64(&sum_m.x),
        y: p256_fp_from_mont64(&sum_m.y),
        z: p256_fp_from_mont64(&sum_m.z),
    };
    let out = point64_to_point(&sum64);
    proof {
        lemma_point_to_mont64_vals(p1, &p1_m);
        lemma_point_to_mont64_vals(p2, &p2_m);
        lemma_point_from_mont64_vals(&sum_m, &out);
    }
    out
}

/// Canonical binary small-scalar multiple `[d]P` (`0 <= d < 16` matches the 16-entry table `t0..t15`).
#[verifier::opaque]
pub open spec fn spec_p256_small_mul(d: nat, pt: P256Affine) -> P256Affine
    decreases d,
{
    if d == 0 {
        P256Affine::Infinity
    } else if d == 1 {
        pt
    } else if d % 2 == 0 {
        let half = spec_p256_small_mul(d / 2, pt);
        spec_p256_add_affine(half, half)
    } else {
        spec_p256_add_affine(spec_p256_small_mul((d - 1) as nat, pt), pt)
    }
}

/// Four consecutive point doublings `[16]acc`.
#[verifier::opaque]
pub open spec fn spec_p256_dbl4(acc: P256Affine) -> P256Affine {
    let d1 = spec_p256_add_affine(acc, acc);
    let d2 = spec_p256_add_affine(d1, d1);
    let d3 = spec_p256_add_affine(d2, d2);
    spec_p256_add_affine(d3, d3)
}

/// MSB-to-LSB 4-bit windowed scalar multiplication after `steps` windows (`1 <= steps <= 64`).
pub open spec fn spec_p256_window_mul_steps(k: nat, pt: P256Affine, steps: nat) -> P256Affine
    decreases steps,
{
    if steps == 0 {
        P256Affine::Infinity
    } else if steps == 1 {
        spec_p256_small_mul(spec_nibble_at(k, 63), pt)
    } else {
        let prev = spec_p256_window_mul_steps(k, pt, (steps - 1) as nat);
        let win = (64 - steps) as nat;
        spec_p256_add_affine(spec_p256_dbl4(prev), spec_p256_small_mul(spec_nibble_at(k, win), pt))
    }
}

/// Canonical 256-bit 4-bit windowed scalar multiplication `[k]P` (`64` windows).
pub open spec fn spec_p256_window_mul(k: nat, pt: P256Affine) -> P256Affine {
    spec_p256_window_mul_steps(k, pt, 64)
}

pub proof fn lemma_p256_small_mul_wf(d: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_affine_wf(spec_p256_small_mul(d, pt)),
    decreases d,
{
    reveal(spec_p256_small_mul);
    if d == 0 || d == 1 {
    } else if d % 2 == 0 {
        let half = spec_p256_small_mul(d / 2, pt);
        lemma_p256_small_mul_wf(d / 2, pt);
        lemma_p256_add_affine_preserves_wf(half, half);
    } else {
        let prev = spec_p256_small_mul((d - 1) as nat, pt);
        lemma_p256_small_mul_wf((d - 1) as nat, pt);
        lemma_p256_add_affine_preserves_wf(prev, pt);
    }
}

pub proof fn lemma_p256_dbl4_wf(acc: P256Affine)
    requires
        spec_affine_wf(acc),
    ensures
        spec_affine_wf(spec_p256_dbl4(acc)),
{
    reveal(spec_p256_dbl4);
    let d1 = spec_p256_add_affine(acc, acc);
    lemma_p256_add_affine_preserves_wf(acc, acc);
    let d2 = spec_p256_add_affine(d1, d1);
    lemma_p256_add_affine_preserves_wf(d1, d1);
    let d3 = spec_p256_add_affine(d2, d2);
    lemma_p256_add_affine_preserves_wf(d2, d2);
    lemma_p256_add_affine_preserves_wf(d3, d3);
}

pub proof fn lemma_p256_window_mul_steps_wf(k: nat, pt: P256Affine, steps: nat)
    requires
        spec_affine_wf(pt),
    ensures
        spec_affine_wf(spec_p256_window_mul_steps(k, pt, steps)),
    decreases steps,
{
    if steps == 0 {
    } else if steps == 1 {
        lemma_p256_small_mul_wf(spec_nibble_at(k, 63), pt);
    } else {
        let prev = spec_p256_window_mul_steps(k, pt, (steps - 1) as nat);
        lemma_p256_window_mul_steps_wf(k, pt, (steps - 1) as nat);
        lemma_p256_dbl4_wf(prev);
        let win = (64 - steps) as nat;
        let sm = spec_p256_small_mul(spec_nibble_at(k, win), pt);
        lemma_p256_small_mul_wf(spec_nibble_at(k, win), pt);
        lemma_p256_add_affine_preserves_wf(spec_p256_dbl4(prev), sm);
    }
}

pub proof fn lemma_p256_window_mul_wf(k: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_affine_wf(spec_p256_window_mul(k, pt)),
{
    lemma_p256_window_mul_steps_wf(k, pt, 64);
}

pub proof fn lemma_p256_window_mul_steps_zero(pt: P256Affine, steps: nat)
    requires
        steps <= 64,
    ensures
        spec_p256_window_mul_steps(0, pt, steps) == P256Affine::Infinity,
    decreases steps,
{
    reveal(spec_p256_small_mul);
    if steps == 0 {
    } else if steps == 1 {
        lemma_nibble_zero_for_zero(63);
    } else {
        reveal(spec_p256_dbl4);
        lemma_p256_window_mul_steps_zero(pt, (steps - 1) as nat);
        let win = (64 - steps) as nat;
        lemma_nibble_zero_for_zero(win);
        assert(spec_p256_dbl4(P256Affine::Infinity) == P256Affine::Infinity);
    }
}

pub proof fn lemma_p256_window_mul_zero(pt: P256Affine)
    ensures
        spec_p256_window_mul(0, pt) == P256Affine::Infinity,
{
    lemma_p256_window_mul_steps_zero(pt, 64);
}

/// Binary small-scalar multiple `spec_p256_small_mul(d, pt)` refines textbook `spec_p256_scalar_mul(d, pt)`.
pub proof fn lemma_p256_small_mul_eq_scalar_mul(d: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_small_mul(d, pt) == spec_p256_scalar_mul(d, pt),
    decreases d,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    reveal(spec_p256_small_mul);
    if d == 0 {
    } else if d == 1 {
        lemma_p256_scalar_mul_one(pt);
    } else if d % 2 == 0 {
        let half = d / 2;
        assert(d == 2 * half);
        lemma_p256_small_mul_eq_scalar_mul(half, pt);
        lemma_p256_scalar_mul_double(half, pt);
    } else {
        let dm1 = (d - 1) as nat;
        assert(d == dm1 + 1);
        lemma_p256_small_mul_eq_scalar_mul(dm1, pt);
        lemma_p256_scalar_mul_succ_right(dm1, pt);
    }
}

/// Four consecutive point doublings `spec_p256_dbl4(acc)` equal textbook `[16]acc`.
pub proof fn lemma_p256_dbl4_eq_scalar_mul_16(acc: P256Affine)
    requires
        spec_affine_wf(acc),
    ensures
        spec_p256_dbl4(acc) == spec_p256_scalar_mul(16, acc),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    reveal(spec_p256_dbl4);
    lemma_p256_scalar_mul_one(acc);
    lemma_p256_scalar_mul_double(1, acc);
    lemma_p256_scalar_mul_double(2, acc);
    lemma_p256_scalar_mul_double(4, acc);
    lemma_p256_scalar_mul_double(8, acc);
}

/// Partial MSB-to-LSB 4-bit windowed scalar multiplication after `steps` windows equals `[k / 16^(64 - steps)]P`.
pub proof fn lemma_p256_window_mul_steps_eq_scalar_mul(k: nat, pt: P256Affine, steps: nat)
    requires
        k < pow_256(),
        spec_affine_wf(pt),
        steps <= 64,
    ensures
        spec_p256_window_mul_steps(k, pt, steps)
            == spec_p256_scalar_mul(k / spec_pow16((64 - steps) as nat), pt),
    decreases steps,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    if steps == 0 {
        assert(((64 - 0) as nat) == 64nat);
        lemma_pow32_eq_pow16_8(8);
        let p64 = spec_pow16(64);
        assert(p64 == pow_256());
        lemma_pow16_pos(64);
        lemma_div_mod_eq_nat(k, p64);
        assert(1nat * p64 == p64);
        lemma_mul_lt_cancel_pos(k / p64, k % p64, 1, p64);
        assert(k / p64 == 0);
    } else if steps == 1 {
        assert(((64 - 1) as nat) == 63nat);
        lemma_pow32_eq_pow16_8(8);
        let p63 = spec_pow16(63);
        lemma_pow16_pos(63);
        assert(spec_pow16(64) == 16 * p63);
        assert(k < 16 * p63);
        lemma_div_mod_eq_nat(k, p63);
        lemma_mul_lt_cancel_pos(k / p63, k % p63, 16, p63);
        assert(k / p63 < 16);
        lemma_mod_small_int((k / p63) as int, 16);
        assert(spec_nibble_at(k, 63) == k / p63);
        lemma_p256_small_mul_eq_scalar_mul(spec_nibble_at(k, 63), pt);
    } else {
        let sm1 = (steps - 1) as nat;
        let win = (64 - steps) as nat;
        assert(((64 - sm1) as nat) == win + 1);
        lemma_p256_window_mul_steps_eq_scalar_mul(k, pt, sm1);
        let pw = spec_pow16(win);
        lemma_pow16_pos(win);
        assert(spec_pow16(win + 1) == 16 * pw);
        let q_prev = k / spec_pow16(win + 1);
        let prev = spec_p256_window_mul_steps(k, pt, sm1);
        assert(prev == spec_p256_scalar_mul(q_prev, pt));
        lemma_p256_scalar_mul_wf(q_prev, pt);
        lemma_p256_dbl4_eq_scalar_mul_16(prev);
        lemma_p256_scalar_mul_mul(16, q_prev, pt);
        let nib = spec_nibble_at(k, win);
        lemma_p256_small_mul_eq_scalar_mul(nib, pt);
        lemma_p256_scalar_mul_add(16 * q_prev, nib, pt);
        lemma_div_div_nat(k, pw, 16);
        lemma_nat_mul16_comm(pw);
        assert(q_prev == (k / pw) / 16);
        lemma_div_mod_eq_nat(k / pw, 16);
        lemma_nat_mul16_comm(q_prev);
        assert(k / pw == 16 * q_prev + nib);
    }
}

/// 64-window 4-bit windowed scalar multiplication refines textbook `spec_p256_scalar_mul(k, pt)` for `k < 2^256`.
pub proof fn lemma_p256_window_mul_eq_scalar_mul(k: nat, pt: P256Affine)
    requires
        k < pow_256(),
        spec_affine_wf(pt),
    ensures
        spec_p256_window_mul(k, pt) == spec_p256_scalar_mul(k, pt),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_window_mul_steps_eq_scalar_mul(k, pt, 64);
    assert(((64 - 64) as nat) == 0nat);
    assert(spec_pow16(0) == 1);
    assert(k / 1 == k);
}

proof fn lemma_jac_on_p256_implies_affine_wf(pt: &P256Point)
    requires
        spec_on_p256_jacobian(pt),
    ensures
        spec_affine_wf(spec_jac_to_affine(pt)),
{
    lemma_p256_constants_facts();
    let p = spec_p256_p();
    let x = spec_u256_val(&pt.x);
    let y = spec_u256_val(&pt.y);
    let z = spec_u256_val(&pt.z);
    lemma_mod_small_int(x as int, p as int);
    lemma_mod_small_int(y as int, p as int);
    lemma_mod_small_int(z as int, p as int);
    if z != 0 {
        lemma_jac_vals_on_curve_iff_affine(x, y, z);
    }
}

#[verifier::opaque]
spec fn spec_tbl64_entry_ok(pt: &P256Point, entry: P256Point64, d: nat) -> bool {
    spec_jacobian64_wf(&entry)
        && (spec_on_p256_jacobian(pt) ==> (
            spec_on_p256_mont64(&entry)
            && spec_mont64_to_affine(&entry) == spec_p256_small_mul(d, spec_jac_to_affine(pt))
        ))
}

#[verifier::opaque]
spec fn spec_window_tbl64_ok(pt: &P256Point, tbl: &[P256Point64; 16]) -> bool {
    spec_tbl64_entry_ok(pt, tbl@[0], 0)
        && spec_tbl64_entry_ok(pt, tbl@[1], 1)
        && spec_tbl64_entry_ok(pt, tbl@[2], 2)
        && spec_tbl64_entry_ok(pt, tbl@[3], 3)
        && spec_tbl64_entry_ok(pt, tbl@[4], 4)
        && spec_tbl64_entry_ok(pt, tbl@[5], 5)
        && spec_tbl64_entry_ok(pt, tbl@[6], 6)
        && spec_tbl64_entry_ok(pt, tbl@[7], 7)
        && spec_tbl64_entry_ok(pt, tbl@[8], 8)
        && spec_tbl64_entry_ok(pt, tbl@[9], 9)
        && spec_tbl64_entry_ok(pt, tbl@[10], 10)
        && spec_tbl64_entry_ok(pt, tbl@[11], 11)
        && spec_tbl64_entry_ok(pt, tbl@[12], 12)
        && spec_tbl64_entry_ok(pt, tbl@[13], 13)
        && spec_tbl64_entry_ok(pt, tbl@[14], 14)
        && spec_tbl64_entry_ok(pt, tbl@[15], 15)
}

proof fn lemma_window_tbl64_index(pt: &P256Point, tbl: &[P256Point64; 16], nib: u64)
    requires
        spec_window_tbl64_ok(pt, tbl),
        nib < 16,
    ensures
        spec_jacobian64_wf(&tbl@[nib as int]),
        spec_on_p256_jacobian(pt) ==> (
            spec_on_p256_mont64(&tbl@[nib as int])
            && spec_mont64_to_affine(&tbl@[nib as int])
                == spec_p256_small_mul(nib as nat, spec_jac_to_affine(pt))
        ),
{
    reveal(spec_window_tbl64_ok);
    reveal(spec_tbl64_entry_ok);
    assert(
        nib == 0 || nib == 1 || nib == 2 || nib == 3
        || nib == 4 || nib == 5 || nib == 6 || nib == 7
        || nib == 8 || nib == 9 || nib == 10 || nib == 11
        || nib == 12 || nib == 13 || nib == 14 || nib == 15
    );
}

#[inline(always)]
fn tbl_step_even(
    Ghost(pt): Ghost<&P256Point>,
    half_pt: &P256Point64,
    Ghost(d): Ghost<nat>,
) -> (out: P256Point64)
    requires
        d >= 2,
        d % 2 == 0,
        spec_tbl64_entry_ok(pt, *half_pt, d / 2),
    ensures
        spec_tbl64_entry_ok(pt, out, d),
{
    proof {
        reveal(spec_tbl64_entry_ok);
    }
    let out = point_double_mont64(half_pt);
    proof {
        reveal(spec_tbl64_entry_ok);
        reveal(spec_p256_small_mul);
    }
    out
}

#[inline(always)]
fn tbl_step_odd(
    Ghost(pt): Ghost<&P256Point>,
    prev_pt: &P256Point64,
    t1: &P256Point64,
    Ghost(d): Ghost<nat>,
) -> (out: P256Point64)
    requires
        d >= 3,
        d % 2 == 1,
        spec_tbl64_entry_ok(pt, *prev_pt, (d - 1) as nat),
        spec_tbl64_entry_ok(pt, *t1, 1),
    ensures
        spec_tbl64_entry_ok(pt, out, d),
{
    proof {
        reveal(spec_tbl64_entry_ok);
    }
    let out = point_add_mont64(prev_pt, t1);
    proof {
        reveal(spec_tbl64_entry_ok);
        reveal(spec_p256_small_mul);
    }
    out
}

#[inline(always)]
fn build_window_tbl64(pt: &P256Point) -> (tbl: [P256Point64; 16])
    ensures
        spec_window_tbl64_ok(pt, &tbl),
{
    let pt64 = point_to_point64(pt);
    let t0 = point_infinity_mont64();
    let t1 = P256Point64 {
        x: p256_fp_to_mont64(&pt64.x),
        y: p256_fp_to_mont64(&pt64.y),
        z: p256_fp_to_mont64(&pt64.z),
    };
    proof {
        lemma_point_to_mont64_vals(pt, &t1);
        assert(spec_tbl64_entry_ok(pt, t0, 0) && spec_tbl64_entry_ok(pt, t1, 1)) by {
            reveal(spec_tbl64_entry_ok);
            reveal(spec_p256_small_mul);
        };
    }
    let t2 = tbl_step_even(Ghost(pt), &t1, Ghost(2nat));
    let t3 = tbl_step_odd(Ghost(pt), &t2, &t1, Ghost(3nat));
    let t4 = tbl_step_even(Ghost(pt), &t2, Ghost(4nat));
    let t5 = tbl_step_odd(Ghost(pt), &t4, &t1, Ghost(5nat));
    let t6 = tbl_step_even(Ghost(pt), &t3, Ghost(6nat));
    let t7 = tbl_step_odd(Ghost(pt), &t6, &t1, Ghost(7nat));
    let t8 = tbl_step_even(Ghost(pt), &t4, Ghost(8nat));
    let t9 = tbl_step_odd(Ghost(pt), &t8, &t1, Ghost(9nat));
    let t10 = tbl_step_even(Ghost(pt), &t5, Ghost(10nat));
    let t11 = tbl_step_odd(Ghost(pt), &t10, &t1, Ghost(11nat));
    let t12 = tbl_step_even(Ghost(pt), &t6, Ghost(12nat));
    let t13 = tbl_step_odd(Ghost(pt), &t12, &t1, Ghost(13nat));
    let t14 = tbl_step_even(Ghost(pt), &t7, Ghost(14nat));
    let t15 = tbl_step_odd(Ghost(pt), &t14, &t1, Ghost(15nat));
    let tbl: [P256Point64; 16] = [
        t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15,
    ];
    proof {
        reveal(spec_window_tbl64_ok);
    }
    tbl
}

#[inline(always)]
fn point_dbl4_mont64(acc: &P256Point64) -> (out: P256Point64)
    ensures
        spec_jacobian64_wf(&out),
        spec_on_p256_mont64(acc) ==> (
            spec_on_p256_mont64(&out)
            && spec_mont64_to_affine(&out) == spec_p256_dbl4(spec_mont64_to_affine(acc))
        ),
{
    let d1 = point_double_mont64(acc);
    let d2 = point_double_mont64(&d1);
    let d3 = point_double_mont64(&d2);
    let d4 = point_double_mont64(&d3);
    proof {
        reveal(spec_p256_dbl4);
    }
    d4
}

/// Constant-time 4-bit windowed scalar multiplication `[k] * P` and conversion to affine `(x, y)`,
/// executing on 4x64-bit Montgomery limbs (`point_double_mont64` + 16-entry stack table + `p256_fp_inv_mont64`).
#[inline(never)]
/// @ct_contract(id = P256PointScalarMulAffine, exit_pub(sret))
pub fn point_scalar_mul_affine(pt: &P256Point, k: &U256) -> (res: (U256, U256))
    ensures
        spec_u256_val(&res.0) < spec_p256_p(),
        spec_u256_val(&res.1) < spec_p256_p(),
        spec_on_p256_jacobian(pt) ==> (
            (spec_u256_val(&res.0), spec_u256_val(&res.1))
                == spec_affine_coords(spec_p256_scalar_mul(spec_u256_val(k), spec_jac_to_affine(pt)))
            && spec_affine_wf(spec_p256_scalar_mul(spec_u256_val(k), spec_jac_to_affine(pt)))
            && ((spec_u256_val(&res.0) == 0 && spec_u256_val(&res.1) == 0)
                <==> (spec_p256_scalar_mul(spec_u256_val(k), spec_jac_to_affine(pt))
                    == P256Affine::Infinity))
            && (spec_p256_scalar_mul(spec_u256_val(k), spec_jac_to_affine(pt))
                != P256Affine::Infinity
                ==> spec_on_p256_affine(spec_u256_val(&res.0), spec_u256_val(&res.1)))
        ),
{
    let tbl = build_window_tbl64(pt);
    proof {
        lemma_u256_nibble_at(k, 63);
    }
    let top_nib: u64 = ((k[7] >> 28u32) & 0xfu32) as u64;
    proof {
        lemma_window_tbl64_index(pt, &tbl, top_nib);
    }
    let mut acc = select_window_point64_ct(&tbl, top_nib);
    proof {
        if spec_on_p256_jacobian(pt) {
            assert(spec_mont64_to_affine(&acc)
                == spec_p256_window_mul_steps(spec_u256_val(k), spec_jac_to_affine(pt), 1));
        }
    }

    let mut step: usize = 1;
    while step < 64
        invariant
            1 <= step <= 64,
            spec_jacobian64_wf(&acc),
            spec_window_tbl64_ok(pt, &tbl),
            spec_on_p256_jacobian(pt) ==> (
                spec_on_p256_mont64(&acc)
                && spec_mont64_to_affine(&acc)
                    == spec_p256_window_mul_steps(
                        spec_u256_val(k),
                        spec_jac_to_affine(pt),
                        step as nat,
                    )
            ),
        decreases 64 - step,
    {
        let win: usize = 63 - step;
        proof {
            lemma_u256_nibble_at(k, win);
        }
        let word_idx: usize = win / 8;
        let shift32: u32 = ((win % 8) * 4) as u32;
        let kw: u32 = k[word_idx];
        let nib: u64 = ((kw >> shift32) & 0xfu32) as u64;
        proof {
            lemma_window_tbl64_index(pt, &tbl, nib);
        }

        let d4 = point_dbl4_mont64(&acc);
        let sel = select_window_point64_ct(&tbl, nib);
        let next = point_add_mont64(&d4, &sel);
        proof {
            if spec_on_p256_jacobian(pt) {
                let next_steps: nat = (step + 1) as nat;
                assert(next_steps > 1 && ((next_steps - 1) as nat) == (step as nat));
                assert(((64 - next_steps) as nat) == (win as nat));
                assert(spec_mont64_to_affine(&next)
                    == spec_p256_window_mul_steps(
                        spec_u256_val(k),
                        spec_jac_to_affine(pt),
                        next_steps,
                    ));
            }
        }
        acc = next;
        step += 1;
    }
    proof {
        if spec_on_p256_jacobian(pt) {
            lemma_u256_val_bound(k);
            lemma_jac_on_p256_implies_affine_wf(pt);
            lemma_p256_window_mul_eq_scalar_mul(spec_u256_val(k), spec_jac_to_affine(pt));
        }
    }
    project_mont64_to_affine(&acc)
}

/// Verify that an affine coordinate pair `(qx, qy)` satisfies `qx < p`, `qy < p`,
/// and `qy^2 == qx^3 - 3*qx + b (mod p)` (FIPS 186-5 / SEC1 §4.1.4 public-key validation).
#[verifier::rlimit(20)]
pub fn p256_is_on_curve_affine(qx: &U256, qy: &U256) -> (ok: bool)
    ensures
        ok <==> spec_on_p256_affine(spec_u256_val(qx), spec_u256_val(qy)),
{
    let p = p256_p();
    let b = p256_b();
    proof {
        lemma_p256_constants_facts();
        lemma_u256_val_bound(qx);
        lemma_u256_val_bound(qy);
    }
    let (_, bx) = u256_sub_raw(qx, &p);
    let (_, by) = u256_sub_raw(qy, &p);
    if bx == 0 || by == 0 {
        proof {
            if bx == 0 {
                assert(spec_u256_val(qx) >= spec_p256_p());
            } else {
                assert(spec_u256_val(qy) >= spec_p256_p());
            }
        }
        return false;
    }
    proof {
        assert(spec_u256_val(qx) < spec_p256_p());
        assert(spec_u256_val(qy) < spec_p256_p());
    }
    let y2 = p256_fp_mul_mod(qy, qy);
    let x2 = p256_fp_mul_mod(qx, qx);
    let x3 = p256_fp_mul_mod(&x2, qx);
    let two_x = u256_add_mod(qx, qx, &p);
    let three_x = u256_add_mod(&two_x, qx, &p);
    let x3_minus_3x = u256_sub_mod(&x3, &three_x, &p);
    let rhs = u256_add_mod(&x3_minus_3x, &b, &p);
    let ok = u256_eq(&y2, &rhs);
    proof {
        let pv = spec_p256_p() as int;
        let xv = spec_u256_val(qx) as int;
        let yv = spec_u256_val(qy) as int;
        let bv = spec_p256_b() as int;
        let x3v = spec_u256_val(&x3) as int;
        let txv = spec_u256_val(&two_x) as int;
        let thx = spec_u256_val(&three_x) as int;
        let sub_v = spec_u256_val(&x3_minus_3x) as int;
        let rhs_v = spec_u256_val(&rhs) as int;

        let q_x2 = (xv * xv) / pv;
        let r_x2 = (xv * xv) % pv;
        assert(xv * xv == q_x2 * pv + r_x2) by (nonlinear_arith)
            requires
                pv > 0,
                q_x2 == (xv * xv) / pv,
                r_x2 == (xv * xv) % pv,
        ;
        let q_x3 = (r_x2 * xv) / pv;
        assert(r_x2 * xv == q_x3 * pv + x3v) by (nonlinear_arith)
            requires
                pv > 0,
                q_x3 == (r_x2 * xv) / pv,
                x3v == (r_x2 * xv) % pv,
        ;
        let q_2x = (2 * xv) / pv;
        assert(2 * xv == q_2x * pv + txv) by (nonlinear_arith)
            requires
                pv > 0,
                q_2x == (2 * xv) / pv,
                txv == (2 * xv) % pv,
        ;
        let q_3x = (txv + xv) / pv;
        assert(txv + xv == q_3x * pv + thx) by (nonlinear_arith)
            requires
                pv > 0,
                q_3x == (txv + xv) / pv,
                thx == (txv + xv) % pv,
        ;
        let q_sub = (sub_v + thx) / pv;
        assert(sub_v + thx == q_sub * pv + x3v) by (nonlinear_arith)
            requires
                pv > 0,
                q_sub == (sub_v + thx) / pv,
                (sub_v + thx) % pv == x3v,
                0 <= x3v < pv,
        ;
        let q_rhs = (sub_v + bv) / pv;
        assert(sub_v + bv == q_rhs * pv + rhs_v) by (nonlinear_arith)
            requires
                pv > 0,
                q_rhs == (sub_v + bv) / pv,
                rhs_v == (sub_v + bv) % pv,
        ;
        assert((xv * xv) * xv == q_x2 * xv * pv + r_x2 * xv) by (nonlinear_arith)
            requires
                xv * xv == q_x2 * pv + r_x2,
        ;
        assert((pv - 3) * xv == pv * xv - 3 * xv) by (nonlinear_arith);
        let target_poly = xv * xv * xv + (pv - 3) * xv + bv;
        let kw = q_x2 * xv + q_x3 - q_sub - q_2x - q_3x + q_rhs + xv;
        assert(
            kw * pv
                == q_x2 * xv * pv
                    + q_x3 * pv
                    - q_sub * pv
                    - q_2x * pv
                    - q_3x * pv
                    + q_rhs * pv
                    + pv * xv
        ) by (nonlinear_arith)
            requires
                kw == q_x2 * xv + q_x3 - q_sub - q_2x - q_3x + q_rhs + xv,
        ;
        assert(target_poly - rhs_v == kw * pv);
        lemma_mod_small_int(rhs_v, pv);
        lemma_mod_congruent_eq(rhs_v, target_poly, kw, pv);
    }
    ok
}

/// Canonical modular inverse in the scalar prime field `F_n` (`a^(n - 2) mod n`, `0 -> 0`).
pub open spec fn spec_fn_inv(a: nat) -> nat {
    let n = spec_p256_n();
    spec_pow_mod(a % n, (n - 2) as nat, n)
}

pub proof fn lemma_fn_inv_props(a: nat)
    ensures
        spec_fn_inv(a) < spec_p256_n(),
        a % spec_p256_n() != 0 ==> (a * spec_fn_inv(a)) % spec_p256_n() == 1,
        spec_fn_inv(0) == 0,
{
    lemma_p256_constants_facts();
    let n = spec_p256_n();
    let ar = a % n;
    lemma_mod_idem_nat(a, n);
    lemma_pow_mod_bound(ar, (n - 2) as nat, n);
    if ar != 0 {
        lemma_p256_n_is_prime();
        lemma_fermat_little(n, ar);
        lemma_mod_idem_nat(spec_fn_inv(a), n);
        lemma_mod_mul_nat(a, ar, spec_fn_inv(a), spec_fn_inv(a), n);
    }
    lemma_mod_small_int(0, n as int);
    assert(0nat % n == 0);
    let nm2 = (n - 2) as nat;
    let nm3 = (n - 3) as nat;
    lemma_pow_mod_eq_pow(0, nm2, n);
    assert(nm2 == 1 + nm3);
    assert(spec_pow(0, nm2) == 0 * spec_pow(0, nm3));
    assert(0nat * spec_pow(0, nm3) == 0);
}


} // verus!
