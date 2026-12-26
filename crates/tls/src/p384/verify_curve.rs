//! NIST P-384 Jacobian/Montgomery point operations, Shamir multiplication, and DER integer decoding.

use vstd::prelude::*;

use super::verify_arith::*;
#[cfg(verus_only)]
use super::verify_ecdsa::*;
#[cfg(verus_only)]
use super::verify_group::*;

verus! {

#[cfg(verus_only)]
use crate::math::{lemma_mod_congruent_eq, lemma_mod_small_int, lemma_mont_to_eval};


#[derive(Clone, Copy)]
pub struct P384Point {
    pub x: U384,
    pub y: U384,
    pub z: U384,
}

/// Mathematical Jacobian coordinates `(X, Y, Z)` over `F_p` (standard non-Montgomery domain).
pub struct P384JacSpec {
    pub x: nat,
    pub y: nat,
    pub z: nat,
}

/// Canonical limb-bound invariant `x < p && y < p && z < p` for a Montgomery Jacobian point.
pub open spec fn spec_p384_jacobian_wf(pt: &P384Point) -> bool {
    let p = spec_p384_p();
    spec_u384_val(&pt.x) < p && spec_u384_val(&pt.y) < p && spec_u384_val(&pt.z) < p
}

/// Standard (non-Montgomery) coordinates `(X, Y, Z)` represented by a Montgomery `P384Point`.
pub open spec fn spec_p384_point_std(pt: &P384Point) -> P384JacSpec {
    P384JacSpec {
        x: spec_p384_unmont(spec_u384_val(&pt.x)),
        y: spec_p384_unmont(spec_u384_val(&pt.y)),
        z: spec_p384_unmont(spec_u384_val(&pt.z)),
    }
}

/// Correspondence predicate stating `pt` encodes `(s.x * R mod p, s.y * R mod p, s.z * R mod p)`
/// with canonical standard coordinates `s.x, s.y, s.z < p`.
#[verifier::opaque]
pub open spec fn spec_p384_point_matches_std(pt: &P384Point, s: P384JacSpec) -> bool {
    let p = spec_p384_p();
    let r = pow_384();
    s.x < p
        && s.y < p
        && s.z < p
        && spec_u384_val(&pt.x) == (s.x * r) % p
        && spec_u384_val(&pt.y) == (s.y * r) % p
        && spec_u384_val(&pt.z) == (s.z * r) % p
}

/// Jacobian Weierstrass curve-membership predicate on NIST P-384 (`a = -3`):
/// either `Z == 0` (point at infinity) or `Y^2 == X^3 + (p - 3) * X * Z^4 + b * Z^6 (mod p)`.
#[verifier::opaque]
pub open spec fn spec_on_p384_jacobian_vals(x: nat, y: nat, z: nat) -> bool {
    let p = spec_p384_p();
    let z2 = z * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    z == 0
        || ((y * y) % p)
            == ((x * x * x + ((p - 3) as nat) * x * z4 + spec_p384_b() * z6) % p)
}

#[verifier::opaque]
pub open spec fn spec_p384_curve_err_int(x: int, y: int, z: int) -> int {
    let b = spec_p384_b() as int;
    let z2 = z * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    y * y - (x * x * x - 3 * x * z4 + b * z6)
}

/// Standard-domain NIST P-384 Jacobian point doubling modulo `p`.
#[verifier::opaque]
pub open spec fn spec_p384_jac_double(pt: P384JacSpec) -> P384JacSpec {
    let p = spec_p384_p();
    let pi = p as int;
    let x1 = (pt.x % p) as int;
    let y1 = (pt.y % p) as int;
    let z1 = (pt.z % p) as int;
    if z1 == 0 || y1 == 0 {
        P384JacSpec { x: 1, y: 1, z: 0 }
    } else {
        let m = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
        let s = 4 * x1 * y1 * y1;
        let x3 = (m * m - 2 * s) % pi;
        let y3 = (m * (s - x3) - 8 * y1 * y1 * y1 * y1) % pi;
        let z3 = (2 * y1 * z1) % pi;
        P384JacSpec { x: x3 as nat, y: y3 as nat, z: z3 as nat }
    }
}

/// Standard-domain NIST P-384 Jacobian point addition modulo `p`.
#[verifier::opaque]
pub open spec fn spec_p384_jac_add(p1: P384JacSpec, p2: P384JacSpec) -> P384JacSpec {
    let p = spec_p384_p();
    let pi = p as int;
    let x1 = (p1.x % p) as int;
    let y1 = (p1.y % p) as int;
    let z1 = (p1.z % p) as int;
    let x2 = (p2.x % p) as int;
    let y2 = (p2.y % p) as int;
    let z2 = (p2.z % p) as int;
    if z1 == 0 {
        P384JacSpec { x: x2 as nat, y: y2 as nat, z: z2 as nat }
    } else if z2 == 0 {
        P384JacSpec { x: x1 as nat, y: y1 as nat, z: z1 as nat }
    } else {
        let u1 = (x1 * z2 * z2) % pi;
        let u2 = (x2 * z1 * z1) % pi;
        let s1 = (y1 * z2 * z2 * z2) % pi;
        let s2 = (y2 * z1 * z1 * z1) % pi;
        if u1 == u2 {
            if s1 == s2 {
                spec_p384_jac_double(p1)
            } else {
                P384JacSpec { x: 1, y: 1, z: 0 }
            }
        } else {
            let h = u2 - u1;
            let r = s2 - s1;
            let v = u1 * h * h;
            let x3 = (r * r - h * h * h - 2 * v) % pi;
            let y3 = (r * (v - x3) - s1 * h * h * h) % pi;
            let z3 = (z1 * z2 * h) % pi;
            P384JacSpec { x: x3 as nat, y: y3 as nat, z: z3 as nat }
        }
    }
}

/// Shamir's dual scalar-multiplication loop across `steps` MSB-first iterations (`0 <= steps <= 384`).
#[verifier::opaque]
pub open spec fn spec_p384_shamir_loop(
    g: P384JacSpec,
    u1: nat,
    q: P384JacSpec,
    u2: nat,
    steps: nat,
) -> P384JacSpec
    decreases steps,
{
    if steps == 0 || steps > 384 {
        P384JacSpec { x: 1, y: 1, z: 0 }
    } else {
        let prev = spec_p384_shamir_loop(g, u1, q, u2, (steps - 1) as nat);
        let bit_pos = (384 - steps) as nat;
        let d = spec_p384_jac_double(prev);
        let after_g = if spec_p384_nat_bit(u1, bit_pos) != 0 {
            spec_p384_jac_add(d, g)
        } else {
            d
        };
        if spec_p384_nat_bit(u2, bit_pos) != 0 {
            spec_p384_jac_add(after_g, q)
        } else {
            after_g
        }
    }
}

/// Standard-domain specification of Shamir's dual scalar multiplication returning affine `X`
/// (`(X_jac * (Z_jac^(p - 2))^2) mod p`), or `None` if the resulting Jacobian point has `Z == 0`.
#[verifier::opaque]
pub open spec fn spec_p384_shamir_x(
    gx: nat,
    gy: nat,
    u1: nat,
    qx: nat,
    qy: nat,
    u2: nat,
) -> Option<nat> {
    let p = spec_p384_p();
    let g = P384JacSpec { x: gx % p, y: gy % p, z: 1 };
    let q = P384JacSpec { x: qx % p, y: qy % p, z: 1 };
    let acc = spec_p384_shamir_loop(g, u1, q, u2, 384);
    if acc.z == 0 {
        None
    } else {
        let z_inv = spec_p384_pow_mod(acc.z, (p - 2) as nat, p);
        Some((acc.x * z_inv * z_inv) % p)
    }
}

pub(crate) proof fn lemma_int_mod_idemp(a: int, m: int)
    requires
        m > 0,
    ensures
        0 <= a % m < m,
        (a % m) % m == a % m,
{
    vstd::arithmetic::div_mod::lemma_mod_bound(a, m);
    lemma_mod_small_int(a % m, m);
}

pub(crate) proof fn lemma_int_add_mod_congr(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 + b1) % m == (a2 + b2) % m,
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a1, b1, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a2, b2, m);
}

pub(crate) proof fn lemma_int_sub_mod_congr(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 - b1) % m == (a2 - b2) % m,
{
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(a1, b1, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(a2, b2, m);
}

pub(crate) proof fn lemma_int_mul_mod_congr(a1: int, a2: int, b1: int, b2: int, m: int)
    requires
        m > 0,
        a1 % m == a2 % m,
        b1 % m == b2 % m,
    ensures
        (a1 * b1) % m == (a2 * b2) % m,
{
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(a1, b1, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(a2, b2, m);
}

pub(crate) proof fn lemma_int_mod_eq_iff_sub_mod_zero(lhs: int, rhs: int, m: int)
    requires
        m > 0,
    ensures
        (lhs % m == rhs % m) <==> ((lhs - rhs) % m == 0),
{
    lemma_mod_small_int(0, m);
    if lhs % m == rhs % m {
        lemma_int_sub_mod_congr(lhs, rhs, rhs, rhs, m);
        assert(rhs - rhs == 0);
    }
    if (lhs - rhs) % m == 0 {
        lemma_int_add_mod_congr(lhs - rhs, 0, rhs, rhs, m);
        assert((lhs - rhs) + rhs == lhs);
        assert(0 + rhs == rhs);
    }
}

pub(crate) proof fn lemma_on_p384_jacobian_iff_err(x: nat, y: nat, z: nat)
    ensures
        spec_on_p384_jacobian_vals(x, y, z)
            <==> (z == 0 || spec_p384_curve_err_int(x as int, y as int, z as int) % (spec_p384_p() as int) == 0),
{
    reveal(spec_on_p384_jacobian_vals);
    reveal(spec_p384_curve_err_int);
    lemma_p384_constants_facts();
    if z != 0 {
        let p = spec_p384_p();
        let pi = p as int;
        let b = spec_p384_b();
        let bi = b as int;
        let xi = x as int;
        let yi = y as int;
        let z2 = z * z;
        let z4 = z2 * z2;
        let z6 = z4 * z2;
        let z4i = z4 as int;
        let z6i = z6 as int;
        assert(z4i == (z as int) * (z as int) * ((z as int) * (z as int))) by {
            assert((z2 as int) == (z as int) * (z as int));
            assert((z4 as int) == (z2 as int) * (z2 as int));
        };
        assert(z6i == z4i * ((z as int) * (z as int))) by {
            assert((z2 as int) == (z as int) * (z as int));
            assert((z6 as int) == (z4 as int) * (z2 as int));
        };
        let lhs_nat: nat = y * y;
        let rhs_nat: nat = x * x * x + ((p - 3) as nat) * x * z4 + b * z6;
        let lhs_int: int = yi * yi;
        let rhs_int: int = xi * xi * xi - 3 * xi * z4i + bi * z6i;
        assert((lhs_nat as int) == lhs_int);
        assert((((p - 3) as nat) as int) == pi - 3);
        assert((((p - 3) as nat) * x * z4) as int == (pi - 3) * xi * z4i);
        assert((rhs_nat as int) == xi * xi * xi + (pi - 3) * xi * z4i + bi * z6i);
        assert((rhs_nat as int) - rhs_int == (xi * z4i) * pi) by (nonlinear_arith)
            requires
                (rhs_nat as int) == xi * xi * xi + (pi - 3) * xi * z4i + bi * z6i,
                rhs_int == xi * xi * xi - 3 * xi * z4i + bi * z6i,
        ;
        lemma_mod_congruent_eq(rhs_int, rhs_nat as int, xi * z4i, pi);
        vstd::arithmetic::div_mod::lemma_mod_bound(lhs_int, pi);
        vstd::arithmetic::div_mod::lemma_mod_bound(rhs_nat as int, pi);
        assert(((lhs_nat % p) as int) == lhs_int % pi);
        assert(((rhs_nat % p) as int) == (rhs_nat as int) % pi);
        lemma_int_mod_eq_iff_sub_mod_zero(lhs_int, rhs_int, pi);
        assert(spec_p384_curve_err_int(xi, yi, z as int) == lhs_int - rhs_int);
    }
}

pub(crate) proof fn lemma_curve_err_mod_congr(x1: int, y1: int, z1: int, x2: int, y2: int, z2: int)
    requires
        x1 % (spec_p384_p() as int) == x2 % (spec_p384_p() as int),
        y1 % (spec_p384_p() as int) == y2 % (spec_p384_p() as int),
        z1 % (spec_p384_p() as int) == z2 % (spec_p384_p() as int),
    ensures
        spec_p384_curve_err_int(x1, y1, z1) % (spec_p384_p() as int)
            == spec_p384_curve_err_int(x2, y2, z2) % (spec_p384_p() as int),
{
    reveal(spec_p384_curve_err_int);
    lemma_p384_constants_facts();
    let pi = spec_p384_p() as int;
    let bi = spec_p384_b() as int;
    lemma_int_mul_mod_congr(y1, y2, y1, y2, pi);
    lemma_int_mul_mod_congr(x1, x2, x1, x2, pi);
    lemma_int_mul_mod_congr(x1 * x1, x2 * x2, x1, x2, pi);
    lemma_int_mul_mod_congr(z1, z2, z1, z2, pi);
    let z1_2 = z1 * z1;
    let z2_2 = z2 * z2;
    lemma_int_mul_mod_congr(z1_2, z2_2, z1_2, z2_2, pi);
    let z1_4 = z1_2 * z1_2;
    let z2_4 = z2_2 * z2_2;
    lemma_int_mul_mod_congr(z1_4, z2_4, z1_2, z2_2, pi);
    let z1_6 = z1_4 * z1_2;
    let z2_6 = z2_4 * z2_2;
    lemma_int_mul_mod_congr(3, 3, x1, x2, pi);
    lemma_int_mul_mod_congr(3 * x1, 3 * x2, z1_4, z2_4, pi);
    lemma_int_mul_mod_congr(bi, bi, z1_6, z2_6, pi);
    lemma_int_sub_mod_congr(x1 * x1 * x1, x2 * x2 * x2, 3 * x1 * z1_4, 3 * x2 * z2_4, pi);
    lemma_int_add_mod_congr(
        x1 * x1 * x1 - 3 * x1 * z1_4,
        x2 * x2 * x2 - 3 * x2 * z2_4,
        bi * z1_6,
        bi * z2_6,
        pi,
    );
    lemma_int_sub_mod_congr(
        y1 * y1,
        y2 * y2,
        x1 * x1 * x1 - 3 * x1 * z1_4 + bi * z1_6,
        x2 * x2 * x2 - 3 * x2 * z2_4 + bi * z2_6,
        pi,
    );
}

pub(crate) proof fn lemma_on_p384_jacobian_mod_reduce(x: nat, y: nat, z: nat)
    requires
        spec_on_p384_jacobian_vals(x, y, z),
    ensures
        spec_on_p384_jacobian_vals(
            x % spec_p384_p(),
            y % spec_p384_p(),
            z % spec_p384_p(),
        ),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let xr = x % p;
    let yr = y % p;
    let zr = z % p;
    lemma_on_p384_jacobian_iff_err(x, y, z);
    lemma_on_p384_jacobian_iff_err(xr, yr, zr);
    if zr != 0 {
        assert(z != 0) by {
            lemma_mod_small_int(0, pi);
        };
        lemma_int_mod_idemp(x as int, pi);
        lemma_int_mod_idemp(y as int, pi);
        lemma_int_mod_idemp(z as int, pi);
        lemma_curve_err_mod_congr(xr as int, yr as int, zr as int, x as int, y as int, z as int);
    }
}

pub proof fn lemma_on_p384_affine_to_jacobian(x: nat, y: nat)
    requires
        spec_on_p384_affine(x, y),
    ensures
        spec_on_p384_jacobian_vals(x % spec_p384_p(), y % spec_p384_p(), 1),
        spec_on_p384_jacobian_vals(x, y, 1),
{
    reveal(spec_on_p384_jacobian_vals);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    lemma_mod_small_int(x as int, p as int);
    lemma_mod_small_int(y as int, p as int);
    assert(1nat * 1nat == 1nat);
    assert((((p - 3) as nat) * x) * 1nat == ((p - 3) as nat) * x);
    assert(spec_p384_b() * 1nat == spec_p384_b());
}

#[verifier::rlimit(30)]
proof fn lemma_jac_double_poly_identity(x1: int, y1: int, z1: int)
    ensures
        ({
            let m = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
            let s = 4 * x1 * y1 * y1;
            let x3 = m * m - 2 * s;
            let y3 = m * (s - x3) - 8 * y1 * y1 * y1 * y1;
            let z3 = 2 * y1 * z1;
            let y2 = y1 * y1;
            let y6 = y2 * y2 * y2;
            spec_p384_curve_err_int(x3, y3, z3) == 64 * y6 * spec_p384_curve_err_int(x1, y1, z1)
        }),
{
    reveal(spec_p384_curve_err_int);
    let b = spec_p384_b() as int;
    let x1_2 = x1 * x1;
    let x1_3 = x1_2 * x1;
    let y2 = y1 * y1;
    let y4 = y2 * y2;
    let y6 = y4 * y2;
    let z2 = z1 * z1;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    let m = 3 * (x1 - z2) * (x1 + z2);
    let s = 4 * x1 * y2;
    let x3 = m * m - 2 * s;
    assert(8 * y1 * y1 * y1 * y1 == 8 * y4) by (nonlinear_arith)
        requires
            y2 == y1 * y1,
            y4 == y2 * y2,
    ;
    assert(4 * x1 * y1 * y1 == s) by (nonlinear_arith)
        requires
            y2 == y1 * y1,
            s == 4 * x1 * y2,
    ;
    let y3 = m * (s - x3) - 8 * y4;
    let z3 = 2 * y1 * z1;
    let z3_2 = z3 * z3;
    let z3_4 = z3_2 * z3_2;
    let z3_6 = z3_4 * z3_2;

    assert(m == 3 * x1_2 - 3 * z4) by (nonlinear_arith)
        requires
            x1_2 == x1 * x1,
            z4 == z2 * z2,
            m == 3 * (x1 - z2) * (x1 + z2),
    ;
    let w = s - x3;
    let w2 = w * w;
    let mw = m * w;
    assert(m * m == 3 * s - w);
    assert(y3 * y3 == mw * mw - 16 * y4 * mw + 64 * y4 * y4) by (nonlinear_arith)
        requires
            y3 == mw - 8 * y4,
    ;
    assert(mw * mw == (m * m) * w2) by (nonlinear_arith)
        requires
            mw == m * w,
            w2 == w * w,
    ;
    assert((3 * s - w) * w2 == 3 * s * w2 - w * w2) by (nonlinear_arith);
    assert(mw * mw == 3 * s * w2 - w * w2);
    assert(x3 * x3 * x3 == s * s * s - 3 * s * s * w + 3 * s * w2 - w * w2) by (nonlinear_arith)
        requires
            x3 == s - w,
            w2 == w * w,
    ;
    let s2 = s * s;
    let s3 = s2 * s;
    assert(s * s * s == s3 && 3 * s * s * w == 3 * s2 * w) by (nonlinear_arith)
        requires
            s2 == s * s,
            s3 == s2 * s,
    ;
    assert(3 * s2 * w - s3 == 2 * s3 - 3 * s2 * x3) by (nonlinear_arith)
        requires
            w == s - x3,
            s3 == s2 * s,
    ;
    assert(y3 * y3 - x3 * x3 * x3 == 2 * s3 - 3 * s2 * x3 - 16 * y4 * mw + 64 * y4 * y4);

    assert(z3_2 == 4 * y2 * z2) by (nonlinear_arith)
        requires
            z3 == 2 * y1 * z1,
            z3_2 == z3 * z3,
            y2 == y1 * y1,
            z2 == z1 * z1,
    ;
    assert(z3_4 == 16 * y4 * z4) by (nonlinear_arith)
        requires
            z3_2 == 4 * y2 * z2,
            z3_4 == z3_2 * z3_2,
            y4 == y2 * y2,
            z4 == z2 * z2,
    ;
    assert(z3_6 == 64 * y6 * z6) by (nonlinear_arith)
        requires
            z3_4 == 16 * y4 * z4,
            z3_2 == 4 * y2 * z2,
            z3_6 == z3_4 * z3_2,
            y6 == y4 * y2,
            z6 == z4 * z2,
    ;
    assert(s2 == 16 * x1_2 * y4) by (nonlinear_arith)
        requires
            s == 4 * x1 * y2,
            s2 == s * s,
            x1_2 == x1 * x1,
            y4 == y2 * y2,
    ;
    assert(2 * s3 == 128 * x1_3 * y6) by (nonlinear_arith)
        requires
            s == 4 * x1 * y2,
            s2 == 16 * x1_2 * y4,
            s3 == s2 * s,
            x1_3 == x1_2 * x1,
            y6 == y4 * y2,
    ;
    let y4_16 = 16 * y4;
    let t_s3 = 8 * x1_3 * y2;
    let t_s2x3 = 3 * x1_2 * x3;
    let t_z4 = 3 * x3 * z4;
    let t_bz6 = 4 * b * y2 * z6;
    assert(128 * x1_3 * y6 == y4_16 * t_s3) by (nonlinear_arith)
        requires
            y6 == y4 * y2,
            y4_16 == 16 * y4,
            t_s3 == 8 * x1_3 * y2,
    ;
    assert(3 * s2 * x3 == y4_16 * t_s2x3) by (nonlinear_arith)
        requires
            s2 == 16 * x1_2 * y4,
            y4_16 == 16 * y4,
            t_s2x3 == 3 * x1_2 * x3,
    ;
    assert(64 * y4 * y4 == y4_16 * (4 * y4)) by (nonlinear_arith)
        requires
            y4_16 == 16 * y4,
    ;
    assert(3 * x3 * z3_4 == y4_16 * t_z4) by (nonlinear_arith)
        requires
            z3_4 == 16 * y4 * z4,
            y4_16 == 16 * y4,
            t_z4 == 3 * x3 * z4,
    ;
    assert(b * z3_6 == y4_16 * t_bz6) by (nonlinear_arith)
        requires
            z3_6 == 64 * y6 * z6,
            y6 == y4 * y2,
            y4_16 == 16 * y4,
            t_bz6 == 4 * b * y2 * z6,
    ;
    let e1 = y2 - (x1_3 - 3 * x1 * z4 + b * z6);
    let inner = t_s3 - t_s2x3 - mw + 4 * y4 + t_z4 - t_bz6;
    let e3 = y3 * y3 - (x3 * x3 * x3 - 3 * x3 * z3_4 + b * z3_6);
    assert(e3 == y4_16 * t_s3 - y4_16 * t_s2x3 - y4_16 * mw + y4_16 * (4 * y4) + y4_16 * t_z4 - y4_16 * t_bz6);
    assert(
        y4_16 * t_s3 - y4_16 * t_s2x3 - y4_16 * mw + y4_16 * (4 * y4) + y4_16 * t_z4 - y4_16 * t_bz6
            == y4_16 * (t_s3 - t_s2x3 - mw + 4 * y4 + t_z4 - t_bz6)
    ) by (nonlinear_arith);
    assert(e3 == y4_16 * inner);
    let ms = m * s;
    let x13y2 = x1_3 * y2;
    let x1y2z4 = x1 * y2 * z4;
    assert(t_s3 == 8 * x13y2) by (nonlinear_arith)
        requires
            t_s3 == 8 * x1_3 * y2,
            x13y2 == x1_3 * y2,
    ;
    assert(-t_s2x3 - mw + t_z4 == -ms) by (nonlinear_arith)
        requires
            ms == m * s,
            m == 3 * x1_2 - 3 * z4,
            mw == m * w,
            w == s - x3,
            t_s2x3 == 3 * x1_2 * x3,
            t_z4 == 3 * x3 * z4,
    ;
    assert(ms == 12 * x13y2 - 12 * x1y2z4) by (nonlinear_arith)
        requires
            ms == m * s,
            m == 3 * x1_2 - 3 * z4,
            s == 4 * x1 * y2,
            x1_3 == x1_2 * x1,
            x13y2 == x1_3 * y2,
            x1y2z4 == x1 * y2 * z4,
    ;
    assert(4 * y2 * e1 == 4 * y4 - 4 * x13y2 + 12 * x1y2z4 - t_bz6) by (nonlinear_arith)
        requires
            e1 == y2 - (x1_3 - 3 * x1 * z4 + b * z6),
            y4 == y2 * y2,
            x13y2 == x1_3 * y2,
            x1y2z4 == x1 * y2 * z4,
            t_bz6 == 4 * b * y2 * z6,
    ;
    assert(inner == 4 * y2 * e1);
    assert(y4_16 * (4 * y2 * e1) == 64 * y6 * e1) by (nonlinear_arith)
        requires
            y4_16 == 16 * y4,
            y6 == y4 * y2,
    ;
    assert(y2 * y2 * y2 == y6) by (nonlinear_arith)
        requires
            y4 == y2 * y2,
            y6 == y4 * y2,
    ;
    assert(spec_p384_curve_err_int(x1, y1, z1) == e1);
    assert(spec_p384_curve_err_int(x3, y3, z3) == e3);
}

/// Proof that Jacobian point doubling preserves NIST P-384 curve membership.
pub proof fn lemma_p384_jac_double_on_curve(pt: P384JacSpec)
    requires
        spec_on_p384_jacobian_vals(pt.x, pt.y, pt.z),
    ensures
        ({
            let out = spec_p384_jac_double(pt);
            out.x < spec_p384_p()
                && out.y < spec_p384_p()
                && out.z < spec_p384_p()
                && spec_on_p384_jacobian_vals(out.x, out.y, out.z)
        }),
{
    reveal(spec_p384_jac_double);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let xr = pt.x % p;
    let yr = pt.y % p;
    let zr = pt.z % p;
    let x1 = xr as int;
    let y1 = yr as int;
    let z1 = zr as int;
    let out = spec_p384_jac_double(pt);
    if z1 == 0 || y1 == 0 {
        reveal(spec_on_p384_jacobian_vals);
    } else {
        lemma_on_p384_jacobian_mod_reduce(pt.x, pt.y, pt.z);
        lemma_on_p384_jacobian_iff_err(xr, yr, zr);
        let m = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
        let s = 4 * x1 * y1 * y1;
        let x3_raw = m * m - 2 * s;
        let x3 = x3_raw % pi;
        let y3_red = m * (s - x3) - 8 * y1 * y1 * y1 * y1;
        let y3 = y3_red % pi;
        let z3_raw = 2 * y1 * z1;
        let z3 = z3_raw % pi;
        let y3_raw = m * (s - x3_raw) - 8 * y1 * y1 * y1 * y1;

        lemma_int_mod_idemp(x3_raw, pi);
        lemma_int_mod_idemp(y3_red, pi);
        lemma_int_mod_idemp(z3_raw, pi);
        assert((out.x as int) == x3 && (out.y as int) == y3 && (out.z as int) == z3);

        lemma_int_sub_mod_congr(s, s, x3, x3_raw, pi);
        lemma_int_mul_mod_congr(m, m, s - x3, s - x3_raw, pi);
        lemma_int_sub_mod_congr(
            m * (s - x3),
            m * (s - x3_raw),
            8 * y1 * y1 * y1 * y1,
            8 * y1 * y1 * y1 * y1,
            pi,
        );
        assert(y3 % pi == y3_raw % pi);
        lemma_curve_err_mod_congr(x3, y3, z3, x3_raw, y3_raw, z3_raw);
        lemma_jac_double_poly_identity(x1, y1, z1);
        let e1 = spec_p384_curve_err_int(x1, y1, z1);
        let y2 = y1 * y1;
        let coef = 64 * (y2 * y2 * y2);
        assert(e1 % pi == 0);
        lemma_mod_small_int(0, pi);
        lemma_int_mul_mod_congr(coef, coef, e1, 0, pi);
        assert(coef * 0 == 0);
        assert(spec_p384_curve_err_int(x3, y3, z3) % pi == 0);
        lemma_on_p384_jacobian_iff_err(out.x, out.y, out.z);
    }
}

#[verifier::rlimit(30)]
proof fn lemma_jac_add_poly_identity(x1: int, y1: int, z1: int, x2: int, y2: int, z2: int)
    ensures
        ({
            let u1 = x1 * z2 * z2;
            let u2 = x2 * z1 * z1;
            let s1 = y1 * z2 * z2 * z2;
            let s2 = y2 * z1 * z1 * z1;
            let h = u2 - u1;
            let r = s2 - s1;
            let v = u1 * h * h;
            let x3 = r * r - h * h * h - 2 * v;
            let y3 = r * (v - x3) - s1 * h * h * h;
            let z3 = z1 * z2 * h;
            let z1_2 = z1 * z1;
            let z1_6 = z1_2 * z1_2 * z1_2;
            let z2_2 = z2 * z2;
            let z2_6 = z2_2 * z2_2 * z2_2;
            let h3 = h * h * h;
            let h6 = h3 * h3;
            let d1 = z2_6 * spec_p384_curve_err_int(x1, y1, z1);
            let d2 = z1_6 * spec_p384_curve_err_int(x2, y2, z2);
            spec_p384_curve_err_int(x3, y3, z3) == h6 * d1 - h3 * (v - x3) * (d2 - d1)
        }),
{
    reveal(spec_p384_curve_err_int);
    let b = spec_p384_b() as int;
    let z1_2 = z1 * z1;
    let z1_3 = z1_2 * z1;
    let z1_4 = z1_2 * z1_2;
    let z1_6 = z1_4 * z1_2;
    let z2_2 = z2 * z2;
    let z2_3 = z2_2 * z2;
    let z2_4 = z2_2 * z2_2;
    let z2_6 = z2_4 * z2_2;

    assert(z1_2 * z1_2 * z1_2 == z1_6 && z2_2 * z2_2 * z2_2 == z2_6) by (nonlinear_arith)
        requires
            z1_4 == z1_2 * z1_2,
            z1_6 == z1_4 * z1_2,
            z2_4 == z2_2 * z2_2,
            z2_6 == z2_4 * z2_2,
    ;

    let u1 = x1 * z2_2;
    let u2 = x2 * z1_2;
    let s1 = y1 * z2_3;
    let s2 = y2 * z1_3;
    assert(
        x1 * z2 * z2 == u1
        && x2 * z1 * z1 == u2
        && y1 * z2 * z2 * z2 == s1
        && y2 * z1 * z1 * z1 == s2
    ) by (nonlinear_arith)
        requires
            z1_2 == z1 * z1,
            z1_3 == z1_2 * z1,
            z2_2 == z2 * z2,
            z2_3 == z2_2 * z2,
            u1 == x1 * z2_2,
            u2 == x2 * z1_2,
            s1 == y1 * z2_3,
            s2 == y2 * z1_3,
    ;

    let h = u2 - u1;
    let h2 = h * h;
    let h3 = h2 * h;
    let h4 = h2 * h2;
    let h6 = h3 * h3;
    assert(h * h * h == h3 && h4 == h2 * h2 && h6 == h4 * h2) by (nonlinear_arith)
        requires
            h2 == h * h,
            h3 == h2 * h,
            h4 == h2 * h2,
            h6 == h3 * h3,
    ;

    let r = s2 - s1;
    let v = u1 * h2;
    assert(u1 * h * h == v && s1 * h * h * h == s1 * h3) by (nonlinear_arith)
        requires
            h2 == h * h,
            h3 == h2 * h,
            v == u1 * h2,
    ;
    let x3 = r * r - h3 - 2 * v;
    let y3 = r * (v - x3) - s1 * h3;
    let z3 = z1 * z2 * h;
    let z3_2 = z3 * z3;
    let z3_4 = z3_2 * z3_2;
    let z3_6 = z3_4 * z3_2;

    let z12_2 = z1_2 * z2_2;
    let z12_4 = z1_4 * z2_4;
    let z12_6 = z1_6 * z2_6;
    assert(z3_2 == z12_2 * h2) by (nonlinear_arith)
        requires
            z3 == z1 * z2 * h,
            z3_2 == z3 * z3,
            z1_2 == z1 * z1,
            z2_2 == z2 * z2,
            z12_2 == z1_2 * z2_2,
            h2 == h * h,
    ;
    assert(z12_4 == z12_2 * z12_2 && z3_4 == z12_4 * h4) by (nonlinear_arith)
        requires
            z3_2 == z12_2 * h2,
            z3_4 == z3_2 * z3_2,
            z1_4 == z1_2 * z1_2,
            z2_4 == z2_2 * z2_2,
            z12_2 == z1_2 * z2_2,
            z12_4 == z1_4 * z2_4,
            h4 == h2 * h2,
    ;
    assert(z12_6 == z12_4 * z12_2) by (nonlinear_arith)
        requires
            z1_6 == z1_4 * z1_2,
            z2_6 == z2_4 * z2_2,
            z12_2 == z1_2 * z2_2,
            z12_4 == z1_4 * z2_4,
            z12_6 == z1_6 * z2_6,
    ;
    assert(z3_6 == z12_6 * h6) by (nonlinear_arith)
        requires
            z3_4 == z12_4 * h4,
            z3_2 == z12_2 * h2,
            z3_6 == z3_4 * z3_2,
            z12_6 == z12_4 * z12_2,
            h6 == h4 * h2,
    ;
    let x1_3 = x1 * x1 * x1;
    let y1_2 = y1 * y1;
    let x2_3 = x2 * x2 * x2;
    let y2_2 = y2 * y2;
    let t_x1z = 3 * x1 * z1_4;
    let t_x2z = 3 * x2 * z2_4;
    let t_bz1 = b * z1_6;
    let t_bz2 = b * z2_6;
    let e1 = y1_2 - (x1_3 - t_x1z + t_bz1);
    let e2 = y2_2 - (x2_3 - t_x2z + t_bz2);
    let d1 = z2_6 * e1;
    let d2 = z1_6 * e2;
    let u1_3 = u1 * u1 * u1;
    let u2_3 = u2 * u2 * u2;
    let s1_2 = s1 * s1;
    let s2_2 = s2 * s2;

    assert(s1_2 == y1_2 * z2_6) by (nonlinear_arith)
        requires
            s1 == y1 * z2_3,
            s1_2 == s1 * s1,
            y1_2 == y1 * y1,
            z2_2 == z2 * z2,
            z2_3 == z2_2 * z2,
            z2_4 == z2_2 * z2_2,
            z2_6 == z2_4 * z2_2,
    ;
    assert(u1_3 == x1_3 * z2_6) by (nonlinear_arith)
        requires
            u1 == x1 * z2_2,
            u1_3 == u1 * u1 * u1,
            x1_3 == x1 * x1 * x1,
            z2_4 == z2_2 * z2_2,
            z2_6 == z2_4 * z2_2,
    ;
    assert(s2_2 == y2_2 * z1_6) by (nonlinear_arith)
        requires
            s2 == y2 * z1_3,
            s2_2 == s2 * s2,
            y2_2 == y2 * y2,
            z1_2 == z1 * z1,
            z1_3 == z1_2 * z1,
            z1_4 == z1_2 * z1_2,
            z1_6 == z1_4 * z1_2,
    ;
    assert(u2_3 == x2_3 * z1_6) by (nonlinear_arith)
        requires
            u2 == x2 * z1_2,
            u2_3 == u2 * u2 * u2,
            x2_3 == x2 * x2 * x2,
            z1_4 == z1_2 * z1_2,
            z1_6 == z1_4 * z1_2,
    ;
    assert(z2_6 * t_x1z == 3 * u1 * z12_4) by (nonlinear_arith)
        requires
            t_x1z == 3 * x1 * z1_4,
            u1 == x1 * z2_2,
            z2_6 == z2_4 * z2_2,
            z12_4 == z1_4 * z2_4,
    ;
    assert(z2_6 * t_bz1 == b * z12_6) by (nonlinear_arith)
        requires
            t_bz1 == b * z1_6,
            z12_6 == z1_6 * z2_6,
    ;
    assert(
        z2_6 * (y1_2 - (x1_3 - t_x1z + t_bz1))
            == y1_2 * z2_6 - x1_3 * z2_6 + z2_6 * t_x1z - z2_6 * t_bz1
    ) by (nonlinear_arith);
    assert(d1 == s1_2 - u1_3 + 3 * u1 * z12_4 - b * z12_6);

    assert(z1_6 * t_x2z == 3 * u2 * z12_4) by (nonlinear_arith)
        requires
            t_x2z == 3 * x2 * z2_4,
            u2 == x2 * z1_2,
            z1_6 == z1_4 * z1_2,
            z12_4 == z1_4 * z2_4,
    ;
    assert(z1_6 * t_bz2 == b * z12_6) by (nonlinear_arith)
        requires
            t_bz2 == b * z2_6,
            z12_6 == z1_6 * z2_6,
    ;
    assert(
        z1_6 * (y2_2 - (x2_3 - t_x2z + t_bz2))
            == y2_2 * z1_6 - x2_3 * z1_6 + z1_6 * t_x2z - z1_6 * t_bz2
    ) by (nonlinear_arith);
    assert(d2 == s2_2 - u2_3 + 3 * u2 * z12_4 - b * z12_6);

    let w = v - x3;
    let w2 = w * w;
    let rw = r * w;
    let sh = s1 * h3;
    let r2_val = r * r;
    assert(r2_val == 3 * v + h3 - w);
    assert(y3 * y3 == rw * rw - 2 * rw * sh + sh * sh) by (nonlinear_arith)
        requires
            y3 == rw - sh,
    ;
    assert(sh * sh == s1_2 * h6) by (nonlinear_arith)
        requires
            sh == s1 * h3,
            s1_2 == s1 * s1,
            h6 == h3 * h3,
    ;
    assert(rw * rw == r2_val * w2) by (nonlinear_arith)
        requires
            rw == r * w,
            r2_val == r * r,
            w2 == w * w,
    ;
    assert((3 * v + h3 - w) * w2 == 3 * v * w2 + h3 * w2 - w * w2) by (nonlinear_arith);
    assert(rw * rw == 3 * v * w2 + h3 * w2 - w * w2);
    assert(x3 * x3 * x3 == v * v * v - 3 * v * v * w + 3 * v * w2 - w * w2) by (nonlinear_arith)
        requires
            x3 == v - w,
            w2 == w * w,
    ;
    let v2 = v * v;
    let v3 = v2 * v;
    assert(v * v * v == v3 && 3 * v * v * w == 3 * v2 * w) by (nonlinear_arith)
        requires
            v2 == v * v,
            v3 == v2 * v,
    ;
    assert(3 * v2 * w - v3 == 2 * v3 - 3 * v2 * x3) by (nonlinear_arith)
        requires
            w == v - x3,
            v3 == v2 * v,
    ;
    let h3w = h3 * w;
    assert(h3 * w2 == h3w * w) by (nonlinear_arith)
        requires
            h3w == h3 * w,
            w2 == w * w,
    ;
    assert(2 * rw * sh == h3w * (2 * s1 * r)) by (nonlinear_arith)
        requires
            rw == r * w,
            sh == s1 * h3,
            h3w == h3 * w,
    ;
    assert(h3w * w - h3w * (2 * s1 * r) == h3w * (w - 2 * s1 * r)) by (nonlinear_arith);
    let ds = s2_2 - s1_2;
    assert(r2_val + 2 * s1 * r == ds) by (nonlinear_arith)
        requires
            r == s2 - s1,
            r2_val == r * r,
            s1_2 == s1 * s1,
            s2_2 == s2 * s2,
            ds == s2_2 - s1_2,
    ;
    assert(w - 2 * s1 * r == 3 * v + h3 - ds);
    assert(y3 * y3 - x3 * x3 * x3 == 2 * v3 - 3 * v2 * x3 + h3w * (3 * v + h3 - ds) + s1_2 * h6);

    let q_u = u1 * u1 + u1 * u2 + u2 * u2;
    let du = u2_3 - u1_3;
    assert(h * q_u == du) by (nonlinear_arith)
        requires
            h == u2 - u1,
            q_u == u1 * u1 + u1 * u2 + u2 * u2,
            u1_3 == u1 * u1 * u1,
            u2_3 == u2 * u2 * u2,
            du == u2_3 - u1_3,
    ;
    assert(3 * v + h3 == h2 * (2 * u1 + u2)) by (nonlinear_arith)
        requires
            v == u1 * h2,
            h3 == h2 * h,
            h == u2 - u1,
    ;
    let tv_h3 = 3 * v + h3;
    assert(3 * v2 + h3 * tv_h3 == h4 * q_u) by (nonlinear_arith)
        requires
            v == u1 * h2,
            v2 == v * v,
            h3 == h2 * h,
            h == u2 - u1,
            h4 == h2 * h2,
            tv_h3 == h2 * (2 * u1 + u2),
            q_u == u1 * u1 + u1 * u2 + u2 * u2,
    ;
    assert(h4 == h3 * h) by (nonlinear_arith)
        requires
            h2 == h * h,
            h3 == h2 * h,
            h4 == h2 * h2,
    ;
    assert(h4 * q_u == h3 * du) by (nonlinear_arith)
        requires
            h4 == h3 * h,
            h * q_u == du,
    ;
    assert(3 * v2 + h3 * tv_h3 == h3 * du);
    let vh6 = v * h3 * du - h6 * u1_3;
    assert(v * (3 * v2 + h3 * tv_h3) == 3 * v3 + v * h3 * tv_h3) by (nonlinear_arith)
        requires
            v3 == v2 * v,
    ;
    assert(v * u1_3 * h4 == v2 * u1 * u1 * h2) by (nonlinear_arith)
        requires
            v == u1 * h2,
            v2 == v * v,
            u1_3 == u1 * u1 * u1,
            h4 == h2 * h2,
    ;
    assert(v3 == h6 * u1_3) by (nonlinear_arith)
        requires
            v == u1 * h2,
            v2 == v * v,
            v3 == v2 * v,
            h4 == h2 * h2,
            h6 == h4 * h2,
            u1_3 == u1 * u1 * u1,
    ;
    assert(v * (h3 * du) == v * h3 * du) by (nonlinear_arith);
    assert(2 * v3 + v * h3 * tv_h3 == vh6);
    assert(h3w * tv_h3 == v * h3 * tv_h3 - x3 * h3 * tv_h3) by (nonlinear_arith)
        requires
            h3w == h3 * w,
            w == v - x3,
    ;
    assert(3 * v2 * x3 + x3 * h3 * tv_h3 == x3 * (3 * v2 + h3 * tv_h3)) by (nonlinear_arith);
    assert(x3 * (h3 * du) == x3 * h3 * du) by (nonlinear_arith);
    assert(v * h3 * du - x3 * h3 * du == h3w * du) by (nonlinear_arith)
        requires
            h3w == h3 * w,
            w == v - x3,
    ;
    assert(2 * v3 - 3 * v2 * x3 + h3w * tv_h3 == h3w * du - h6 * u1_3);
    assert(h3w * (tv_h3 - ds) == h3w * tv_h3 - h3w * ds) by (nonlinear_arith);
    assert(h6 * (s1_2 - u1_3) == s1_2 * h6 - h6 * u1_3) by (nonlinear_arith);
    assert(h3w * (ds - du) == h3w * ds - h3w * du) by (nonlinear_arith);
    assert(y3 * y3 - x3 * x3 * x3 == h6 * (s1_2 - u1_3) - h3w * (ds - du));

    let xh4 = x3 * h4;
    assert(3 * x3 * z3_4 == 3 * xh4 * z12_4) by (nonlinear_arith)
        requires
            z3_4 == z12_4 * h4,
            xh4 == x3 * h4,
    ;
    assert(xh4 == v * h4 - w * h4) by (nonlinear_arith)
        requires
            xh4 == x3 * h4,
            x3 == v - w,
    ;
    assert(v * h4 == h6 * u1) by (nonlinear_arith)
        requires
            v == u1 * h2,
            h6 == h4 * h2,
    ;
    assert(w * h4 == h3w * h) by (nonlinear_arith)
        requires
            h4 == h3 * h,
            h3w == h3 * w,
    ;
    assert(xh4 == h6 * u1 - h3w * h);
    assert(3 * xh4 * z12_4 == h6 * (3 * u1 * z12_4) - h3w * (3 * h * z12_4))
        by (nonlinear_arith)
        requires
            xh4 == h6 * u1 - h3w * h,
    ;
    assert(3 * x3 * z3_4 == h6 * (3 * u1 * z12_4) - h3w * (3 * h * z12_4));

    assert(d2 - d1 == (ds - du) + 3 * h * z12_4) by (nonlinear_arith)
        requires
            d1 == s1_2 - u1_3 + 3 * u1 * z12_4 - b * z12_6,
            d2 == s2_2 - u2_3 + 3 * u2 * z12_4 - b * z12_6,
            ds == s2_2 - s1_2,
            du == u2_3 - u1_3,
            h == u2 - u1,
    ;
    assert(b * z3_6 == h6 * (b * z12_6)) by (nonlinear_arith)
        requires
            z3_6 == z12_6 * h6,
    ;
    assert(
        h6 * (s1_2 - u1_3) + h6 * (3 * u1 * z12_4) - h6 * (b * z12_6)
            == h6 * (s1_2 - u1_3 + 3 * u1 * z12_4 - b * z12_6)
    ) by (nonlinear_arith);
    assert(
        h3w * (ds - du) + h3w * (3 * h * z12_4) == h3w * ((ds - du) + 3 * h * z12_4)
    ) by (nonlinear_arith);
    assert(h3w * (d2 - d1) == h3 * (v - x3) * (d2 - d1)) by (nonlinear_arith)
        requires
            h3w == h3 * w,
            w == v - x3,
    ;
    let e3 = y3 * y3 - (x3 * x3 * x3 - 3 * x3 * z3_4 + b * z3_6);
    assert(e3 == h6 * d1 - h3 * (v - x3) * (d2 - d1));
}

/// Proof that Jacobian point addition preserves NIST P-384 curve membership.
pub proof fn lemma_p384_jac_add_on_curve(p1: P384JacSpec, p2: P384JacSpec)
    requires
        spec_on_p384_jacobian_vals(p1.x, p1.y, p1.z),
        spec_on_p384_jacobian_vals(p2.x, p2.y, p2.z),
    ensures
        ({
            let out = spec_p384_jac_add(p1, p2);
            out.x < spec_p384_p()
                && out.y < spec_p384_p()
                && out.z < spec_p384_p()
                && spec_on_p384_jacobian_vals(out.x, out.y, out.z)
        }),
{
    reveal(spec_p384_jac_add);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let x1r = p1.x % p;
    let y1r = p1.y % p;
    let z1r = p1.z % p;
    let x2r = p2.x % p;
    let y2r = p2.y % p;
    let z2r = p2.z % p;
    vstd::arithmetic::div_mod::lemma_mod_bound(p1.x as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(p1.y as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(p1.z as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(p2.x as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(p2.y as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(p2.z as int, pi);
    let x1 = x1r as int;
    let y1 = y1r as int;
    let z1 = z1r as int;
    let x2 = x2r as int;
    let y2 = y2r as int;
    let z2 = z2r as int;
    if z1 == 0 {
        lemma_on_p384_jacobian_mod_reduce(p2.x, p2.y, p2.z);
    } else if z2 == 0 {
        lemma_on_p384_jacobian_mod_reduce(p1.x, p1.y, p1.z);
    } else {
        let u1_raw = x1 * z2 * z2;
        let u2_raw = x2 * z1 * z1;
        let s1_raw = y1 * z2 * z2 * z2;
        let s2_raw = y2 * z1 * z1 * z1;
        let u1 = u1_raw % pi;
        let u2 = u2_raw % pi;
        let s1 = s1_raw % pi;
        let s2 = s2_raw % pi;
        if u1 == u2 {
            if s1 == s2 {
                lemma_p384_jac_double_on_curve(p1);
            } else {
                reveal(spec_on_p384_jacobian_vals);
            }
        } else {
            lemma_on_p384_jacobian_mod_reduce(p1.x, p1.y, p1.z);
            lemma_on_p384_jacobian_mod_reduce(p2.x, p2.y, p2.z);
            lemma_on_p384_jacobian_iff_err(x1r, y1r, z1r);
            lemma_on_p384_jacobian_iff_err(x2r, y2r, z2r);

            let h = u2 - u1;
            let r = s2 - s1;
            let v = u1 * h * h;
            let x3_red = r * r - h * h * h - 2 * v;
            let x3 = x3_red % pi;
            let y3_red = r * (v - x3) - s1 * h * h * h;
            let y3 = y3_red % pi;
            let z3_red = z1 * z2 * h;
            let z3 = z3_red % pi;

            let h_raw = u2_raw - u1_raw;
            let r_raw = s2_raw - s1_raw;
            let v_raw = u1_raw * h_raw * h_raw;
            let x3_raw = r_raw * r_raw - h_raw * h_raw * h_raw - 2 * v_raw;
            let y3_raw = r_raw * (v_raw - x3_raw) - s1_raw * h_raw * h_raw * h_raw;
            let z3_raw = z1 * z2 * h_raw;

            lemma_int_mod_idemp(u1_raw, pi);
            lemma_int_mod_idemp(u2_raw, pi);
            lemma_int_mod_idemp(s1_raw, pi);
            lemma_int_mod_idemp(s2_raw, pi);
            lemma_int_mod_idemp(x3_red, pi);
            lemma_int_mod_idemp(y3_red, pi);
            lemma_int_mod_idemp(z3_red, pi);

            lemma_int_sub_mod_congr(u2, u2_raw, u1, u1_raw, pi);
            lemma_int_sub_mod_congr(s2, s2_raw, s1, s1_raw, pi);
            lemma_int_mul_mod_congr(h, h_raw, h, h_raw, pi);
            lemma_int_mul_mod_congr(h * h, h_raw * h_raw, h, h_raw, pi);
            lemma_int_mul_mod_congr(u1, u1_raw, h * h, h_raw * h_raw, pi);
            assert(u1 * (h * h) == u1 * h * h) by (nonlinear_arith);
            assert(u1_raw * (h_raw * h_raw) == u1_raw * h_raw * h_raw) by (nonlinear_arith);
            assert(v % pi == v_raw % pi);

            lemma_int_mul_mod_congr(r, r_raw, r, r_raw, pi);
            lemma_int_mul_mod_congr(2, 2, v, v_raw, pi);
            lemma_int_sub_mod_congr(r * r, r_raw * r_raw, h * h * h, h_raw * h_raw * h_raw, pi);
            lemma_int_sub_mod_congr(
                r * r - h * h * h,
                r_raw * r_raw - h_raw * h_raw * h_raw,
                2 * v,
                2 * v_raw,
                pi,
            );
            assert(x3 % pi == x3_raw % pi);

            lemma_int_sub_mod_congr(v, v_raw, x3, x3_raw, pi);
            lemma_int_mul_mod_congr(r, r_raw, v - x3, v_raw - x3_raw, pi);
            lemma_int_mul_mod_congr(s1, s1_raw, h * h * h, h_raw * h_raw * h_raw, pi);
            assert(s1 * (h * h * h) == s1 * h * h * h) by (nonlinear_arith);
            assert(s1_raw * (h_raw * h_raw * h_raw) == s1_raw * h_raw * h_raw * h_raw)
                by (nonlinear_arith);
            lemma_int_sub_mod_congr(
                r * (v - x3),
                r_raw * (v_raw - x3_raw),
                s1 * h * h * h,
                s1_raw * h_raw * h_raw * h_raw,
                pi,
            );
            assert(y3 % pi == y3_raw % pi);

            lemma_int_mul_mod_congr(z1 * z2, z1 * z2, h, h_raw, pi);
            assert(z3 % pi == z3_raw % pi);

            let out = spec_p384_jac_add(p1, p2);
            assert((out.x as int) == x3 && (out.y as int) == y3 && (out.z as int) == z3);
            lemma_curve_err_mod_congr(x3, y3, z3, x3_raw, y3_raw, z3_raw);
            lemma_jac_add_poly_identity(x1, y1, z1, x2, y2, z2);

            let e1 = spec_p384_curve_err_int(x1, y1, z1);
            let e2 = spec_p384_curve_err_int(x2, y2, z2);
            let z1_2 = z1 * z1;
            let z1_6 = z1_2 * z1_2 * z1_2;
            let z2_2 = z2 * z2;
            let z2_6 = z2_2 * z2_2 * z2_2;
            let h3_raw = h_raw * h_raw * h_raw;
            let h6_raw = h3_raw * h3_raw;
            let d1 = z2_6 * e1;
            let d2 = z1_6 * e2;
            assert(e1 % pi == 0 && e2 % pi == 0);
            lemma_mod_small_int(0, pi);
            lemma_int_mul_mod_congr(z2_6, z2_6, e1, 0, pi);
            lemma_int_mul_mod_congr(z1_6, z1_6, e2, 0, pi);
            assert(z2_6 * 0 == 0 && z1_6 * 0 == 0);
            assert(d1 % pi == 0 && d2 % pi == 0);
            lemma_int_sub_mod_congr(d2, 0, d1, 0, pi);
            lemma_int_mul_mod_congr(h6_raw, h6_raw, d1, 0, pi);
            lemma_int_mul_mod_congr(
                h3_raw * (v_raw - x3_raw),
                h3_raw * (v_raw - x3_raw),
                d2 - d1,
                0,
                pi,
            );
            assert(h6_raw * 0 == 0 && (h3_raw * (v_raw - x3_raw)) * 0 == 0);
            lemma_int_sub_mod_congr(
                h6_raw * d1,
                0,
                h3_raw * (v_raw - x3_raw) * (d2 - d1),
                0,
                pi,
            );
            assert(
                (h3_raw * (v_raw - x3_raw)) * (d2 - d1)
                    == h3_raw * (v_raw - x3_raw) * (d2 - d1)
            );
            assert(spec_p384_curve_err_int(x3, y3, z3) % pi == 0);
            lemma_on_p384_jacobian_iff_err(out.x, out.y, out.z);
        }
    }
}

proof fn lemma_p384_mont_eq_iff(am: nat, bm: nat)
    requires
        am < spec_p384_p(),
        bm < spec_p384_p(),
    ensures
        (am == bm) <==> (spec_p384_unmont(am) == spec_p384_unmont(bm)),
{
    lemma_p384_constants_facts();
    if spec_p384_unmont(am) == spec_p384_unmont(bm) {
        lemma_p384_mont_unmont_roundtrip(am);
        lemma_p384_mont_unmont_roundtrip(bm);
        lemma_mod_small_int(am as int, spec_p384_p() as int);
        lemma_mod_small_int(bm as int, spec_p384_p() as int);
    }
}

proof fn lemma_p384_mont_zero_iff(am: nat)
    requires
        am < spec_p384_p(),
    ensures
        (am == 0) <==> (spec_p384_unmont(am) == 0),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    assert(0nat * pow_384() == 0);
    lemma_mod_small_int(0, p as int);
    lemma_p384_unmont_roundtrip(0);
    lemma_p384_mont_eq_iff(am, 0);
}

proof fn lemma_p384_point_wf_matches_std(pt: &P384Point)
    requires
        spec_p384_jacobian_wf(pt),
    ensures
        spec_p384_point_matches_std(pt, spec_p384_point_std(pt)),
        spec_p384_point_std(pt).x < spec_p384_p(),
        spec_p384_point_std(pt).y < spec_p384_p(),
        spec_p384_point_std(pt).z < spec_p384_p(),
{
    reveal(spec_p384_point_matches_std);
    lemma_p384_constants_facts();
    let pi = spec_p384_p() as int;
    lemma_p384_unmont_bound(spec_u384_val(&pt.x));
    lemma_p384_unmont_bound(spec_u384_val(&pt.y));
    lemma_p384_unmont_bound(spec_u384_val(&pt.z));
    lemma_p384_mont_unmont_roundtrip(spec_u384_val(&pt.x));
    lemma_p384_mont_unmont_roundtrip(spec_u384_val(&pt.y));
    lemma_p384_mont_unmont_roundtrip(spec_u384_val(&pt.z));
    lemma_mod_small_int(spec_u384_val(&pt.x) as int, pi);
    lemma_mod_small_int(spec_u384_val(&pt.y) as int, pi);
    lemma_mod_small_int(spec_u384_val(&pt.z) as int, pi);
}

proof fn lemma_p384_point_matches_std_unique(pt: &P384Point, s: P384JacSpec)
    requires
        spec_p384_point_matches_std(pt, s),
    ensures
        spec_p384_jacobian_wf(pt),
        spec_p384_point_std(pt) == s,
{
    reveal(spec_p384_point_matches_std);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    vstd::arithmetic::div_mod::lemma_mod_bound((s.x * r) as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((s.y * r) as int, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((s.z * r) as int, pi);
    lemma_p384_unmont_roundtrip(s.x);
    lemma_p384_unmont_roundtrip(s.y);
    lemma_p384_unmont_roundtrip(s.z);
    lemma_mod_small_int(s.x as int, pi);
    lemma_mod_small_int(s.y as int, pi);
    lemma_mod_small_int(s.z as int, pi);
}

proof fn lemma_p384_mont_mul_congr(xm: nat, ym: nat, outm: nat, a_poly: int, b_poly: int)
    requires
        xm < spec_p384_p(),
        ym < spec_p384_p(),
        outm < spec_p384_p(),
        (outm * pow_384()) % spec_p384_p() == (xm * ym) % spec_p384_p(),
        (spec_p384_unmont(xm) as int) % (spec_p384_p() as int) == a_poly % (spec_p384_p() as int),
        (spec_p384_unmont(ym) as int) % (spec_p384_p() as int) == b_poly % (spec_p384_p() as int),
    ensures
        (spec_p384_unmont(outm) as int) == (a_poly * b_poly) % (spec_p384_p() as int),
        (spec_p384_unmont(outm) as int) % (spec_p384_p() as int)
            == (a_poly * b_poly) % (spec_p384_p() as int),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    let k = (r * rinv) / p;
    let ux = spec_p384_unmont(xm);
    let uy = spec_p384_unmont(ym);
    lemma_p384_mont_unmont_roundtrip(xm);
    lemma_p384_mont_unmont_roundtrip(ym);
    lemma_mod_small_int(xm as int, pi);
    lemma_mod_small_int(ym as int, pi);
    lemma_p384_mont_domain_mul_eval(ux, uy, xm, ym, outm, r, rinv, k, p);
    let uxy = (ux * uy) % p;
    lemma_p384_unmont_roundtrip(uxy);
    vstd::arithmetic::div_mod::lemma_mod_bound((ux * uy) as int, pi);
    lemma_mod_small_int(uxy as int, pi);
    assert(spec_p384_unmont(outm) == uxy);
    assert((uxy as int) == ((ux as int) * (uy as int)) % pi);
    lemma_int_mul_mod_congr(ux as int, a_poly, uy as int, b_poly, pi);
    lemma_int_mod_idemp(a_poly * b_poly, pi);
}

proof fn lemma_p384_mont_add_congr(xm: nat, ym: nat, outm: nat, a_poly: int, b_poly: int)
    requires
        xm < spec_p384_p(),
        ym < spec_p384_p(),
        outm == (xm + ym) % spec_p384_p(),
        (spec_p384_unmont(xm) as int) % (spec_p384_p() as int) == a_poly % (spec_p384_p() as int),
        (spec_p384_unmont(ym) as int) % (spec_p384_p() as int) == b_poly % (spec_p384_p() as int),
    ensures
        (spec_p384_unmont(outm) as int) == (a_poly + b_poly) % (spec_p384_p() as int),
        (spec_p384_unmont(outm) as int) % (spec_p384_p() as int)
            == (a_poly + b_poly) % (spec_p384_p() as int),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let rinv = spec_p384_rinv_mod_p();
    let rinvi = rinv as int;
    let xmi = xm as int;
    let ymi = ym as int;
    vstd::arithmetic::div_mod::lemma_mod_bound(xmi + ymi, pi);
    assert((outm as int) == (xmi + ymi) % pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((outm * rinv) as int, pi);
    assert(((outm * rinv) as int) == (outm as int) * rinvi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(xmi + ymi, rinvi, pi);
    assert((xmi + ymi) * rinvi == xmi * rinvi + ymi * rinvi) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(xmi * rinvi, ymi * rinvi, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(xmi * rinvi, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(ymi * rinvi, pi);
    assert((spec_p384_unmont(xm) as int) == (xmi * rinvi) % pi);
    assert((spec_p384_unmont(ym) as int) == (ymi * rinvi) % pi);
    lemma_int_add_mod_congr(
        spec_p384_unmont(xm) as int,
        a_poly,
        spec_p384_unmont(ym) as int,
        b_poly,
        pi,
    );
    lemma_int_mod_idemp(a_poly + b_poly, pi);
}

proof fn lemma_p384_mont_sub_congr(xm: nat, ym: nat, outm: nat, a_poly: int, b_poly: int)
    requires
        xm < spec_p384_p(),
        ym < spec_p384_p(),
        outm < spec_p384_p(),
        (outm + ym) % spec_p384_p() == xm,
        (spec_p384_unmont(xm) as int) % (spec_p384_p() as int) == a_poly % (spec_p384_p() as int),
        (spec_p384_unmont(ym) as int) % (spec_p384_p() as int) == b_poly % (spec_p384_p() as int),
    ensures
        (spec_p384_unmont(outm) as int) == (a_poly - b_poly) % (spec_p384_p() as int),
        (spec_p384_unmont(outm) as int) % (spec_p384_p() as int)
            == (a_poly - b_poly) % (spec_p384_p() as int),
{
    lemma_p384_constants_facts();
    let pi = spec_p384_p() as int;
    let u_out = spec_p384_unmont(outm) as int;
    lemma_p384_unmont_bound(outm);
    lemma_mod_small_int(u_out, pi);
    lemma_p384_mont_add_congr(outm, ym, xm, u_out, b_poly);
    lemma_int_sub_mod_congr(u_out + b_poly, spec_p384_unmont(xm) as int, b_poly, b_poly, pi);
    assert((u_out + b_poly) - b_poly == u_out);
    lemma_int_sub_mod_congr(spec_p384_unmont(xm) as int, a_poly, b_poly, b_poly, pi);
    lemma_int_mod_idemp(a_poly - b_poly, pi);
}

pub fn p384_point_infinity_mont() -> (out: P384Point)
    ensures
        spec_p384_jacobian_wf(&out),
        spec_p384_point_std(&out) == (P384JacSpec { x: 1, y: 1, z: 0 }),
        spec_p384_point_matches_std(&out, P384JacSpec { x: 1, y: 1, z: 0 }),
        spec_on_p384_jacobian_vals(
            spec_p384_point_std(&out).x,
            spec_p384_point_std(&out).y,
            spec_p384_point_std(&out).z,
        ),
{
    let r2 = p384_r2_mod_p();
    let one = u384_one();
    proof {
        lemma_p384_constants_facts();
    }
    let one_m = p384_fp_mont_mul(&one, &r2);
    let zero = u384_zero();
    let out = P384Point {
        x: one_m,
        y: one_m,
        z: zero,
    };
    proof {
        reveal(spec_on_p384_jacobian_vals);
        let p = spec_p384_p();
        let pi = p as int;
        let r = pow_384();
        let rinv = spec_p384_rinv_mod_p();
        let k = (r * rinv) / p;
        lemma_mod_small_int(1, pi);
        lemma_mod_small_int(0, pi);
        lemma_mont_to_eval(1, spec_u384_val(&one), spec_u384_val(&r2), spec_u384_val(&one_m), r, rinv, k, p);
        lemma_p384_unmont_roundtrip(1);
        lemma_p384_mont_zero_iff(0);
        lemma_p384_point_wf_matches_std(&out);
    }
    out
}

/// @ct_contract(id = P384PointDoubleMont, exit_pub(sret))
pub fn p384_point_double_mont(pt: &P384Point) -> (out: P384Point)
    ensures
        spec_p384_jacobian_wf(pt) ==> (
            spec_p384_jacobian_wf(&out)
            && spec_p384_point_std(&out) == spec_p384_jac_double(spec_p384_point_std(pt))
            && spec_p384_point_matches_std(&out, spec_p384_jac_double(spec_p384_point_std(pt)))
            && (spec_on_p384_jacobian_vals(
                spec_p384_point_std(pt).x,
                spec_p384_point_std(pt).y,
                spec_p384_point_std(pt).z,
            ) ==> spec_on_p384_jacobian_vals(
                spec_p384_point_std(&out).x,
                spec_p384_point_std(&out).y,
                spec_p384_point_std(&out).z,
            ))
        ),
{
    if u384_is_zero(&pt.z) || u384_is_zero(&pt.y) {
        let inf = p384_point_infinity_mont();
        proof {
            if spec_p384_jacobian_wf(pt) {
                reveal(spec_p384_jac_double);
                lemma_p384_constants_facts();
                lemma_p384_point_wf_matches_std(pt);
                lemma_p384_mont_zero_iff(spec_u384_val(&pt.z));
                lemma_p384_mont_zero_iff(spec_u384_val(&pt.y));
                let s = spec_p384_point_std(pt);
                lemma_mod_small_int(s.z as int, spec_p384_p() as int);
                lemma_mod_small_int(s.y as int, spec_p384_p() as int);
            }
        }
        return inf;
    }
    let p = p384_p();
    proof {
        lemma_p384_constants_facts();
    }

    let z2 = p384_fp_mont_mul(&pt.z, &pt.z);
    let x_minus_z2 = u384_sub_mod(&pt.x, &z2, &p);
    let x_plus_z2 = u384_add_mod(&pt.x, &z2, &p);
    let m1 = p384_fp_mont_mul(&x_minus_z2, &x_plus_z2);
    let m2 = u384_add_mod(&m1, &m1, &p);
    let m = u384_add_mod(&m2, &m1, &p);

    let y2 = p384_fp_mont_mul(&pt.y, &pt.y);
    let xy2 = p384_fp_mont_mul(&pt.x, &y2);
    let two_xy2 = u384_add_mod(&xy2, &xy2, &p);
    let s = u384_add_mod(&two_xy2, &two_xy2, &p);

    let m_sq = p384_fp_mont_mul(&m, &m);
    let two_s = u384_add_mod(&s, &s, &p);
    let x3 = u384_sub_mod(&m_sq, &two_s, &p);

    let y4 = p384_fp_mont_mul(&y2, &y2);
    let two_y4 = u384_add_mod(&y4, &y4, &p);
    let four_y4 = u384_add_mod(&two_y4, &two_y4, &p);
    let eight_y4 = u384_add_mod(&four_y4, &four_y4, &p);

    let s_minus_x3 = u384_sub_mod(&s, &x3, &p);
    let m_s_x3 = p384_fp_mont_mul(&m, &s_minus_x3);
    let y3 = u384_sub_mod(&m_s_x3, &eight_y4, &p);

    let yz = p384_fp_mont_mul(&pt.y, &pt.z);
    let z3 = u384_add_mod(&yz, &yz, &p);

    let out = P384Point { x: x3, y: y3, z: z3 };
    proof {
        if spec_p384_jacobian_wf(pt) {
            reveal(spec_p384_jac_double);
            lemma_p384_constants_facts();
            lemma_p384_point_wf_matches_std(pt);
            lemma_p384_mont_zero_iff(spec_u384_val(&pt.z));
            lemma_p384_mont_zero_iff(spec_u384_val(&pt.y));
            let pv = spec_p384_p();
            let pi = pv as int;
            let st = spec_p384_point_std(pt);
            lemma_mod_small_int(st.x as int, pi);
            lemma_mod_small_int(st.y as int, pi);
            lemma_mod_small_int(st.z as int, pi);
            let x1 = st.x as int;
            let y1 = st.y as int;
            let z1 = st.z as int;
            assert(z1 != 0 && y1 != 0);

            lemma_p384_mont_mul_congr(spec_u384_val(&pt.z), spec_u384_val(&pt.z), spec_u384_val(&z2), z1, z1);
            lemma_p384_mont_sub_congr(spec_u384_val(&pt.x), spec_u384_val(&z2), spec_u384_val(&x_minus_z2), x1, z1 * z1);
            lemma_p384_mont_add_congr(spec_u384_val(&pt.x), spec_u384_val(&z2), spec_u384_val(&x_plus_z2), x1, z1 * z1);
            let m1_p = (x1 - z1 * z1) * (x1 + z1 * z1);
            lemma_p384_mont_mul_congr(spec_u384_val(&x_minus_z2), spec_u384_val(&x_plus_z2), spec_u384_val(&m1), x1 - z1 * z1, x1 + z1 * z1);
            lemma_p384_mont_add_congr(spec_u384_val(&m1), spec_u384_val(&m1), spec_u384_val(&m2), m1_p, m1_p);
            lemma_p384_mont_add_congr(spec_u384_val(&m2), spec_u384_val(&m1), spec_u384_val(&m), m1_p + m1_p, m1_p);
            let m_p = 3 * (x1 - z1 * z1) * (x1 + z1 * z1);
            assert((m1_p + m1_p) + m1_p == m_p) by (nonlinear_arith)
                requires
                    m1_p == (x1 - z1 * z1) * (x1 + z1 * z1),
                    m_p == 3 * (x1 - z1 * z1) * (x1 + z1 * z1),
            ;

            lemma_p384_mont_mul_congr(spec_u384_val(&pt.y), spec_u384_val(&pt.y), spec_u384_val(&y2), y1, y1);
            lemma_p384_mont_mul_congr(spec_u384_val(&pt.x), spec_u384_val(&y2), spec_u384_val(&xy2), x1, y1 * y1);
            let xy2_p = x1 * (y1 * y1);
            lemma_p384_mont_add_congr(spec_u384_val(&xy2), spec_u384_val(&xy2), spec_u384_val(&two_xy2), xy2_p, xy2_p);
            lemma_p384_mont_add_congr(spec_u384_val(&two_xy2), spec_u384_val(&two_xy2), spec_u384_val(&s), xy2_p + xy2_p, xy2_p + xy2_p);
            let s_p = 4 * x1 * y1 * y1;
            assert((xy2_p + xy2_p) + (xy2_p + xy2_p) == s_p) by (nonlinear_arith)
                requires
                    xy2_p == x1 * (y1 * y1),
                    s_p == 4 * x1 * y1 * y1,
            ;

            lemma_p384_mont_mul_congr(spec_u384_val(&m), spec_u384_val(&m), spec_u384_val(&m_sq), m_p, m_p);
            lemma_p384_mont_add_congr(spec_u384_val(&s), spec_u384_val(&s), spec_u384_val(&two_s), s_p, s_p);
            assert(s_p + s_p == 2 * s_p);
            lemma_p384_mont_sub_congr(spec_u384_val(&m_sq), spec_u384_val(&two_s), spec_u384_val(&x3), m_p * m_p, 2 * s_p);
            let x3_std = (m_p * m_p - 2 * s_p) % pi;

            lemma_p384_mont_mul_congr(spec_u384_val(&y2), spec_u384_val(&y2), spec_u384_val(&y4), y1 * y1, y1 * y1);
            let y4_p = (y1 * y1) * (y1 * y1);
            lemma_p384_mont_add_congr(spec_u384_val(&y4), spec_u384_val(&y4), spec_u384_val(&two_y4), y4_p, y4_p);
            lemma_p384_mont_add_congr(spec_u384_val(&two_y4), spec_u384_val(&two_y4), spec_u384_val(&four_y4), y4_p + y4_p, y4_p + y4_p);
            lemma_p384_mont_add_congr(spec_u384_val(&four_y4), spec_u384_val(&four_y4), spec_u384_val(&eight_y4), (y4_p + y4_p) + (y4_p + y4_p), (y4_p + y4_p) + (y4_p + y4_p));
            let eight_y4_p = 8 * y1 * y1 * y1 * y1;
            assert(((y4_p + y4_p) + (y4_p + y4_p)) + ((y4_p + y4_p) + (y4_p + y4_p)) == eight_y4_p)
                by (nonlinear_arith)
                requires
                    y4_p == (y1 * y1) * (y1 * y1),
                    eight_y4_p == 8 * y1 * y1 * y1 * y1,
            ;

            lemma_p384_mont_sub_congr(spec_u384_val(&s), spec_u384_val(&x3), spec_u384_val(&s_minus_x3), s_p, x3_std);
            lemma_p384_mont_mul_congr(spec_u384_val(&m), spec_u384_val(&s_minus_x3), spec_u384_val(&m_s_x3), m_p, s_p - x3_std);
            lemma_p384_mont_sub_congr(spec_u384_val(&m_s_x3), spec_u384_val(&eight_y4), spec_u384_val(&y3), m_p * (s_p - x3_std), eight_y4_p);

            lemma_p384_mont_mul_congr(spec_u384_val(&pt.y), spec_u384_val(&pt.z), spec_u384_val(&yz), y1, z1);
            lemma_p384_mont_add_congr(spec_u384_val(&yz), spec_u384_val(&yz), spec_u384_val(&z3), y1 * z1, y1 * z1);
            assert(y1 * z1 + y1 * z1 == 2 * y1 * z1) by (nonlinear_arith);

            lemma_p384_point_wf_matches_std(&out);
            if spec_on_p384_jacobian_vals(st.x, st.y, st.z) {
                lemma_p384_jac_double_on_curve(st);
            }
        }
    }
    out
}

/// @ct_contract(id = P384PointAddMont, exit_pub(sret))
pub fn p384_point_add_mont(p1: &P384Point, p2: &P384Point) -> (out: P384Point)
    ensures
        (spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2)) ==> (
            spec_p384_jacobian_wf(&out)
            && spec_p384_point_std(&out)
                == spec_p384_jac_add(spec_p384_point_std(p1), spec_p384_point_std(p2))
            && spec_p384_point_matches_std(
                &out,
                spec_p384_jac_add(spec_p384_point_std(p1), spec_p384_point_std(p2)),
            )
            && ((spec_on_p384_jacobian_vals(
                spec_p384_point_std(p1).x,
                spec_p384_point_std(p1).y,
                spec_p384_point_std(p1).z,
            ) && spec_on_p384_jacobian_vals(
                spec_p384_point_std(p2).x,
                spec_p384_point_std(p2).y,
                spec_p384_point_std(p2).z,
            )) ==> spec_on_p384_jacobian_vals(
                spec_p384_point_std(&out).x,
                spec_p384_point_std(&out).y,
                spec_p384_point_std(&out).z,
            ))
        ),
{
    if u384_is_zero(&p1.z) {
        let out = *p2;
        proof {
            if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
                reveal(spec_p384_jac_add);
                lemma_p384_constants_facts();
                lemma_p384_point_wf_matches_std(p1);
                lemma_p384_point_wf_matches_std(p2);
                lemma_p384_mont_zero_iff(spec_u384_val(&p1.z));
                let pi = spec_p384_p() as int;
                let s1 = spec_p384_point_std(p1);
                let s2 = spec_p384_point_std(p2);
                lemma_mod_small_int(s1.z as int, pi);
                lemma_mod_small_int(s2.x as int, pi);
                lemma_mod_small_int(s2.y as int, pi);
                lemma_mod_small_int(s2.z as int, pi);
            }
        }
        return out;
    }
    if u384_is_zero(&p2.z) {
        let out = *p1;
        proof {
            if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
                reveal(spec_p384_jac_add);
                lemma_p384_constants_facts();
                lemma_p384_point_wf_matches_std(p1);
                lemma_p384_point_wf_matches_std(p2);
                lemma_p384_mont_zero_iff(spec_u384_val(&p1.z));
                lemma_p384_mont_zero_iff(spec_u384_val(&p2.z));
                let pi = spec_p384_p() as int;
                let s1 = spec_p384_point_std(p1);
                let s2 = spec_p384_point_std(p2);
                lemma_mod_small_int(s1.x as int, pi);
                lemma_mod_small_int(s1.y as int, pi);
                lemma_mod_small_int(s1.z as int, pi);
                lemma_mod_small_int(s2.z as int, pi);
            }
        }
        return out;
    }
    let p = p384_p();
    proof {
        lemma_p384_constants_facts();
    }

    let z1z1 = p384_fp_mont_mul(&p1.z, &p1.z);
    let z2z2 = p384_fp_mont_mul(&p2.z, &p2.z);
    let u1 = p384_fp_mont_mul(&p1.x, &z2z2);
    let u2 = p384_fp_mont_mul(&p2.x, &z1z1);

    let z2_cub = p384_fp_mont_mul(&p2.z, &z2z2);
    let z1_cub = p384_fp_mont_mul(&p1.z, &z1z1);
    let s1 = p384_fp_mont_mul(&p1.y, &z2_cub);
    let s2 = p384_fp_mont_mul(&p2.y, &z1_cub);

    proof {
        if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
            lemma_p384_point_wf_matches_std(p1);
            lemma_p384_point_wf_matches_std(p2);
            let pi = spec_p384_p() as int;
            let st1 = spec_p384_point_std(p1);
            let st2 = spec_p384_point_std(p2);
            lemma_mod_small_int(st1.x as int, pi);
            lemma_mod_small_int(st1.y as int, pi);
            lemma_mod_small_int(st1.z as int, pi);
            lemma_mod_small_int(st2.x as int, pi);
            lemma_mod_small_int(st2.y as int, pi);
            lemma_mod_small_int(st2.z as int, pi);
            let x1 = st1.x as int;
            let y1 = st1.y as int;
            let z1 = st1.z as int;
            let x2 = st2.x as int;
            let y2 = st2.y as int;
            let z2 = st2.z as int;

            lemma_p384_mont_mul_congr(spec_u384_val(&p1.z), spec_u384_val(&p1.z), spec_u384_val(&z1z1), z1, z1);
            lemma_p384_mont_mul_congr(spec_u384_val(&p2.z), spec_u384_val(&p2.z), spec_u384_val(&z2z2), z2, z2);
            lemma_p384_mont_mul_congr(spec_u384_val(&p1.x), spec_u384_val(&z2z2), spec_u384_val(&u1), x1, z2 * z2);
            lemma_p384_mont_mul_congr(spec_u384_val(&p2.x), spec_u384_val(&z1z1), spec_u384_val(&u2), x2, z1 * z1);
            assert(x1 * (z2 * z2) == x1 * z2 * z2 && x2 * (z1 * z1) == x2 * z1 * z1) by (nonlinear_arith);

            lemma_p384_mont_mul_congr(spec_u384_val(&p2.z), spec_u384_val(&z2z2), spec_u384_val(&z2_cub), z2, z2 * z2);
            lemma_p384_mont_mul_congr(spec_u384_val(&p1.z), spec_u384_val(&z1z1), spec_u384_val(&z1_cub), z1, z1 * z1);
            lemma_p384_mont_mul_congr(spec_u384_val(&p1.y), spec_u384_val(&z2_cub), spec_u384_val(&s1), y1, z2 * (z2 * z2));
            lemma_p384_mont_mul_congr(spec_u384_val(&p2.y), spec_u384_val(&z1_cub), spec_u384_val(&s2), y2, z1 * (z1 * z1));
            assert(y1 * (z2 * (z2 * z2)) == y1 * z2 * z2 * z2 && y2 * (z1 * (z1 * z1)) == y2 * z1 * z1 * z1)
                by (nonlinear_arith);

            lemma_p384_mont_eq_iff(spec_u384_val(&u1), spec_u384_val(&u2));
            lemma_p384_mont_eq_iff(spec_u384_val(&s1), spec_u384_val(&s2));
        }
    }

    if u384_eq(&u1, &u2) {
        if u384_eq(&s1, &s2) {
            let dbl = p384_point_double_mont(p1);
            proof {
                if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
                    reveal(spec_p384_jac_add);
                    lemma_p384_mont_zero_iff(spec_u384_val(&p1.z));
                    lemma_p384_mont_zero_iff(spec_u384_val(&p2.z));
                }
            }
            return dbl;
        } else {
            let inf = p384_point_infinity_mont();
            proof {
                if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
                    reveal(spec_p384_jac_add);
                    lemma_p384_mont_zero_iff(spec_u384_val(&p1.z));
                    lemma_p384_mont_zero_iff(spec_u384_val(&p2.z));
                }
            }
            return inf;
        }
    }

    let h = u384_sub_mod(&u2, &u1, &p);
    let r = u384_sub_mod(&s2, &s1, &p);
    let hh = p384_fp_mont_mul(&h, &h);
    let hhh = p384_fp_mont_mul(&h, &hh);
    let u1_hh = p384_fp_mont_mul(&u1, &hh);

    let r2 = p384_fp_mont_mul(&r, &r);
    let two_u1_hh = u384_add_mod(&u1_hh, &u1_hh, &p);
    let x3_tmp = u384_sub_mod(&r2, &hhh, &p);
    let x3 = u384_sub_mod(&x3_tmp, &two_u1_hh, &p);

    let u1_hh_minus_x3 = u384_sub_mod(&u1_hh, &x3, &p);
    let r_term = p384_fp_mont_mul(&r, &u1_hh_minus_x3);
    let s1_hhh = p384_fp_mont_mul(&s1, &hhh);
    let y3 = u384_sub_mod(&r_term, &s1_hhh, &p);

    let z1z2 = p384_fp_mont_mul(&p1.z, &p2.z);
    let z3 = p384_fp_mont_mul(&z1z2, &h);

    let out = P384Point { x: x3, y: y3, z: z3 };
    proof {
        if spec_p384_jacobian_wf(p1) && spec_p384_jacobian_wf(p2) {
            reveal(spec_p384_jac_add);
            lemma_p384_constants_facts();
            lemma_p384_mont_zero_iff(spec_u384_val(&p1.z));
            lemma_p384_mont_zero_iff(spec_u384_val(&p2.z));
            let pv = spec_p384_p();
            let pi = pv as int;
            let st1 = spec_p384_point_std(p1);
            let st2 = spec_p384_point_std(p2);
            let x1 = st1.x as int;
            let y1 = st1.y as int;
            let z1 = st1.z as int;
            let x2 = st2.x as int;
            let y2 = st2.y as int;
            let z2 = st2.z as int;
            let u1_std = (x1 * z2 * z2) % pi;
            let u2_std = (x2 * z1 * z1) % pi;
            let s1_std = (y1 * z2 * z2 * z2) % pi;
            let s2_std = (y2 * z1 * z1 * z1) % pi;
            lemma_int_mod_idemp(x1 * z2 * z2, pi);
            lemma_int_mod_idemp(x2 * z1 * z1, pi);
            lemma_int_mod_idemp(y1 * z2 * z2 * z2, pi);
            lemma_int_mod_idemp(y2 * z1 * z1 * z1, pi);
            assert(z1 != 0 && z2 != 0 && u1_std != u2_std);

            let h_p = u2_std - u1_std;
            let r_p = s2_std - s1_std;
            let v_p = u1_std * h_p * h_p;

            lemma_p384_mont_sub_congr(spec_u384_val(&u2), spec_u384_val(&u1), spec_u384_val(&h), u2_std, u1_std);
            lemma_p384_mont_sub_congr(spec_u384_val(&s2), spec_u384_val(&s1), spec_u384_val(&r), s2_std, s1_std);
            lemma_p384_mont_mul_congr(spec_u384_val(&h), spec_u384_val(&h), spec_u384_val(&hh), h_p, h_p);
            lemma_p384_mont_mul_congr(spec_u384_val(&h), spec_u384_val(&hh), spec_u384_val(&hhh), h_p, h_p * h_p);
            assert(h_p * (h_p * h_p) == h_p * h_p * h_p) by (nonlinear_arith);
            lemma_p384_mont_mul_congr(spec_u384_val(&u1), spec_u384_val(&hh), spec_u384_val(&u1_hh), u1_std, h_p * h_p);
            assert(u1_std * (h_p * h_p) == v_p) by (nonlinear_arith)
                requires
                    v_p == u1_std * h_p * h_p,
            ;

            lemma_p384_mont_mul_congr(spec_u384_val(&r), spec_u384_val(&r), spec_u384_val(&r2), r_p, r_p);
            lemma_p384_mont_add_congr(spec_u384_val(&u1_hh), spec_u384_val(&u1_hh), spec_u384_val(&two_u1_hh), v_p, v_p);
            assert(v_p + v_p == 2 * v_p);
            lemma_p384_mont_sub_congr(spec_u384_val(&r2), spec_u384_val(&hhh), spec_u384_val(&x3_tmp), r_p * r_p, h_p * h_p * h_p);
            lemma_p384_mont_sub_congr(spec_u384_val(&x3_tmp), spec_u384_val(&two_u1_hh), spec_u384_val(&x3), r_p * r_p - h_p * h_p * h_p, 2 * v_p);
            let x3_std = (r_p * r_p - h_p * h_p * h_p - 2 * v_p) % pi;

            lemma_p384_mont_sub_congr(spec_u384_val(&u1_hh), spec_u384_val(&x3), spec_u384_val(&u1_hh_minus_x3), v_p, x3_std);
            lemma_p384_mont_mul_congr(spec_u384_val(&r), spec_u384_val(&u1_hh_minus_x3), spec_u384_val(&r_term), r_p, v_p - x3_std);
            lemma_p384_mont_mul_congr(spec_u384_val(&s1), spec_u384_val(&hhh), spec_u384_val(&s1_hhh), s1_std, h_p * h_p * h_p);
            assert(s1_std * (h_p * h_p * h_p) == s1_std * h_p * h_p * h_p) by (nonlinear_arith);
            lemma_p384_mont_sub_congr(spec_u384_val(&r_term), spec_u384_val(&s1_hhh), spec_u384_val(&y3), r_p * (v_p - x3_std), s1_std * h_p * h_p * h_p);

            lemma_p384_mont_mul_congr(spec_u384_val(&p1.z), spec_u384_val(&p2.z), spec_u384_val(&z1z2), z1, z2);
            lemma_p384_mont_mul_congr(spec_u384_val(&z1z2), spec_u384_val(&h), spec_u384_val(&z3), z1 * z2, h_p);

            lemma_p384_point_wf_matches_std(&out);
            if spec_on_p384_jacobian_vals(st1.x, st1.y, st1.z)
                && spec_on_p384_jacobian_vals(st2.x, st2.y, st2.z)
            {
                lemma_p384_jac_add_on_curve(st1, st2);
            }
        }
    }
    out
}

pub proof fn lemma_p384_shamir_loop_on_curve(
    g: P384JacSpec,
    u1: nat,
    q: P384JacSpec,
    u2: nat,
    steps: nat,
)
    requires
        spec_on_p384_jacobian_vals(g.x, g.y, g.z),
        spec_on_p384_jacobian_vals(q.x, q.y, q.z),
    ensures
        ({
            let acc = spec_p384_shamir_loop(g, u1, q, u2, steps);
            acc.x < spec_p384_p()
                && acc.y < spec_p384_p()
                && acc.z < spec_p384_p()
                && spec_on_p384_jacobian_vals(acc.x, acc.y, acc.z)
        }),
    decreases steps,
{
    reveal(spec_p384_shamir_loop);
    lemma_p384_constants_facts();
    if steps == 0 || steps > 384 {
        reveal(spec_on_p384_jacobian_vals);
    } else {
        lemma_p384_shamir_loop_on_curve(g, u1, q, u2, (steps - 1) as nat);
        let prev = spec_p384_shamir_loop(g, u1, q, u2, (steps - 1) as nat);
        let bit_pos = (384 - steps) as nat;
        lemma_p384_jac_double_on_curve(prev);
        let d = spec_p384_jac_double(prev);
        if spec_p384_nat_bit(u1, bit_pos) != 0 {
            lemma_p384_jac_add_on_curve(d, g);
        }
        let after_g = if spec_p384_nat_bit(u1, bit_pos) != 0 {
            spec_p384_jac_add(d, g)
        } else {
            d
        };
        if spec_p384_nat_bit(u2, bit_pos) != 0 {
            lemma_p384_jac_add_on_curve(after_g, q);
        }
    }
}

/// Shamir's dual scalar multiplication `[u1] * G + [u2] * Q` in Montgomery Jacobian coordinates.
pub fn p384_shamir_mul_x(
    gx: &U384,
    gy: &U384,
    u1: &U384,
    qx: &U384,
    qy: &U384,
    u2: &U384,
) -> (res: Option<U384>)
    ensures
        res.is_some()
            <==> spec_p384_shamir_x(
                spec_u384_val(gx),
                spec_u384_val(gy),
                spec_u384_val(u1),
                spec_u384_val(qx),
                spec_u384_val(qy),
                spec_u384_val(u2),
            ).is_some(),
        res matches Some(ax) ==> (
            spec_u384_val(&ax) < spec_p384_p()
            && Some(spec_u384_val(&ax))
                == spec_p384_shamir_x(
                    spec_u384_val(gx),
                    spec_u384_val(gy),
                    spec_u384_val(u1),
                    spec_u384_val(qx),
                    spec_u384_val(qy),
                    spec_u384_val(u2),
                )
        ),
        (spec_on_p384_affine(spec_u384_val(gx), spec_u384_val(gy))
            && spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy)))
            ==> (match res {
                None => None,
                Some(ax) => Some(spec_u384_val(&ax)),
            })
                == (match spec_p384_add_affine(
                    spec_p384_scalar_mul(
                        spec_u384_val(u1),
                        P384Affine::Finite { x: spec_u384_val(gx), y: spec_u384_val(gy) },
                    ),
                    spec_p384_scalar_mul(
                        spec_u384_val(u2),
                        P384Affine::Finite { x: spec_u384_val(qx), y: spec_u384_val(qy) },
                    ),
                ) {
                    P384Affine::Infinity => None,
                    P384Affine::Finite { x, .. } => Some(x),
                }),
{
    let p = p384_p();
    let r2 = p384_r2_mod_p();
    let one = u384_one();
    proof {
        lemma_p384_constants_facts();
        lemma_u384_val_bound(gx);
        lemma_u384_val_bound(gy);
        lemma_u384_val_bound(qx);
        lemma_u384_val_bound(qy);
    }
    let one_m = p384_fp_mont_mul(&one, &r2);
    let gx_red = u384_reduce_once(gx, &p);
    let gy_red = u384_reduce_once(gy, &p);
    let qx_red = u384_reduce_once(qx, &p);
    let qy_red = u384_reduce_once(qy, &p);
    let g_m = P384Point {
        x: p384_fp_mont_mul(&gx_red, &r2),
        y: p384_fp_mont_mul(&gy_red, &r2),
        z: one_m,
    };
    let q_m = P384Point {
        x: p384_fp_mont_mul(&qx_red, &r2),
        y: p384_fp_mont_mul(&qy_red, &r2),
        z: one_m,
    };
    let ghost g_std = P384JacSpec {
        x: spec_u384_val(gx) % spec_p384_p(),
        y: spec_u384_val(gy) % spec_p384_p(),
        z: 1,
    };
    let ghost q_std = P384JacSpec {
        x: spec_u384_val(qx) % spec_p384_p(),
        y: spec_u384_val(qy) % spec_p384_p(),
        z: 1,
    };
    proof {
        let pv = spec_p384_p();
        let pi = pv as int;
        let r = pow_384();
        let rinv = spec_p384_rinv_mod_p();
        let k = (r * rinv) / pv;
        lemma_mod_small_int(1, pi);
        lemma_mont_to_eval(1, spec_u384_val(&one), spec_u384_val(&r2), spec_u384_val(&one_m), r, rinv, k, pv);
        lemma_mont_to_eval(spec_u384_val(gx), spec_u384_val(&gx_red), spec_u384_val(&r2), spec_u384_val(&g_m.x), r, rinv, k, pv);
        lemma_mont_to_eval(spec_u384_val(gy), spec_u384_val(&gy_red), spec_u384_val(&r2), spec_u384_val(&g_m.y), r, rinv, k, pv);
        lemma_mont_to_eval(spec_u384_val(qx), spec_u384_val(&qx_red), spec_u384_val(&r2), spec_u384_val(&q_m.x), r, rinv, k, pv);
        lemma_mont_to_eval(spec_u384_val(qy), spec_u384_val(&qy_red), spec_u384_val(&r2), spec_u384_val(&q_m.y), r, rinv, k, pv);
        lemma_p384_unmont_roundtrip(1);
        lemma_p384_unmont_roundtrip(spec_u384_val(gx));
        lemma_p384_unmont_roundtrip(spec_u384_val(gy));
        lemma_p384_unmont_roundtrip(spec_u384_val(qx));
        lemma_p384_unmont_roundtrip(spec_u384_val(qy));
    }

    let mut acc = p384_point_infinity_mont();
    proof {
        reveal(spec_p384_shamir_loop);
    }
    let mut i: usize = 0;
    while i < 384
        invariant
            0 <= i <= 384,
            spec_p384_jacobian_wf(&g_m),
            spec_p384_jacobian_wf(&q_m),
            spec_p384_jacobian_wf(&acc),
            spec_p384_point_std(&g_m) == g_std,
            spec_p384_point_std(&q_m) == q_std,
            g_std == (P384JacSpec {
                x: spec_u384_val(gx) % spec_p384_p(),
                y: spec_u384_val(gy) % spec_p384_p(),
                z: 1,
            }),
            q_std == (P384JacSpec {
                x: spec_u384_val(qx) % spec_p384_p(),
                y: spec_u384_val(qy) % spec_p384_p(),
                z: 1,
            }),
            spec_p384_point_std(&acc)
                == spec_p384_shamir_loop(
                    g_std,
                    spec_u384_val(u1),
                    q_std,
                    spec_u384_val(u2),
                    i as nat,
                ),
            (spec_on_p384_affine(spec_u384_val(gx), spec_u384_val(gy))
                && spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy)))
                ==> spec_on_p384_jacobian_vals(
                    spec_p384_point_std(&acc).x,
                    spec_p384_point_std(&acc).y,
                    spec_p384_point_std(&acc).z,
                ),
        decreases 384 - i,
    {
        let bit_pos = 383 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        acc = p384_point_double_mont(&acc);
        let b1 = (u1[word_idx] >> bit_shift) & 1;
        if b1 != 0 {
            acc = p384_point_add_mont(&acc, &g_m);
        }
        let b2 = (u2[word_idx] >> bit_shift) & 1;
        if b2 != 0 {
            acc = p384_point_add_mont(&acc, &q_m);
        }
        proof {
            reveal(spec_p384_shamir_loop);
            let steps: nat = (i + 1) as nat;
            assert(1 <= steps && steps <= 384);
            assert(((steps - 1) as nat) == (i as nat));
            assert(((384 - steps) as nat) == (bit_pos as nat));
            lemma_u384_bit_eq_nat_bit(u1, bit_pos as nat);
            lemma_u384_bit_eq_nat_bit(u2, bit_pos as nat);
            assert((b1 != 0) <==> (spec_p384_nat_bit(spec_u384_val(u1), bit_pos as nat) != 0));
            assert((b2 != 0) <==> (spec_p384_nat_bit(spec_u384_val(u2), bit_pos as nat) != 0));
            if spec_on_p384_affine(spec_u384_val(gx), spec_u384_val(gy))
                && spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy))
            {
                lemma_on_p384_affine_to_jacobian(spec_u384_val(gx), spec_u384_val(gy));
                lemma_on_p384_affine_to_jacobian(spec_u384_val(qx), spec_u384_val(qy));
                lemma_p384_shamir_loop_on_curve(
                    g_std,
                    spec_u384_val(u1),
                    q_std,
                    spec_u384_val(u2),
                    steps,
                );
            }
        }
        i += 1;
    }

    if u384_is_zero(&acc.z) {
        proof {
            reveal(spec_p384_shamir_x);
            lemma_p384_mont_zero_iff(spec_u384_val(&acc.z));
            lemma_u384_val_bound(u1);
            lemma_u384_val_bound(u2);
            if spec_on_p384_affine(spec_u384_val(gx), spec_u384_val(gy))
                && spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy))
            {
                lemma_p384_shamir_x_eq_affine(
                    spec_u384_val(gx),
                    spec_u384_val(gy),
                    spec_u384_val(u1),
                    spec_u384_val(qx),
                    spec_u384_val(qy),
                    spec_u384_val(u2),
                );
            }
        }
        return None;
    }
    let pm2 = p384_p_minus_2();
    let z_inv_m = p384_fp_pow_mod_mont(&acc.z, &pm2);
    let z_inv2_m = p384_fp_mont_mul(&z_inv_m, &z_inv_m);
    let ax_m = p384_fp_mont_mul(&acc.x, &z_inv2_m);
    let ax = p384_fp_mont_mul(&ax_m, &one);
    proof {
        reveal(spec_p384_shamir_x);
        lemma_p384_constants_facts();
        lemma_p384_mont_zero_iff(spec_u384_val(&acc.z));
        let pv = spec_p384_p();
        let pi = pv as int;
        let acc_std = spec_p384_point_std(&acc);
        lemma_p384_point_wf_matches_std(&acc);
        lemma_mod_small_int(acc_std.x as int, pi);
        let z_inv = spec_p384_pow_mod(acc_std.z, (pv - 2) as nat, pv);
        lemma_p384_pow_mod_bound(acc_std.z, (pv - 2) as nat, pv);
        lemma_mod_small_int(z_inv as int, pi);
        lemma_p384_mont_mul_congr(
            spec_u384_val(&z_inv_m),
            spec_u384_val(&z_inv_m),
            spec_u384_val(&z_inv2_m),
            z_inv as int,
            z_inv as int,
        );
        lemma_p384_mont_mul_congr(
            spec_u384_val(&acc.x),
            spec_u384_val(&z_inv2_m),
            spec_u384_val(&ax_m),
            acc_std.x as int,
            (z_inv as int) * (z_inv as int),
        );
        assert((acc_std.x as int) * ((z_inv as int) * (z_inv as int)) == ((acc_std.x * z_inv * z_inv) as int))
            by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mod_bound((acc_std.x * z_inv * z_inv) as int, pi);
        assert(spec_p384_unmont(spec_u384_val(&ax_m)) == (acc_std.x * z_inv * z_inv) % pv);
        assert(spec_u384_val(&one) == 1);
        assert(spec_u384_val(&ax_m) * 1 == spec_u384_val(&ax_m));
        lemma_mod_small_int(spec_u384_val(&ax_m) as int, pi);
        assert((spec_u384_val(&ax) * pow_384()) % pv == spec_u384_val(&ax_m));
        lemma_p384_unmont_roundtrip(spec_u384_val(&ax));
        lemma_mod_small_int(spec_u384_val(&ax) as int, pi);
        assert(spec_u384_val(&ax) == spec_p384_unmont(spec_u384_val(&ax_m)));
        lemma_u384_val_bound(u1);
        lemma_u384_val_bound(u2);
        if spec_on_p384_affine(spec_u384_val(gx), spec_u384_val(gy))
            && spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy))
        {
            lemma_p384_shamir_x_eq_affine(
                spec_u384_val(gx),
                spec_u384_val(gy),
                spec_u384_val(u1),
                spec_u384_val(qx),
                spec_u384_val(qy),
                spec_u384_val(u2),
            );
        }
    }
    Some(ax)
}

/// Canonical ASN.1 DER positive `INTEGER` decoder specification for 48-byte P-384 scalars.
pub open spec fn spec_decode_der_int48(sig_der: Seq<u8>, pos: int) -> Option<(Seq<u8>, int)> {
    if pos < 0 || pos + 3 > sig_der.len() || sig_der[pos] != 0x02u8 {
        None
    } else {
        let ilen = sig_der[pos + 1] as int;
        let body_start = pos + 2;
        if ilen == 0 || ilen > 49 || body_start + ilen > sig_der.len() {
            None
        } else if (sig_der[body_start] & 0x80u8) != 0u8 {
            None
        } else if sig_der[body_start] == 0x00u8 {
            if ilen < 2 || (sig_der[body_start + 1] & 0x80u8) == 0u8 {
                None
            } else {
                let val_len = ilen - 1;
                let pad = (48 - val_len) as nat;
                let out_seq = Seq::new(pad, |_j: int| 0u8)
                    + sig_der.subrange(body_start + 1, body_start + ilen);
                Some((out_seq, body_start + ilen))
            }
        } else if ilen > 48 {
            None
        } else {
            let val_len = ilen;
            let pad = (48 - val_len) as nat;
            let out_seq = Seq::new(pad, |_j: int| 0u8)
                + sig_der.subrange(body_start, body_start + ilen);
            Some((out_seq, body_start + ilen))
        }
    }
}

/// Decode an ASN.1 DER positive `INTEGER` at `buf[pos..]` into a 48-byte big-endian scalar.
pub fn decode_der_integer_48(buf: &[u8], pos: usize) -> (res: Option<([u8; 48], usize)>)
    requires
        pos <= buf@.len(),
    ensures
        res matches Some((_, next)) ==> pos < next && next <= buf@.len(),
        res.is_some() <==> spec_decode_der_int48(buf@, pos as int).is_some(),
        res matches Some((arr, next)) ==>
            arr@.len() == 48
            && spec_decode_der_int48(buf@, pos as int) == Some((arr@, next as int)),
{
    let total = buf.len();
    if pos > total || total - pos < 3 {
        return None;
    }
    if buf[pos] != 0x02 {
        return None;
    }
    let ilen = buf[pos + 1] as usize;
    let body_start = pos + 2;
    if ilen == 0 || ilen > total - body_start {
        return None;
    }
    let next_pos = body_start + ilen;
    // ITU-T X.690 §8.3.2 / §8.3.3 canonical positive DER INTEGER:
    // reject negative integers (`MSB == 1`) and non-minimal leading `0x00` bytes.
    if (buf[body_start] & 0x80) != 0 {
        return None;
    }
    let (val_start, val_len) = if buf[body_start] == 0x00 {
        if ilen < 2 || (buf[body_start + 1] & 0x80) == 0 {
            return None;
        }
        if ilen > 49 {
            return None;
        }
        (body_start + 1, ilen - 1)
    } else {
        if ilen > 48 {
            return None;
        }
        (body_start, ilen)
    };
    let mut out = [0u8; 48];
    let pad = 48 - val_len;
    // Iterate downward (`rem` -> `0`) so LLVM emits a `dec`/`cmp` loop instead of
    // strength-reducing `pad + i` into `neg(val_len)` + `inc; jne`.
    let mut rem: usize = val_len;
    while rem > 0
        invariant
            0 <= rem <= val_len,
            val_len <= 48,
            pad == 48 - val_len,
            val_start + val_len <= total,
            total == buf@.len(),
            forall|j: int| 0 <= j < (pad as int) ==> #[trigger] out@[j] == 0u8,
            forall|idx: int|
                (pad + rem) as int <= idx < 48
                    ==> #[trigger] out@[idx] == buf@[(val_start as int) + (idx - (pad as int))],
        decreases rem,
    {
        rem -= 1;
        let ghost prev_out = out@;
        out[pad + rem] = buf[val_start + rem];
        proof {
            assert forall|j: int| 0 <= j < (pad as int) implies #[trigger] out@[j] == 0u8 by {
                assert(out@[j] == prev_out[j]);
            }
            assert forall|idx: int|
                (pad + rem) as int <= idx < 48 implies
                #[trigger] out@[idx] == buf@[(val_start as int) + (idx - (pad as int))] by {
                if idx > (pad + rem) as int {
                    assert(out@[idx] == prev_out[idx]);
                }
            }
        }
    }
    proof {
        let expected = Seq::new(pad as nat, |_j: int| 0u8)
            + buf@.subrange(val_start as int, (val_start + val_len) as int);
        assert(out@ =~= expected);
    }
    Some((out, next_pos))
}


} // verus!
