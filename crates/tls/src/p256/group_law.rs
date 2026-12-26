//! P-256 canonical affine Weierstrass group law, Jacobian refinement, and Abelian group proofs.

use vstd::prelude::*;

use super::arith32::*;
#[cfg(verus_only)]
use super::arith64::*;
#[cfg(verus_only)]
use super::inv::*;
#[cfg(verus_only)]
use super::number_theory::*;
#[cfg(verus_only)]
use crate::math::*;

verus! {

// ---------------------------------------------------------------------------
// Canonical Affine Weierstrass Group Law & Jacobian Refinement on P-256
// ---------------------------------------------------------------------------

/// Canonical affine point on NIST P-256 (`Infinity` = group identity `O`, or `Finite { x, y }`).
pub enum P256Affine {
    Infinity,
    Finite { x: nat, y: nat },
}

/// Well-formedness / curve membership of an affine P-256 point (`O` or finite `(x, y)` on curve).
pub open spec fn spec_affine_wf(pt: P256Affine) -> bool {
    match pt {
        P256Affine::Infinity => true,
        P256Affine::Finite { x, y } => spec_on_p256_affine(x, y),
    }
}

/// Canonical coordinate pair encoding (`Infinity -> (0, 0)`, `Finite { x, y } -> (x, y)`).
pub open spec fn spec_affine_coords(pt: P256Affine) -> (nat, nat) {
    match pt {
        P256Affine::Infinity => (0, 0),
        P256Affine::Finite { x, y } => (x, y),
    }
}

pub open spec fn spec_p256_gx() -> nat {
    spec_u256_val(&spec_p256_gx_limbs())
}

pub open spec fn spec_p256_gy() -> nat {
    spec_u256_val(&spec_p256_gy_limbs())
}

/// Canonical NIST P-256 generator point `G = (G_x, G_y)`.
pub open spec fn spec_p256_g() -> P256Affine {
    P256Affine::Finite { x: spec_p256_gx(), y: spec_p256_gy() }
}

/// Textbook affine Weierstrass chord-and-tangent group law on NIST P-256 (`y^2 = x^3 - 3x + b mod p`).
pub open spec fn spec_p256_add_affine(p1: P256Affine, p2: P256Affine) -> P256Affine {
    let p = spec_p256_p();
    match (p1, p2) {
        (P256Affine::Infinity, _) => p2,
        (_, P256Affine::Infinity) => p1,
        (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) => {
            if x1 == x2 {
                if (y1 + y2) % p == 0 {
                    P256Affine::Infinity
                } else {
                    let lam = (((3 * x1 * x1 + ((p - 3) as nat)) % p)
                        * spec_fp_inv((2 * y1) % p))
                        % p;
                    let x3 = ((lam * lam + 2 * p - 2 * x1) as nat) % p;
                    let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
                    P256Affine::Finite { x: x3, y: y3 }
                }
            } else {
                let lam = ((((y2 + p - y1) as nat) % p)
                    * spec_fp_inv(((x2 + p - x1) as nat) % p))
                    % p;
                let x3 = ((lam * lam + 2 * p - x1 - x2) as nat) % p;
                let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
                P256Affine::Finite { x: x3, y: y3 }
            }
        }
    }
}

/// Canonical affine point negation `-P` on NIST P-256 (`(x, y) -> (x, (p - y) mod p)`, `O -> O`).
pub open spec fn spec_p256_neg_affine(pt: P256Affine) -> P256Affine {
    let p = spec_p256_p();
    match pt {
        P256Affine::Infinity => P256Affine::Infinity,
        P256Affine::Finite { x, y } => P256Affine::Finite {
            x,
            y: ((p - (y % p)) as nat) % p,
        },
    }
}

/// `(0, 0)` is NOT on NIST P-256 since `b mod p != 0`.
pub proof fn lemma_p256_zero_zero_not_on_curve()
    ensures
        !spec_on_p256_affine(0, 0),
{
    assert(!spec_on_p256_affine(0, 0)) by (compute_only);
}

/// Generator `G` is a well-formed finite point on NIST P-256.
pub proof fn lemma_p256_g_wf()
    ensures
        spec_affine_wf(spec_p256_g()),
        spec_on_p256_affine(spec_p256_gx(), spec_p256_gy()),
{
    lemma_base_point_on_p256_curve();
}

/// For any well-formed affine P-256 point, `(0, 0)` uniquely encodes `Infinity`.
pub proof fn lemma_affine_wf_coords_zero_iff_inf(pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        (spec_affine_coords(pt) == (0nat, 0nat)) <==> (pt == P256Affine::Infinity),
        pt != P256Affine::Infinity
            ==> spec_on_p256_affine(spec_affine_coords(pt).0, spec_affine_coords(pt).1),
{
    lemma_p256_zero_zero_not_on_curve();
}

// ---------------------------------------------------------------------------
// Jacobian Point Arithmetic on P-256 (y^2 = x^3 - 3x + b mod p)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct P256Point {
    pub x: U256,
    pub y: U256,
    pub z: U256,
}

/// Canonical field-element invariant (`X, Y, Z < p`) for a Jacobian coordinate triple.
pub open spec fn spec_jacobian_wf(pt: &P256Point) -> bool {
    spec_u256_val(&pt.x) < spec_p256_p()
        && spec_u256_val(&pt.y) < spec_p256_p()
        && spec_u256_val(&pt.z) < spec_p256_p()
}

/// Mathematical Jacobian Weierstrass curve membership on P-256: either `Z == 0` (point at infinity)
/// or `Y^2 == X^3 - 3 X Z^4 + b Z^6 (mod p)`.
pub open spec fn spec_on_p256_jacobian(pt: &P256Point) -> bool {
    let p = spec_p256_p();
    let x = spec_u256_val(&pt.x);
    let y = spec_u256_val(&pt.y);
    let z = spec_u256_val(&pt.z);
    let z2 = z * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    spec_jacobian_wf(pt)
        && (z == 0
            || ((y * y) % p)
                == ((x * x * x + ((p - 3) as nat) * x * z4 + spec_p256_b() * z6) % p))
}

proof fn lemma_square_congr_mod_p(u: int, v: int, k: int, p: int)
    requires
        u == v + k * p,
    ensures
        u * u == v * v + (2 * v * k + k * k * p) * p,
{
    assert(u * u == v * v + 2 * v * (k * p) + (k * p) * (k * p)) by (nonlinear_arith)
        requires
            u == v + k * p,
    ;
    assert(2 * v * (k * p) + (k * p) * (k * p) == (2 * v * k + k * k * p) * p)
        by (nonlinear_arith);
}

proof fn lemma_cube_congr_mod_p(u: int, v: int, k: int, p: int) -> (kc: int)
    requires
        u == v + k * p,
    ensures
        u * (u * u) == v * v * v + kc * p,
{
    lemma_square_congr_mod_p(u, v, k, p);
    let ks = 2 * v * k + k * k * p;
    let u2 = u * u;
    let v2 = v * v;
    let kp = k * p;
    let ksp = ks * p;
    assert(u2 == v2 + ksp);
    assert((v + kp) * (v2 + ksp) == v * v2 + v * ksp + kp * v2 + kp * ksp) by (nonlinear_arith);
    assert(v * ksp == (v * ks) * p) by (nonlinear_arith)
        requires
            ksp == ks * p,
    ;
    assert(kp * v2 == (k * v2) * p) by (nonlinear_arith)
        requires
            kp == k * p,
    ;
    assert(kp * ksp == (k * ks * p) * p) by (nonlinear_arith)
        requires
            kp == k * p,
            ksp == ks * p,
    ;
    let kc = v * ks + k * v2 + k * ks * p;
    assert(kc * p == (v * ks) * p + (k * v2) * p + (k * ks * p) * p) by (nonlinear_arith)
        requires
            kc == v * ks + k * v2 + k * ks * p,
    ;
    assert(u * u2 == (v + kp) * (v2 + ksp)) by (nonlinear_arith)
        requires
            u == v + kp,
            u2 == v2 + ksp,
    ;
    assert(v * v2 == v * v * v) by (nonlinear_arith)
        requires
            v2 == v * v,
    ;
    kc
}

proof fn lemma_prod_one_mod_p(a: int, b: int, ka: int, kb: int, p: int) -> (kc: int)
    requires
        a == 1 + ka * p,
        b == 1 + kb * p,
    ensures
        a * b == 1 + kc * p,
{
    let kc = ka + kb + ka * kb * p;
    assert((1 + ka * p) * (1 + kb * p) == 1 + ka * p + kb * p + ka * kb * p * p)
        by (nonlinear_arith);
    assert(ka * p + kb * p + ka * kb * p * p == kc * p) by (nonlinear_arith)
        requires
            kc == ka + kb + ka * kb * p,
    ;
    assert(a * b == (1 + ka * p) * (1 + kb * p)) by (nonlinear_arith)
        requires
            a == 1 + ka * p,
            b == 1 + kb * p,
    ;
    kc
}

/// Machine-checked proof that projecting a non-infinity Jacobian point `(X : Y : Z)` on P-256
/// via `x = X * Z^-2 mod p`, `y = Y * Z^-3 mod p` yields an affine point `(x, y)` on P-256.
pub proof fn lemma_affine_projection_on_curve(pt: &P256Point, z_inv: nat, ax: nat, ay: nat)
    requires
        spec_on_p256_jacobian(pt),
        spec_u256_val(&pt.z) != 0,
        (spec_u256_val(&pt.z) * z_inv) % spec_p256_p() == 1,
        ax == (spec_u256_val(&pt.x) * ((z_inv * z_inv) % spec_p256_p())) % spec_p256_p(),
        ay == (spec_u256_val(&pt.y) * ((((z_inv * z_inv) % spec_p256_p()) * z_inv) % spec_p256_p()))
            % spec_p256_p(),
    ensures
        spec_on_p256_affine(ax, ay),
{
    lemma_p256_constants_facts();
    let p = spec_p256_p() as int;
    let x = spec_u256_val(&pt.x) as int;
    let y = spec_u256_val(&pt.y) as int;
    let z = spec_u256_val(&pt.z) as int;
    let zi = z_inv as int;
    let axi = ax as int;
    let ayi = ay as int;
    let bi = spec_p256_b() as int;
    let zi2_m = (zi * zi) % p;
    let zi3_m = (zi2_m * zi) % p;
    assert(0 <= axi < p) by (nonlinear_arith)
        requires
            p > 3,
            axi == (x * zi2_m) % p,
    ;
    assert(0 <= ayi < p) by (nonlinear_arith)
        requires
            p > 3,
            ayi == (y * zi3_m) % p,
    ;

    let q_zi2 = (zi * zi) / p;
    assert(zi * zi == q_zi2 * p + zi2_m) by (nonlinear_arith)
        requires
            p > 0,
            q_zi2 == (zi * zi) / p,
            zi2_m == (zi * zi) % p,
    ;
    let q_zi3 = (zi2_m * zi) / p;
    assert(zi2_m * zi == q_zi3 * p + zi3_m) by (nonlinear_arith)
        requires
            p > 0,
            q_zi3 == (zi2_m * zi) / p,
            zi3_m == (zi2_m * zi) % p,
    ;
    let q_ax = (x * zi2_m) / p;
    assert(x * zi2_m == q_ax * p + axi) by (nonlinear_arith)
        requires
            p > 0,
            q_ax == (x * zi2_m) / p,
            axi == (x * zi2_m) % p,
    ;
    let q_ay = (y * zi3_m) / p;
    assert(y * zi3_m == q_ay * p + ayi) by (nonlinear_arith)
        requires
            p > 0,
            q_ay == (y * zi3_m) / p,
            ayi == (y * zi3_m) % p,
    ;
    let q_z = (z * zi) / p;
    assert(z * zi == 1 + q_z * p) by (nonlinear_arith)
        requires
            p > 0,
            q_z == (z * zi) / p,
            (z * zi) % p == 1,
    ;

    let z2 = z * z;
    let z3 = z2 * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    let zzi = z * zi;
    lemma_square_congr_mod_p(zzi, 1, q_z, p);
    let k_zzi2 = 2 * 1 * q_z + q_z * q_z * p;
    assert(zzi * zzi == z2 * (zi * zi)) by (nonlinear_arith)
        requires
            zzi == z * zi,
            z2 == z * z,
    ;
    assert(z2 * (zi * zi) == z2 * q_zi2 * p + z2 * zi2_m) by (nonlinear_arith)
        requires
            zi * zi == q_zi2 * p + zi2_m,
    ;
    let k2 = k_zzi2 - z2 * q_zi2;
    assert(k2 * p == k_zzi2 * p - z2 * q_zi2 * p) by (nonlinear_arith)
        requires
            k2 == k_zzi2 - z2 * q_zi2,
    ;
    assert(z2 * zi2_m == 1 + k2 * p);

    let k_z3_raw = lemma_prod_one_mod_p(z2 * zi2_m, zzi, k2, q_z, p);
    assert((z2 * zi2_m) * zzi == z3 * (zi2_m * zi)) by (nonlinear_arith)
        requires
            z3 == z2 * z,
            zzi == z * zi,
    ;
    assert(z3 * (zi2_m * zi) == z3 * q_zi3 * p + z3 * zi3_m) by (nonlinear_arith)
        requires
            zi2_m * zi == q_zi3 * p + zi3_m,
    ;
    let k3 = k_z3_raw - z3 * q_zi3;
    assert(k3 * p == k_z3_raw * p - z3 * q_zi3 * p) by (nonlinear_arith)
        requires
            k3 == k_z3_raw - z3 * q_zi3,
    ;
    assert(z3 * zi3_m == 1 + k3 * p);

    assert(z2 * (x * zi2_m) == x * (z2 * zi2_m)) by (nonlinear_arith);
    assert(z2 * (x * zi2_m) == z2 * q_ax * p + z2 * axi) by (nonlinear_arith)
        requires
            x * zi2_m == q_ax * p + axi,
    ;
    assert(x * (z2 * zi2_m) == x + x * k2 * p) by (nonlinear_arith)
        requires
            z2 * zi2_m == 1 + k2 * p,
    ;
    let kx = x * k2 - z2 * q_ax;
    assert(kx * p == x * k2 * p - z2 * q_ax * p) by (nonlinear_arith)
        requires
            kx == x * k2 - z2 * q_ax,
    ;
    let u_ax = z2 * axi;
    assert(u_ax == x + kx * p);

    assert(z3 * (y * zi3_m) == y * (z3 * zi3_m)) by (nonlinear_arith);
    assert(z3 * (y * zi3_m) == z3 * q_ay * p + z3 * ayi) by (nonlinear_arith)
        requires
            y * zi3_m == q_ay * p + ayi,
    ;
    assert(y * (z3 * zi3_m) == y + y * k3 * p) by (nonlinear_arith)
        requires
            z3 * zi3_m == 1 + k3 * p,
    ;
    let ky = y * k3 - z3 * q_ay;
    assert(ky * p == y * k3 * p - z3 * q_ay * p) by (nonlinear_arith)
        requires
            ky == y * k3 - z3 * q_ay,
    ;
    let u_ay = z3 * ayi;
    assert(u_ay == y + ky * p);

    let jac_lhs = y * y;
    let jac_rhs = x * x * x + (p - 3) * x * z4 + bi * z6;
    let q_jl = jac_lhs / p;
    let q_jr = jac_rhs / p;
    let rem_j = jac_lhs % p;
    assert(jac_lhs == q_jl * p + rem_j && jac_rhs == q_jr * p + rem_j) by (nonlinear_arith)
        requires
            p > 0,
            q_jl == jac_lhs / p,
            q_jr == jac_rhs / p,
            rem_j == jac_lhs % p,
            jac_lhs % p == jac_rhs % p,
    ;

    let aff_lhs = ayi * ayi;
    let aff_rhs = axi * axi * axi + (p - 3) * axi + bi;
    assert(z6 == z3 * z3) by (nonlinear_arith)
        requires
            z2 == z * z,
            z3 == z2 * z,
            z4 == z2 * z2,
            z6 == z4 * z2,
    ;
    lemma_square_congr_mod_p(u_ay, y, ky, p);
    let kw_lhs = 2 * y * ky + ky * ky * p;
    assert(u_ay * u_ay == z6 * aff_lhs) by (nonlinear_arith)
        requires
            u_ay == z3 * ayi,
            z6 == z3 * z3,
            aff_lhs == ayi * ayi,
    ;
    assert(z6 * aff_lhs == jac_lhs + kw_lhs * p);

    let kw_x3 = lemma_cube_congr_mod_p(u_ax, x, kx, p);
    assert(z6 == z2 * (z2 * z2)) by (nonlinear_arith)
        requires
            z4 == z2 * z2,
            z6 == z4 * z2,
    ;
    assert(u_ax * (u_ax * u_ax) == z6 * (axi * axi * axi)) by (nonlinear_arith)
        requires
            u_ax == z2 * axi,
            z6 == z2 * (z2 * z2),
    ;
    assert(z6 * (axi * axi * axi) == x * x * x + kw_x3 * p);

    assert(z6 * ((p - 3) * axi) == (p - 3) * z4 * u_ax) by (nonlinear_arith)
        requires
            u_ax == z2 * axi,
            z6 == z4 * z2,
    ;
    assert((p - 3) * z4 * u_ax == (p - 3) * x * z4 + ((p - 3) * z4 * kx) * p) by (nonlinear_arith)
        requires
            u_ax == x + kx * p,
    ;
    assert(z6 * aff_rhs == z6 * (axi * axi * axi) + z6 * ((p - 3) * axi) + bi * z6)
        by (nonlinear_arith)
        requires
            aff_rhs == axi * axi * axi + (p - 3) * axi + bi,
    ;
    let kw_rhs = kw_x3 + (p - 3) * z4 * kx;
    assert(kw_rhs * p == kw_x3 * p + ((p - 3) * z4 * kx) * p) by (nonlinear_arith)
        requires
            kw_rhs == kw_x3 + (p - 3) * z4 * kx,
    ;
    assert(z6 * aff_rhs == jac_rhs + kw_rhs * p);

    let diff_aff = aff_rhs - aff_lhs;
    let dq_j = (q_jr - q_jl) + (kw_rhs - kw_lhs);
    assert(z6 * diff_aff == z6 * aff_rhs - z6 * aff_lhs) by (nonlinear_arith)
        requires
            diff_aff == aff_rhs - aff_lhs,
    ;
    assert(dq_j * p == q_jr * p - q_jl * p + kw_rhs * p - kw_lhs * p) by (nonlinear_arith)
        requires
            dq_j == (q_jr - q_jl) + (kw_rhs - kw_lhs),
    ;
    assert(z6 * diff_aff == dq_j * p);

    let k6 = lemma_prod_one_mod_p(z3 * zi3_m, z3 * zi3_m, k3, k3, p);
    let zi6 = zi3_m * zi3_m;
    assert((z3 * zi3_m) * (z3 * zi3_m) == z6 * zi6) by (nonlinear_arith)
        requires
            z6 == z3 * z3,
            zi6 == zi3_m * zi3_m,
    ;
    assert(z6 * zi6 == 1 + k6 * p);

    assert((z6 * diff_aff) * zi6 == diff_aff * (z6 * zi6)) by (nonlinear_arith);
    assert((dq_j * p) * zi6 == (dq_j * zi6) * p) by (nonlinear_arith);
    assert(diff_aff * (1 + k6 * p) == diff_aff + (diff_aff * k6) * p) by (nonlinear_arith);
    let kw_aff = dq_j * zi6 - diff_aff * k6;
    assert(kw_aff * p == (dq_j * zi6) * p - (diff_aff * k6) * p) by (nonlinear_arith)
        requires
            kw_aff == dq_j * zi6 - diff_aff * k6,
    ;
    assert(aff_rhs - aff_lhs == kw_aff * p);
    lemma_mod_congruent_eq(aff_lhs, aff_rhs, kw_aff, p);
}

// ---------------------------------------------------------------------------
// Prime Field `F_p` Cancellation, Quotient Uniqueness, & Weierstrass Closure
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_fp_nonzero_prod(a: nat, b: nat)
    requires
        a % spec_p256_p() != 0,
        b % spec_p256_p() != 0,
    ensures
        (a * b) % spec_p256_p() != 0,
{
    lemma_p256_p_is_prime();
    if (a * b) % spec_p256_p() == 0 {
        lemma_euclid_prime(spec_p256_p(), a, b);
    }
}

pub(crate) proof fn lemma_fp_mul_cancel(c: nat, a: nat, b: nat)
    requires
        c % spec_p256_p() != 0,
        (c * a) % spec_p256_p() == (c * b) % spec_p256_p(),
    ensures
        a % spec_p256_p() == b % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let ci = spec_fp_inv(c);
    lemma_fp_inv_props(c);
    lemma_mod_idem_nat(ci, p);
    lemma_mod_idem_nat(c * a, p);
    lemma_mod_idem_nat(c * b, p);
    lemma_mod_mul_nat(ci, ci, c * a, (c * a) % p, p);
    lemma_mod_mul_nat(ci, ci, c * b, (c * b) % p, p);
    assert(ci * (c * a) == (ci * c) * a) by (nonlinear_arith);
    assert(ci * (c * b) == (ci * c) * b) by (nonlinear_arith);
    lemma_mod_small_int(1, p as int);
    lemma_mod_mul_nat(ci * c, 1, a, a, p);
    lemma_mod_mul_nat(ci * c, 1, b, b, p);
    assert(1nat * a == a && 1nat * b == b);
}

pub(crate) proof fn lemma_fp_cancel_int(c: nat, a: int, b: int)
    requires
        c % spec_p256_p() != 0,
        ((c as int) * a) % (spec_p256_p() as int) == ((c as int) * b) % (spec_p256_p() as int),
    ensures
        a % (spec_p256_p() as int) == b % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_div_decomp_int(a, pi);
    lemma_mod_div_decomp_int(b, pi);
    let ra: nat = (a % pi) as nat;
    let rb: nat = (b % pi) as nat;
    lemma_mod_small_int(ra as int, pi);
    lemma_mod_small_int(rb as int, pi);
    lemma_mod_idem_nat(c, p);
    lemma_mod_mul_int(c as int, c as int, a, ra as int, pi);
    lemma_mod_mul_int(c as int, c as int, b, rb as int, pi);
    assert(((c * ra) % p) as int == ((c as int) * (ra as int)) % pi);
    assert(((c * rb) % p) as int == ((c as int) * (rb as int)) % pi);
    lemma_fp_mul_cancel(c, ra, rb);
    lemma_mod_small_int(ra as int, pi);
    lemma_mod_small_int(rb as int, pi);
    assert(ra % p == ra && rb % p == rb);
}

proof fn lemma_fp_unique_quotient(num: nat, den: nat, q: nat)
    requires
        den % spec_p256_p() != 0,
        q < spec_p256_p(),
        (q * den) % spec_p256_p() == num % spec_p256_p(),
    ensures
        q == ((num % spec_p256_p()) * spec_fp_inv(den % spec_p256_p())) % spec_p256_p(),
        q == (num * spec_fp_inv(den)) % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_fp_inv_props(den);
    let inv = spec_fp_inv(den);
    let target = ((num % p) * inv) % p;
    lemma_mod_idem_nat(num, p);
    lemma_mod_idem_nat(inv, p);
    lemma_mod_mul_nat(num % p, num, inv, inv, p);
    assert(target == (num * inv) % p);
    lemma_mod_idem_nat(target, p);
    lemma_mod_mul_nat(den, den, target, num * inv, p);
    assert(den * (num * inv) == (den * inv) * num) by (nonlinear_arith);
    lemma_mod_small_int(1, p as int);
    lemma_mod_mul_nat(den * inv, 1, num, num, p);
    assert(1nat * num == num);
    assert((den * target) % p == num % p);
    assert(den * q == q * den) by (nonlinear_arith);
    lemma_fp_mul_cancel(den, q, target);
    lemma_mod_small_int(q as int, p as int);
    lemma_mod_small_int(target as int, p as int);
}

pub(crate) proof fn lemma_fp_inv_one()
    ensures
        spec_fp_inv(1) == 1,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_mod_small_int(1, p as int);
    lemma_fp_inv_props(1);
    let inv = spec_fp_inv(1);
    assert(1nat * inv == inv);
    lemma_mod_small_int(inv as int, p as int);
}

pub(crate) proof fn lemma_fp_same_square_eq_or_neg(a: nat, b: nat)
    requires
        a < spec_p256_p(),
        b < spec_p256_p(),
        (a * a) % spec_p256_p() == (b * b) % spec_p256_p(),
    ensures
        a == b || (a + b) % spec_p256_p() == 0,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let diff: nat = (a + p - b) as nat;
    let sum: nat = a + b;
    let ai = a as int;
    let bi = b as int;
    assert((diff as int) == ai - bi + pi);
    assert((diff as int) * (sum as int) == (ai * ai - bi * bi) + sum as int * pi)
        by (nonlinear_arith)
        requires
            (diff as int) == ai - bi + pi,
            (sum as int) == ai + bi,
    ;
    lemma_mod_sub_int(ai * ai, bi * bi, bi * bi, bi * bi, pi);
    lemma_mod_small_int(0, pi);
    assert((ai * ai - bi * bi) % pi == 0);
    lemma_mod_congruent_eq(ai * ai - bi * bi, (diff as int) * (sum as int), sum as int, pi);
    assert(((diff * sum) % p) as int == ((diff as int) * (sum as int)) % pi);
    assert((diff * sum) % p == 0);
    lemma_p256_p_is_prime();
    lemma_euclid_prime(p, diff, sum);
    if diff % p == 0 {
        let q = diff / p;
        assert(diff == q * p) by (nonlinear_arith)
            requires
                p > 0,
                q == diff / p,
                diff % p == 0,
        ;
        assert(0 < diff && diff < 2 * p);
        assert(q == 1) by (nonlinear_arith)
            requires
                p > 0,
                0 < diff < 2 * p,
                diff == q * p,
        ;
        assert(a == b);
    }
}

/// Certify `spec_p256_add_affine((x1, y1), (x1, y1)) == (x3, y3)` using only modular multiplications.
pub proof fn lemma_certify_p256_dbl_with_slope(x1: nat, y1: nat, lam: nat, x3: nat, y3: nat)
    requires
        x1 < spec_p256_p(),
        y1 < spec_p256_p(),
        y1 != 0,
        lam < spec_p256_p(),
        x3 < spec_p256_p(),
        y3 < spec_p256_p(),
        (lam * ((2 * y1) % spec_p256_p())) % spec_p256_p()
            == (3 * x1 * x1 + ((spec_p256_p() - 3) as nat)) % spec_p256_p(),
        x3 == ((lam * lam + 2 * spec_p256_p() - 2 * x1) as nat) % spec_p256_p(),
        y3 == ((lam * ((x1 + spec_p256_p() - x3) as nat) + spec_p256_p() - y1) as nat)
            % spec_p256_p(),
    ensures
        spec_p256_add_affine(
            P256Affine::Finite { x: x1, y: y1 },
            P256Affine::Finite { x: x1, y: y1 },
        ) == (P256Affine::Finite { x: x3, y: y3 }),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_mod_small_int(2, p as int);
    lemma_mod_small_int(y1 as int, p as int);
    lemma_fp_nonzero_prod(2, y1);
    assert(y1 + y1 == 2 * y1);
    assert((y1 + y1) % p != 0);
    let den = (2 * y1) % p;
    lemma_mod_idem_nat(2 * y1, p);
    let num = 3 * x1 * x1 + ((p - 3) as nat);
    lemma_fp_unique_quotient(num, den, lam);
    assert(spec_fp_inv(den % p) == spec_fp_inv(den));
}

/// Certify `spec_p256_add_affine((x1, y1), (x2, y2)) == (x3, y3)` (`x1 != x2`) using only modular multiplications.
pub proof fn lemma_certify_p256_add_with_slope(
    x1: nat,
    y1: nat,
    x2: nat,
    y2: nat,
    lam: nat,
    x3: nat,
    y3: nat,
)
    requires
        x1 < spec_p256_p(),
        y1 < spec_p256_p(),
        x2 < spec_p256_p(),
        y2 < spec_p256_p(),
        x1 != x2,
        lam < spec_p256_p(),
        x3 < spec_p256_p(),
        y3 < spec_p256_p(),
        (lam * (((x2 + spec_p256_p() - x1) as nat) % spec_p256_p())) % spec_p256_p()
            == ((y2 + spec_p256_p() - y1) as nat) % spec_p256_p(),
        x3 == ((lam * lam + 2 * spec_p256_p() - x1 - x2) as nat) % spec_p256_p(),
        y3 == ((lam * ((x1 + spec_p256_p() - x3) as nat) + spec_p256_p() - y1) as nat)
            % spec_p256_p(),
    ensures
        spec_p256_add_affine(
            P256Affine::Finite { x: x1, y: y1 },
            P256Affine::Finite { x: x2, y: y2 },
        ) == (P256Affine::Finite { x: x3, y: y3 }),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let dx_raw: nat = (x2 + p - x1) as nat;
    if dx_raw % p == 0 {
        let q = dx_raw / p;
        assert(dx_raw == q * p) by (nonlinear_arith)
            requires
                p > 0,
                q == dx_raw / p,
                dx_raw % p == 0,
        ;
        assert(0 < dx_raw < 2 * p);
        assert(q == 1) by (nonlinear_arith)
            requires
                p > 0,
                0 < dx_raw < 2 * p,
                dx_raw == q * p,
        ;
        assert(false);
    }
    let den = dx_raw % p;
    lemma_mod_idem_nat(dx_raw, p);
    let num = (y2 + p - y1) as nat;
    lemma_fp_unique_quotient(num, den, lam);
    assert(spec_fp_inv(den % p) == spec_fp_inv(den));
}

#[verifier::rlimit(20)]
proof fn lemma_weierstrass_chord_tangent_on_curve(
    x1: nat,
    y1: nat,
    x2: nat,
    y2: nat,
    lam: nat,
    x3: nat,
    y3: nat,
)
    requires
        spec_on_p256_affine(x1, y1),
        spec_on_p256_affine(x2, y2),
        lam < spec_p256_p(),
        x3 < spec_p256_p(),
        y3 < spec_p256_p(),
        x3 == ((lam * lam + 2 * spec_p256_p() - x1 - x2) as nat) % spec_p256_p(),
        y3 == ((lam * ((x1 + spec_p256_p() - x3) as nat) + spec_p256_p() - y1) as nat)
            % spec_p256_p(),
        ((y2 as int) - (y1 as int)) % (spec_p256_p() as int)
            == ((lam as int) * ((x2 as int) - (x1 as int))) % (spec_p256_p() as int),
        ((lam as int) * ((y1 as int) + (y2 as int))) % (spec_p256_p() as int)
            == ((x2 as int) * (x2 as int)
                + (x1 as int) * (x2 as int)
                + (x1 as int) * (x1 as int)
                + ((spec_p256_p() as int) - 3))
                % (spec_p256_p() as int),
    ensures
        spec_on_p256_affine(x3, y3),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let a = pi - 3;
    let bi = spec_p256_b() as int;
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let li = lam as int;
    let x3i = x3 as int;
    let y3i = y3 as int;
    let l2 = li * li;

    lemma_mod_small_int(x3i, pi);
    lemma_mod_small_int(y3i, pi);
    let x3_raw: nat = (lam * lam + 2 * p - x1 - x2) as nat;
    assert((x3_raw as int) == (l2 - x1i - x2i) + 2 * pi);
    lemma_mod_congruent_eq(l2 - x1i - x2i, x3_raw as int, 2, pi);
    assert(x3i == (l2 - x1i - x2i) % pi);
    lemma_mod_add_int(x3i, l2 - x1i - x2i, x1i + x2i, x1i + x2i, pi);
    assert((x1i + x2i + x3i) % pi == l2 % pi);

    let dx13_nat: nat = (x1 + p - x3) as nat;
    assert((dx13_nat as int) == (x1i - x3i) + pi);
    let y3_raw: nat = (lam * dx13_nat + p - y1) as nat;
    assert((y3_raw as int) == li * (x1i - x3i) - y1i + (li + 1) * pi) by (nonlinear_arith)
        requires
            (dx13_nat as int) == (x1i - x3i) + pi,
            (y3_raw as int) == li * (dx13_nat as int) + pi - y1i,
    ;
    let u = li * (x1i - x3i);
    lemma_mod_congruent_eq(u - y1i, y3_raw as int, li + 1, pi);
    assert(y3i == (u - y1i) % pi);

    lemma_mod_add_int(y2i - y1i, li * (x2i - x1i), 2 * y1i, 2 * y1i, pi);
    assert((y1i + y2i) == (y2i - y1i) + 2 * y1i);
    lemma_mod_mul_int(li, li, y1i + y2i, 2 * y1i + li * (x2i - x1i), pi);
    assert(li * (2 * y1i + li * (x2i - x1i)) == 2 * li * y1i + l2 * (x2i - x1i))
        by (nonlinear_arith)
        requires
            l2 == li * li,
    ;
    let sec12 = x2i * x2i + x1i * x2i + x1i * x1i + a;
    assert((2 * li * y1i + l2 * (x2i - x1i)) % pi == sec12 % pi);

    lemma_mod_mul_int(l2, x1i + x2i + x3i, x2i - x3i, x2i - x3i, pi);
    lemma_mod_sub_int(
        2 * li * y1i + l2 * (x2i - x1i),
        sec12,
        l2 * (x2i - x3i),
        (x1i + x2i + x3i) * (x2i - x3i),
        pi,
    );
    assert((2 * li * y1i + l2 * (x2i - x1i)) - l2 * (x2i - x3i) == 2 * li * y1i - l2 * (x1i - x3i))
        by (nonlinear_arith);
    let sec13 = x3i * x3i + x1i * x3i + x1i * x1i + a;
    assert(sec12 - (x1i + x2i + x3i) * (x2i - x3i) == sec13) by (nonlinear_arith)
        requires
            sec12 == x2i * x2i + x1i * x2i + x1i * x1i + a,
            sec13 == x3i * x3i + x1i * x3i + x1i * x1i + a,
    ;
    assert((2 * li * y1i - l2 * (x1i - x3i)) % pi == sec13 % pi);

    lemma_mod_mul_int(x3i - x1i, x3i - x1i, 2 * li * y1i - l2 * (x1i - x3i), sec13, pi);
    assert(l2 * (x1i - x3i) == li * u) by (nonlinear_arith)
        requires
            l2 == li * li,
            u == li * (x1i - x3i),
    ;
    assert((x3i - x1i) * (2 * li * y1i - li * u) == (u - y1i) * (u - y1i) - y1i * y1i)
        by (nonlinear_arith)
        requires
            u == li * (x1i - x3i),
    ;
    let x1_sq = x1i * x1i;
    let x3_sq = x3i * x3i;
    let rhs1 = x1_sq * x1i + a * x1i + bi;
    let rhs3 = x3_sq * x3i + a * x3i + bi;
    assert((x3i - x1i) * sec13 == rhs3 - rhs1) by (nonlinear_arith)
        requires
            x1_sq == x1i * x1i,
            x3_sq == x3i * x3i,
            sec13 == x3_sq + x1i * x3i + x1_sq + a,
            rhs1 == x1_sq * x1i + a * x1i + bi,
            rhs3 == x3_sq * x3i + a * x3i + bi,
    ;
    assert(((u - y1i) * (u - y1i) - y1i * y1i) % pi == (rhs3 - rhs1) % pi);

    lemma_mod_mul_int(y3i, u - y1i, y3i, u - y1i, pi);
    lemma_mod_sub_int(y3i * y3i, (u - y1i) * (u - y1i), y1i * y1i, y1i * y1i, pi);
    assert(((y1 * y1) % p) as int == (y1i * y1i) % pi);
    assert(((x1 * x1 * x1 + ((p - 3) as nat) * x1 + spec_p256_b()) % p) as int == rhs1 % pi);
    assert((y1i * y1i) % pi == rhs1 % pi);
    lemma_mod_add_int(y3i * y3i - y1i * y1i, rhs3 - rhs1, y1i * y1i, rhs1, pi);
    assert((y3i * y3i - y1i * y1i) + y1i * y1i == y3i * y3i);
    assert((rhs3 - rhs1) + rhs1 == rhs3);
    assert(((y3 * y3) % p) as int == (y3i * y3i) % pi);
    assert(((x3 * x3 * x3 + ((p - 3) as nat) * x3 + spec_p256_b()) % p) as int == rhs3 % pi);
}

pub(crate) proof fn lemma_mul_assoc_nat(a: nat, b: nat, c: nat)
    ensures
        (a * b) * c == a * (b * c),
{
    assert((a * b) * c == a * (b * c)) by (nonlinear_arith);
}

pub(crate) proof fn lemma_mul_comm_nat(a: nat, b: nat)
    ensures
        a * b == b * a,
{
    assert(a * b == b * a) by (nonlinear_arith);
}

#[verifier::rlimit(10)]
proof fn lemma_p256_tangent_slope_eq(x1: nat, y1: nat, lam: nat)
    requires
        x1 < spec_p256_p(),
        y1 < spec_p256_p(),
        (2 * y1) % spec_p256_p() != 0,
        lam == (((3 * x1 * x1 + ((spec_p256_p() - 3) as nat)) % spec_p256_p())
            * spec_fp_inv((2 * y1) % spec_p256_p()))
            % spec_p256_p(),
    ensures
        lam < spec_p256_p(),
        ((lam as int) * (2 * (y1 as int))) % (spec_p256_p() as int)
            == ((x1 as int) * (x1 as int)
                + (x1 as int) * (x1 as int)
                + (x1 as int) * (x1 as int)
                + ((spec_p256_p() as int) - 3))
                % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let den = (2 * y1) % p;
    let num_raw = 3 * x1 * x1 + ((p - 3) as nat);
    let num = num_raw % p;
    let inv = spec_fp_inv(den);
    lemma_fp_inv_props(den);
    lemma_mod_idem_nat(num * inv, p);
    lemma_mod_idem_nat(2 * y1, p);
    lemma_mod_mul_nat(lam, num * inv, 2 * y1, den, p);
    lemma_mul_assoc_nat(num, inv, den);
    lemma_mod_small_int(1, pi);
    lemma_mod_idem_nat(num_raw, p);
    lemma_mod_mul_nat(num, num_raw, inv * den, 1, p);
    assert(num_raw * 1 == num_raw);
    assert((lam * (2 * y1)) % p == num_raw % p);
    assert(((lam * (2 * y1)) % p) as int == ((lam as int) * (2 * (y1 as int))) % pi);
    assert((num_raw % p) as int == (3 * (x1 as int) * (x1 as int) + (pi - 3)) % pi);
    assert(
        3 * (x1 as int) * (x1 as int)
            == (x1 as int) * (x1 as int) + (x1 as int) * (x1 as int) + (x1 as int) * (x1 as int)
    ) by (nonlinear_arith);
}

#[verifier::rlimit(10)]
proof fn lemma_p256_tangent_on_curve_step(x1: nat, y1: nat, lam: nat, x3: nat, y3: nat)
    requires
        spec_on_p256_affine(x1, y1),
        lam < spec_p256_p(),
        x3 == ((lam * lam + 2 * spec_p256_p() - 2 * x1) as nat) % spec_p256_p(),
        y3 == ((lam * ((x1 + spec_p256_p() - x3) as nat) + spec_p256_p() - y1) as nat)
            % spec_p256_p(),
        ((lam as int) * (2 * (y1 as int))) % (spec_p256_p() as int)
            == ((x1 as int) * (x1 as int)
                + (x1 as int) * (x1 as int)
                + (x1 as int) * (x1 as int)
                + ((spec_p256_p() as int) - 3))
                % (spec_p256_p() as int),
    ensures
        spec_on_p256_affine(x3, y3),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_idem_nat((lam * lam + 2 * p - 2 * x1) as nat, p);
    lemma_mod_idem_nat((lam * ((x1 + p - x3) as nat) + p - y1) as nat, p);
    assert((lam * lam + 2 * p - 2 * x1) == (lam * lam + 2 * p - x1 - x1));
    assert(2 * (y1 as int) == (y1 as int) + (y1 as int));
    assert((lam as int) * 0 == 0);
    lemma_mod_small_int(0, pi);
    lemma_weierstrass_chord_tangent_on_curve(x1, y1, x1, y1, lam, x3, y3);
}

#[verifier::rlimit(10)]
proof fn lemma_p256_tangent_preserves_wf(x1: nat, y1: nat, y2: nat)
    requires
        spec_on_p256_affine(x1, y1),
        spec_on_p256_affine(x1, y2),
        (y1 + y2) % spec_p256_p() != 0,
    ensures
        spec_affine_wf(
            spec_p256_add_affine(
                P256Affine::Finite { x: x1, y: y1 },
                P256Affine::Finite { x: x1, y: y2 },
            ),
        ),
{
    let p = spec_p256_p();
    lemma_fp_same_square_eq_or_neg(y1, y2);
    assert(y1 == y2);
    assert(2 * y1 == y1 + y2);
    let lam = (((3 * x1 * x1 + ((p - 3) as nat)) % p) * spec_fp_inv((2 * y1) % p)) % p;
    let x3 = ((lam * lam + 2 * p - 2 * x1) as nat) % p;
    let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
    lemma_p256_tangent_slope_eq(x1, y1, lam);
    lemma_p256_tangent_on_curve_step(x1, y1, lam, x3, y3);
}

#[verifier::rlimit(20)]
proof fn lemma_p256_chord_preserves_wf(x1: nat, y1: nat, x2: nat, y2: nat)
    requires
        spec_on_p256_affine(x1, y1),
        spec_on_p256_affine(x2, y2),
        x1 != x2,
    ensures
        spec_affine_wf(
            spec_p256_add_affine(
                P256Affine::Finite { x: x1, y: y1 },
                P256Affine::Finite { x: x2, y: y2 },
            ),
        ),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let a = pi - 3;
    let bi = spec_p256_b() as int;
    let dx_raw: nat = (x2 + p - x1) as nat;
    if dx_raw % p == 0 {
        let q = dx_raw / p;
        assert(dx_raw == q * p) by (nonlinear_arith)
            requires
                p > 0,
                q == dx_raw / p,
                dx_raw % p == 0,
        ;
        assert(0 < dx_raw < 2 * p);
        assert(q == 1) by (nonlinear_arith)
            requires
                p > 0,
                0 < dx_raw < 2 * p,
                dx_raw == q * p,
        ;
        assert(false);
    }
    let den = dx_raw % p;
    let dy_raw: nat = (y2 + p - y1) as nat;
    let num = dy_raw % p;
    let inv = spec_fp_inv(den);
    lemma_fp_inv_props(den);
    let lam = (num * inv) % p;
    lemma_mod_idem_nat(num * inv, p);
    let x3 = ((lam * lam + 2 * p - x1 - x2) as nat) % p;
    lemma_mod_idem_nat((lam * lam + 2 * p - x1 - x2) as nat, p);
    let y3 = ((lam * ((x1 + p - x3) as nat) + p - y1) as nat) % p;
    lemma_mod_idem_nat((lam * ((x1 + p - x3) as nat) + p - y1) as nat, p);

    lemma_mod_idem_nat(dx_raw, p);
    lemma_mod_idem_nat(dy_raw, p);
    lemma_mod_mul_nat(lam, num * inv, dx_raw, den, p);
    assert((num * inv) * den == num * (inv * den)) by (nonlinear_arith);
    lemma_mod_small_int(1, pi);
    lemma_mod_mul_nat(num, dy_raw, inv * den, 1, p);
    assert(dy_raw * 1 == dy_raw);
    assert((lam * dx_raw) % p == dy_raw % p);

    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let li = lam as int;
    lemma_mod_congruent_eq(x2i - x1i, dx_raw as int, 1, pi);
    lemma_mod_congruent_eq(y2i - y1i, dy_raw as int, 1, pi);
    lemma_mod_mul_int(li, li, dx_raw as int, x2i - x1i, pi);
    assert((li * (x2i - x1i)) % pi == (y2i - y1i) % pi);

    lemma_mod_mul_int(dx_raw as int, x2i - x1i, li * (y1i + y2i), li * (y1i + y2i), pi);
    assert((x2i - x1i) * (li * (y1i + y2i)) == (li * (x2i - x1i)) * (y1i + y2i))
        by (nonlinear_arith);
    lemma_mod_mul_int(li * (x2i - x1i), y2i - y1i, y1i + y2i, y1i + y2i, pi);
    assert((y2i - y1i) * (y1i + y2i) == y2i * y2i - y1i * y1i) by (nonlinear_arith);
    let x1_sq = x1i * x1i;
    let x2_sq = x2i * x2i;
    let rhs1 = x1_sq * x1i + a * x1i + bi;
    let rhs2 = x2_sq * x2i + a * x2i + bi;
    assert(((y1 * y1) % p) as int == (y1i * y1i) % pi);
    assert(((y2 * y2) % p) as int == (y2i * y2i) % pi);
    assert(((x1 * x1 * x1 + ((p - 3) as nat) * x1 + spec_p256_b()) % p) as int == rhs1 % pi);
    assert(((x2 * x2 * x2 + ((p - 3) as nat) * x2 + spec_p256_b()) % p) as int == rhs2 % pi);
    lemma_mod_sub_int(y2i * y2i, rhs2, y1i * y1i, rhs1, pi);
    let sec12 = x2_sq + x1i * x2i + x1_sq + a;
    assert(rhs2 - rhs1 == (x2i - x1i) * sec12) by (nonlinear_arith)
        requires
            x1_sq == x1i * x1i,
            x2_sq == x2i * x2i,
            rhs1 == x1_sq * x1i + a * x1i + bi,
            rhs2 == x2_sq * x2i + a * x2i + bi,
            sec12 == x2_sq + x1i * x2i + x1_sq + a,
    ;
    lemma_mod_mul_int(x2i - x1i, dx_raw as int, sec12, sec12, pi);
    lemma_fp_cancel_int(dx_raw, li * (y1i + y2i), sec12);
    lemma_weierstrass_chord_tangent_on_curve(x1, y1, x2, y2, lam, x3, y3);
}

/// Machine-checked closure of the affine P-256 Weierstrass group law `spec_p256_add_affine`.
pub proof fn lemma_p256_add_affine_preserves_wf(p1: P256Affine, p2: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
    ensures
        spec_affine_wf(spec_p256_add_affine(p1, p2)),
{
    let p = spec_p256_p();
    match (p1, p2) {
        (P256Affine::Infinity, _) => {}
        (_, P256Affine::Infinity) => {}
        (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) => {
            if x1 == x2 {
                if (y1 + y2) % p != 0 {
                    lemma_p256_tangent_preserves_wf(x1, y1, y2);
                }
            } else {
                lemma_p256_chord_preserves_wf(x1, y1, x2, y2);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Weierstrass Abelian Group Laws on `spec_p256_add_affine`
// ---------------------------------------------------------------------------

proof fn lemma_p256_y_zero_not_on_curve_pm1()
    ensures
        !spec_on_p256_affine(1, 0),
        !spec_on_p256_affine((spec_p256_p() - 1) as nat, 0),
{
    assert(!spec_on_p256_affine(1, 0)) by (compute_only);
    assert(!spec_on_p256_affine((spec_p256_p() - 1) as nat, 0)) by (compute_only);
}

proof fn lemma_p256_no_curve_point_with_3x2_eq_3(x: nat)
    requires
        spec_on_p256_affine(x, 0),
    ensures
        (3 * (x as int) * (x as int) + ((spec_p256_p() as int) - 3)) % (spec_p256_p() as int) != 0,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let xi = x as int;
    if (3 * xi * xi + (pi - 3)) % pi == 0 {
        assert(3 * xi * xi + (pi - 3) == 3 * (xi * xi - 1) + pi) by (nonlinear_arith);
        lemma_mod_congruent_eq(3 * (xi * xi - 1), 3 * xi * xi + (pi - 3), 1, pi);
        lemma_mod_small_int(3, pi);
        assert((3nat % p) != 0);
        lemma_mod_small_int(0, pi);
        assert(((3 as int) * 0) % pi == 0);
        lemma_fp_cancel_int(3, xi * xi - 1, 0);
        lemma_mod_add_int(xi * xi - 1, 0, 1, 1, pi);
        lemma_mod_small_int(1, pi);
        assert(((x * x) % p) as int == (xi * xi) % pi);
        assert((1nat * 1nat) % p == 1);
        lemma_fp_same_square_eq_or_neg(x, 1);
        if x != 1 {
            let s = x + 1;
            let q = s / p;
            assert(s == q * p && 0 < s < 2 * p) by (nonlinear_arith)
                requires
                    p > 3,
                    0 <= x < p,
                    s == x + 1,
                    q == s / p,
                    s % p == 0,
            ;
            assert(q == 1) by (nonlinear_arith)
                requires
                    p > 3,
                    0 < s < 2 * p,
                    s == q * p,
            ;
            assert(x == (p - 1) as nat);
        }
        lemma_p256_y_zero_not_on_curve_pm1();
    }
}

proof fn lemma_p256_diff_nonzero_mod_p(a: nat, b: nat) -> (d: nat)
    requires
        a < spec_p256_p(),
        b < spec_p256_p(),
        a != b,
    ensures
        d == (a + spec_p256_p() - b) as nat,
        d % spec_p256_p() != 0,
        (d * d) % spec_p256_p() != 0,
        (d as int) % (spec_p256_p() as int) == ((a as int) - (b as int)) % (spec_p256_p() as int),
        ((d * d) as int) % (spec_p256_p() as int)
            == (((a as int) - (b as int)) * ((a as int) - (b as int))) % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let d: nat = (a + p - b) as nat;
    if d % p == 0 {
        let q = d / p;
        assert(d == q * p && 0 < d < 2 * p) by (nonlinear_arith)
            requires
                p > 0,
                a < p,
                b < p,
                d == a + p - b,
                q == d / p,
                d % p == 0,
        ;
        assert(q == 1) by (nonlinear_arith)
            requires
                p > 0,
                0 < d < 2 * p,
                d == q * p,
        ;
        assert(false);
    }
    lemma_fp_nonzero_prod(d, d);
    lemma_mod_congruent_eq((a as int) - (b as int), d as int, 1, pi);
    lemma_mod_mul_int(d as int, (a as int) - (b as int), d as int, (a as int) - (b as int), pi);
    d
}

/// Identity law: `Infinity + P == P` and `P + Infinity == P`.
pub proof fn lemma_p256_add_identity(pt: P256Affine)
    ensures
        spec_p256_add_affine(P256Affine::Infinity, pt) == pt,
        spec_p256_add_affine(pt, P256Affine::Infinity) == pt,
{
}

/// Negation preserves curve well-formedness and is an involution (`-(-P) == P`).
pub proof fn lemma_p256_neg_wf(pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_affine_wf(spec_p256_neg_affine(pt)),
        spec_p256_neg_affine(spec_p256_neg_affine(pt)) == pt,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    if let P256Affine::Finite { x, y } = pt {
        lemma_mod_small_int(y as int, pi);
        if y == 0 {
            lemma_mod_small_int(0, pi);
            assert(p % p == 0) by (nonlinear_arith)
                requires
                    p > 0,
            ;
        } else {
            let ny: nat = (p - y) as nat;
            lemma_mod_small_int(ny as int, pi);
            assert(ny % p == ny);
            assert(((p - ny) as nat) == y);
            assert(y % p == y);
            lemma_mod_congruent_eq(-(y as int), ny as int, 1, pi);
            lemma_mod_mul_int(ny as int, -(y as int), ny as int, -(y as int), pi);
            assert((-(y as int)) * (-(y as int)) == (y as int) * (y as int)) by (nonlinear_arith);
            assert(((ny * ny) % p) as int == ((ny as int) * (ny as int)) % pi);
            assert(((y * y) % p) as int == ((y as int) * (y as int)) % pi);
        }
    }
}

/// Sum of two well-formed points is `Infinity` iff `p2 == -p1`.
pub proof fn lemma_p256_add_eq_infinity_iff(p1: P256Affine, p2: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
    ensures
        (spec_p256_add_affine(p1, p2) == P256Affine::Infinity)
            <==> (p2 == spec_p256_neg_affine(p1)),
        match (p1, p2) {
            (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) =>
                (p2 == spec_p256_neg_affine(p1)) <==> (x1 == x2 && (y1 + y2) % spec_p256_p() == 0),
            _ => true,
        },
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    if let (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) = (p1, p2) {
        lemma_mod_small_int(y1 as int, pi);
        assert(y1 % p == y1);
        if y1 == 0 {
            assert(p % p == 0) by (nonlinear_arith)
                requires
                    p > 0,
            ;
            lemma_mod_small_int(y2 as int, pi);
            assert((0 + y2) % p == y2);
        } else {
            let ny1: nat = (p - y1) as nat;
            lemma_mod_small_int(ny1 as int, pi);
            assert((y1 + ny1) == p);
            assert(p % p == 0) by (nonlinear_arith)
                requires
                    p > 0,
            ;
            if (y1 + y2) % p == 0 {
                let s = y1 + y2;
                let q = s / p;
                assert(s == q * p && 0 < s < 2 * p) by (nonlinear_arith)
                    requires
                        p > 0,
                        0 < y1 < p,
                        y2 < p,
                        s == y1 + y2,
                        q == s / p,
                        s % p == 0,
                ;
                assert(q == 1) by (nonlinear_arith)
                    requires
                        p > 0,
                        0 < s < 2 * p,
                        s == q * p,
                ;
                assert(y2 == ny1);
            }
        }
    }
}

/// Inverse law: `P + (-P) == Infinity` and `(-P) + P == Infinity`.
pub proof fn lemma_p256_add_inverse(pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_add_affine(pt, spec_p256_neg_affine(pt)) == P256Affine::Infinity,
        spec_p256_add_affine(spec_p256_neg_affine(pt), pt) == P256Affine::Infinity,
{
    lemma_p256_neg_wf(pt);
    lemma_p256_add_eq_infinity_iff(pt, spec_p256_neg_affine(pt));
    lemma_p256_add_eq_infinity_iff(spec_p256_neg_affine(pt), pt);
}

/// Laurent Théry's unified chord/tangent slope characterization: for ANY two non-inverse
/// finite points `P1 = (x1, y1)` and `P2 = (x2, y2)` on P-256 (whether `x1 != x2` or `P1 == P2`),
/// their sum `P4 = (x4, y4)` and slope `lam` satisfy the exact same polynomial congruences mod `p`.
#[verifier::rlimit(20)]
proof fn lemma_p256_unified_slope(x1: nat, y1: nat, x2: nat, y2: nat) -> (lam: nat)
    requires
        spec_on_p256_affine(x1, y1),
        spec_on_p256_affine(x2, y2),
        !(x1 == x2 && (y1 + y2) % spec_p256_p() == 0),
    ensures
        lam < spec_p256_p(),
        match spec_p256_add_affine(
            P256Affine::Finite { x: x1, y: y1 },
            P256Affine::Finite { x: x2, y: y2 },
        ) {
            P256Affine::Infinity => false,
            P256Affine::Finite { x: x4, y: y4 } => {
                let p = spec_p256_p();
                let pi = p as int;
                let x1i = x1 as int;
                let y1i = y1 as int;
                let x2i = x2 as int;
                let y2i = y2 as int;
                let x4i = x4 as int;
                let y4i = y4 as int;
                let li = lam as int;
                let u1 = x1i - x2i;
                let u4_s = li * li - 3 * x2i - u1;
                spec_on_p256_affine(x4, y4)
                    && x4 == ((lam * lam + 2 * p - x1 - x2) as nat) % p
                    && y4 == ((lam * ((x1 + p - x4) as nat) + p - y1) as nat) % p
                    && x4i == (li * li - x1i - x2i) % pi
                    && y4i == (li * (x1i - x4i) - y1i) % pi
                    && x4i % pi == (li * li - x1i - x2i) % pi
                    && y4i % pi == (li * (x1i - x4i) - y1i) % pi
                    && (y1i - y2i) % pi == (li * u1) % pi
                    && (x4i - x2i) % pi == u4_s % pi
                    && (y4i + y2i) % pi == (-(li * (x4i - x2i))) % pi
                    && (2 * y2i * li + u1 * u4_s) % pi == (3 * x2i * x2i + (pi - 3)) % pi
            }
        },
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let a = pi - 3;
    let bi = spec_p256_b() as int;
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let u1 = x1i - x2i;
    let sec12 = x2i * x2i + x1i * x2i + x1i * x1i + a;
    lemma_p256_add_affine_preserves_wf(
        P256Affine::Finite { x: x1, y: y1 },
        P256Affine::Finite { x: x2, y: y2 },
    );

    let lam: nat = if x1 == x2 {
        lemma_fp_same_square_eq_or_neg(y1, y2);
        assert(y1 == y2 && 2 * y1 == y1 + y2 && 2 * x1 == x1 + x2);
        let l = (((3 * x1 * x1 + ((p - 3) as nat)) % p) * spec_fp_inv((2 * y1) % p)) % p;
        lemma_p256_tangent_slope_eq(x1, y1, l);
        let li = l as int;
        assert(li * u1 == 0 && y1i - y2i == 0);
        assert(2 * y2i * li + li * li * u1 == li * (2 * y1i)) by (nonlinear_arith)
            requires
                y1i == y2i,
                u1 == 0,
        ;
        assert(sec12 == x1i * x1i + x1i * x1i + x1i * x1i + a) by (nonlinear_arith)
            requires
                x1i == x2i,
                sec12 == x2i * x2i + x1i * x2i + x1i * x1i + a,
        ;
        l
    } else {
        let dx_raw = lemma_p256_diff_nonzero_mod_p(x2, x1);
        let den = dx_raw % p;
        let dy_raw: nat = (y2 + p - y1) as nat;
        let num = dy_raw % p;
        let inv = spec_fp_inv(den);
        lemma_fp_inv_props(den);
        let l = (num * inv) % p;
        lemma_mod_idem_nat(num * inv, p);
        lemma_mod_idem_nat(dx_raw, p);
        lemma_mod_idem_nat(dy_raw, p);
        lemma_mod_mul_nat(l, num * inv, dx_raw, den, p);
        assert((num * inv) * den == num * (inv * den)) by (nonlinear_arith);
        lemma_mod_small_int(1, pi);
        lemma_mod_mul_nat(num, dy_raw, inv * den, 1, p);
        assert(dy_raw * 1 == dy_raw && (l * dx_raw) % p == dy_raw % p);

        let li = l as int;
        lemma_mod_congruent_eq(y2i - y1i, dy_raw as int, 1, pi);
        lemma_mod_mul_int(li, li, dx_raw as int, x2i - x1i, pi);
        assert((li * (x2i - x1i)) % pi == (y2i - y1i) % pi);
        lemma_mod_sub_int(0, 0, y2i - y1i, li * (x2i - x1i), pi);
        assert(0 - (y2i - y1i) == y1i - y2i && 0 - li * (x2i - x1i) == li * u1)
            by (nonlinear_arith)
            requires
                u1 == x1i - x2i,
        ;

        lemma_mod_mul_int(dx_raw as int, x2i - x1i, li * (y1i + y2i), li * (y1i + y2i), pi);
        assert((x2i - x1i) * (li * (y1i + y2i)) == (li * (x2i - x1i)) * (y1i + y2i))
            by (nonlinear_arith);
        lemma_mod_mul_int(li * (x2i - x1i), y2i - y1i, y1i + y2i, y1i + y2i, pi);
        assert((y2i - y1i) * (y1i + y2i) == y2i * y2i - y1i * y1i) by (nonlinear_arith);
        let rhs1 = x1i * x1i * x1i + a * x1i + bi;
        let rhs2 = x2i * x2i * x2i + a * x2i + bi;
        assert(((y1 * y1) % p) as int == (y1i * y1i) % pi);
        assert(((y2 * y2) % p) as int == (y2i * y2i) % pi);
        assert(((x1 * x1 * x1 + ((p - 3) as nat) * x1 + spec_p256_b()) % p) as int == rhs1 % pi);
        assert(((x2 * x2 * x2 + ((p - 3) as nat) * x2 + spec_p256_b()) % p) as int == rhs2 % pi);
        lemma_mod_sub_int(y2i * y2i, rhs2, y1i * y1i, rhs1, pi);
        assert(rhs2 - rhs1 == (x2i - x1i) * sec12) by (nonlinear_arith)
            requires
                rhs1 == x1i * x1i * x1i + a * x1i + bi,
                rhs2 == x2i * x2i * x2i + a * x2i + bi,
                sec12 == x2i * x2i + x1i * x2i + x1i * x1i + a,
        ;
        lemma_mod_mul_int(x2i - x1i, dx_raw as int, sec12, sec12, pi);
        lemma_fp_cancel_int(dx_raw, li * (y1i + y2i), sec12);
        lemma_mod_add_int(2 * y2i, 2 * y2i, y1i - y2i, li * u1, pi);
        assert(2 * y2i + (y1i - y2i) == y1i + y2i);
        lemma_mod_mul_int(li, li, y1i + y2i, 2 * y2i + li * u1, pi);
        assert(li * (2 * y2i + li * u1) == 2 * y2i * li + li * li * u1) by (nonlinear_arith);
        l
    };

    let li = lam as int;
    let x4_raw: nat = (lam * lam + 2 * p - x1 - x2) as nat;
    let x4: nat = x4_raw % p;
    let x4i = x4 as int;
    lemma_mod_small_int(x4i, pi);
    lemma_mod_congruent_eq(li * li - x1i - x2i, x4_raw as int, 2, pi);

    let dx14: nat = (x1 + p - x4) as nat;
    let y4_raw: nat = (lam * dx14 + p - y1) as nat;
    let y4: nat = y4_raw % p;
    let y4i = y4 as int;
    lemma_mod_small_int(y4i, pi);
    assert((y4_raw as int) == li * (x1i - x4i) - y1i + (li + 1) * pi) by (nonlinear_arith)
        requires
            (dx14 as int) == (x1i - x4i) + pi,
            (y4_raw as int) == li * (dx14 as int) + pi - y1i,
    ;
    lemma_mod_congruent_eq(li * (x1i - x4i) - y1i, y4_raw as int, li + 1, pi);

    let u4_s = li * li - 3 * x2i - u1;
    lemma_mod_sub_int(x4i, li * li - x1i - x2i, x2i, x2i, pi);
    assert((li * li - x1i - x2i) - x2i == u4_s) by (nonlinear_arith)
        requires
            u1 == x1i - x2i,
            u4_s == li * li - 3 * x2i - u1,
    ;

    lemma_mod_add_int(y4i, li * (x1i - x4i) - y1i, y1i, y1i, pi);
    assert((li * (x1i - x4i) - y1i) + y1i == li * (x1i - x4i));
    lemma_mod_sub_int(y4i + y1i, li * (x1i - x4i), y1i - y2i, li * u1, pi);
    assert((y4i + y1i) - (y1i - y2i) == y4i + y2i);
    assert(li * (x1i - x4i) - li * u1 == -(li * (x4i - x2i))) by (nonlinear_arith)
        requires
            u1 == x1i - x2i,
    ;

    let shift = 3 * x2i * u1 + u1 * u1;
    lemma_mod_sub_int(2 * y2i * li + li * li * u1, sec12, shift, shift, pi);
    assert((2 * y2i * li + li * li * u1) - shift == 2 * y2i * li + u1 * u4_s) by (nonlinear_arith)
        requires
            u4_s == li * li - 3 * x2i - u1,
            shift == 3 * x2i * u1 + u1 * u1,
    ;
    assert(sec12 - shift == 3 * x2i * x2i + a) by (nonlinear_arith)
        requires
            u1 == x1i - x2i,
            sec12 == x2i * x2i + x1i * x2i + x1i * x1i + a,
            shift == 3 * x2i * u1 + u1 * u1,
    ;
    lam
}

/// Commutativity law: `P1 + P2 == P2 + P1`.
pub proof fn lemma_p256_add_comm(p1: P256Affine, p2: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
    ensures
        spec_p256_add_affine(p1, p2) == spec_p256_add_affine(p2, p1),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    if let (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) = (p1, p2) {
        if x1 == x2 {
            if (y1 + y2) % p != 0 {
                lemma_fp_same_square_eq_or_neg(y1, y2);
            } else {
                assert(y1 + y2 == y2 + y1);
            }
        } else {
            let lam = lemma_p256_unified_slope(x1, y1, x2, y2);
            if let P256Affine::Finite { x: x4, y: y4 } = spec_p256_add_affine(p1, p2) {
                let li = lam as int;
                let dx = lemma_p256_diff_nonzero_mod_p(x1, x2);
                let dy: nat = (y1 + p - y2) as nat;
                lemma_mod_congruent_eq((y1 as int) - (y2 as int), dy as int, 1, pi);
                lemma_mod_idem_nat(dx, p);
                lemma_mod_mul_int(li, li, (dx % p) as int, (x1 as int) - (x2 as int), pi);
                assert(((lam * (dx % p)) % p) as int == (li * ((dx % p) as int)) % pi);
                assert((dy % p) as int == (dy as int) % pi);

                lemma_mod_sub_int(
                    (y4 as int) + (y2 as int),
                    -(li * ((x4 as int) - (x2 as int))),
                    y2 as int,
                    y2 as int,
                    pi,
                );
                let dx24: nat = (x2 + p - x4) as nat;
                let y4_alt: nat = (lam * dx24 + p - y2) as nat;
                assert(
                    -(li * ((x4 as int) - (x2 as int))) - (y2 as int)
                        == li * ((x2 as int) - (x4 as int)) - (y2 as int)
                ) by (nonlinear_arith);
                assert(
                    (y4_alt as int)
                        == li * ((x2 as int) - (x4 as int)) - (y2 as int) + (li + 1) * pi
                ) by (nonlinear_arith)
                    requires
                        (dx24 as int) == ((x2 as int) - (x4 as int)) + pi,
                        (y4_alt as int) == li * (dx24 as int) + pi - (y2 as int),
                ;
                lemma_mod_congruent_eq(
                    li * ((x2 as int) - (x4 as int)) - (y2 as int),
                    y4_alt as int,
                    li + 1,
                    pi,
                );
                lemma_mod_small_int(y4 as int, pi);
                assert((y4_alt % p) as int == (y4_alt as int) % pi);
                lemma_certify_p256_add_with_slope(x2, y2, x1, y1, lam, x4, y4);
            }
        }
    }
}

proof fn lemma_p256_neg_coord_congr(y: nat) -> (ny: nat)
    requires
        y < spec_p256_p(),
    ensures
        ny == ((spec_p256_p() - (y % spec_p256_p())) as nat) % spec_p256_p(),
        ny < spec_p256_p(),
        (ny as int) % (spec_p256_p() as int) == (-(y as int)) % (spec_p256_p() as int),
        (y == 0) <==> (ny == 0),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(y as int, pi);
    let ny = ((p - (y % p)) as nat) % p;
    if y == 0 {
        assert(p % p == 0) by (nonlinear_arith)
            requires
                p > 0,
        ;
        lemma_mod_small_int(0, pi);
    } else {
        lemma_mod_small_int((p - y) as int, pi);
        lemma_mod_congruent_eq(-(y as int), (p - y) as int, 1, pi);
    }
    ny
}

/// Homomorphism of negation: `-(P1 + P2) == (-P1) + (-P2)`.
#[verifier::rlimit(40)]
pub proof fn lemma_p256_neg_add(p1: P256Affine, p2: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
    ensures
        spec_p256_neg_affine(spec_p256_add_affine(p1, p2))
            == spec_p256_add_affine(spec_p256_neg_affine(p1), spec_p256_neg_affine(p2)),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_p_gt_3();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_p256_neg_wf(p1);
    lemma_p256_neg_wf(p2);
    if p1 == P256Affine::Infinity || p2 == P256Affine::Infinity {
        lemma_p256_add_identity(p1);
        lemma_p256_add_identity(p2);
        lemma_p256_add_identity(spec_p256_neg_affine(p1));
        lemma_p256_add_identity(spec_p256_neg_affine(p2));
        return;
    }
    lemma_p256_add_eq_infinity_iff(p1, p2);
    if spec_p256_add_affine(p1, p2) == P256Affine::Infinity {
        lemma_p256_add_eq_infinity_iff(spec_p256_neg_affine(p1), spec_p256_neg_affine(p2));
        return;
    }
    if let (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) = (p1, p2) {
        let lam = lemma_p256_unified_slope(x1, y1, x2, y2);
        if let P256Affine::Finite { x: x4, y: y4 } = spec_p256_add_affine(p1, p2) {
            let ny1 = lemma_p256_neg_coord_congr(y1);
            let ny2 = lemma_p256_neg_coord_congr(y2);
            let ny4 = lemma_p256_neg_coord_congr(y4);
            let nlam = lemma_p256_neg_coord_congr(lam);
            let li = lam as int;
            let nli = nlam as int;

            lemma_mod_mul_int(nli, -li, nli, -li, pi);
            assert((-li) * (-li) == li * li) by (nonlinear_arith);
            let x4_n_raw: nat = (nlam * nlam + 2 * p - x1 - x2) as nat;
            lemma_mod_congruent_eq(nli * nli - (x1 as int) - (x2 as int), x4_n_raw as int, 2, pi);
            lemma_mod_sub_int(
                nli * nli,
                li * li,
                (x1 as int) + (x2 as int),
                (x1 as int) + (x2 as int),
                pi,
            );
            lemma_mod_small_int(x4 as int, pi);
            assert((x4_n_raw % p) == x4);

            let dx14: nat = (x1 + p - x4) as nat;
            let ny4_raw: nat = (nlam * dx14 + p - ny1) as nat;
            assert(
                (ny4_raw as int) == nli * ((x1 as int) - (x4 as int)) - (ny1 as int) + (nli + 1) * pi
            ) by (nonlinear_arith)
                requires
                    (dx14 as int) == ((x1 as int) - (x4 as int)) + pi,
                    (ny4_raw as int) == nli * (dx14 as int) + pi - (ny1 as int),
            ;
            lemma_mod_congruent_eq(
                nli * ((x1 as int) - (x4 as int)) - (ny1 as int),
                ny4_raw as int,
                nli + 1,
                pi,
            );
            lemma_mod_mul_int(nli, -li, (x1 as int) - (x4 as int), (x1 as int) - (x4 as int), pi);
            lemma_mod_sub_int(
                nli * ((x1 as int) - (x4 as int)),
                (-li) * ((x1 as int) - (x4 as int)),
                ny1 as int,
                -(y1 as int),
                pi,
            );
            assert(
                (-li) * ((x1 as int) - (x4 as int)) - (-(y1 as int))
                    == -(li * ((x1 as int) - (x4 as int)) - (y1 as int))
            ) by (nonlinear_arith);
            lemma_mod_sub_int(0, 0, y4 as int, li * ((x1 as int) - (x4 as int)) - (y1 as int), pi);
            lemma_mod_small_int(ny4 as int, pi);
            assert((ny4_raw % p) == ny4);

            if x1 == x2 {
                lemma_fp_same_square_eq_or_neg(y1, y2);
                assert(y1 == y2 && y1 != 0 && ny1 == ny2 && ny1 != 0);
                lemma_ring_zero_mul(li * li - 3 * (x1 as int) - ((x1 as int) - (x1 as int)));
                assert(((x1 as int) - (x1 as int)) == 0);
                lemma_mod_mul_int(2, 2, ny1 as int, -(y1 as int), pi);
                lemma_mod_idem_nat(2 * ny1, p);
                lemma_mod_mul_int(nli, -li, ((2 * ny1) % p) as int, -(2 * (y1 as int)), pi);
                assert((-li) * (-(2 * (y1 as int))) == 2 * (y1 as int) * li) by (nonlinear_arith);
                assert(((nlam * ((2 * ny1) % p)) % p) as int == (nli * (((2 * ny1) % p) as int)) % pi);
                assert(
                    ((3 * x1 * x1 + ((p - 3) as nat)) % p) as int
                        == (3 * (x1 as int) * (x1 as int) + (pi - 3)) % pi
                );
                lemma_certify_p256_dbl_with_slope(x1, ny1, nlam, x4, ny4);
            } else {
                let dx = lemma_p256_diff_nonzero_mod_p(x2, x1);
                lemma_mod_idem_nat(dx, p);
                lemma_mod_mul_int(nli, -li, (dx % p) as int, (x2 as int) - (x1 as int), pi);
                assert((-li) * ((x2 as int) - (x1 as int)) == li * ((x1 as int) - (x2 as int)))
                    by (nonlinear_arith);
                let ndy: nat = (ny2 + p - ny1) as nat;
                lemma_mod_congruent_eq((ny2 as int) - (ny1 as int), ndy as int, 1, pi);
                lemma_mod_sub_int(ny2 as int, -(y2 as int), ny1 as int, -(y1 as int), pi);
                assert((-(y2 as int)) - (-(y1 as int)) == (y1 as int) - (y2 as int))
                    by (nonlinear_arith);
                assert(((nlam * (dx % p)) % p) as int == (nli * ((dx % p) as int)) % pi);
                assert((ndy % p) as int == (ndy as int) % pi);
                lemma_certify_p256_add_with_slope(x1, ny1, x2, ny2, nlam, x4, ny4);
            }
        }
    }
}

/// Two-point cancellation law: `(P1 + P2) + (-P2) == P1`.
#[verifier::rlimit(40)]
pub proof fn lemma_p256_add_cancel(p1: P256Affine, p2: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
    ensures
        spec_p256_add_affine(spec_p256_add_affine(p1, p2), spec_p256_neg_affine(p2)) == p1,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_p_gt_3();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_p256_neg_wf(p2);
    if p1 == P256Affine::Infinity {
        lemma_p256_add_identity(p2);
        lemma_p256_add_inverse(p2);
        return;
    }
    if p2 == P256Affine::Infinity {
        lemma_p256_add_identity(p1);
        return;
    }
    lemma_p256_add_eq_infinity_iff(p1, p2);
    if spec_p256_add_affine(p1, p2) == P256Affine::Infinity {
        lemma_p256_neg_wf(p1);
        lemma_p256_add_identity(spec_p256_neg_affine(p2));
        return;
    }
    if let (P256Affine::Finite { x: x1, y: y1 }, P256Affine::Finite { x: x2, y: y2 }) = (p1, p2) {
        let lam = lemma_p256_unified_slope(x1, y1, x2, y2);
        if let P256Affine::Finite { x: x4, y: y4 } = spec_p256_add_affine(p1, p2) {
            let ny2 = lemma_p256_neg_coord_congr(y2);
            let nlam = lemma_p256_neg_coord_congr(lam);
            let li = lam as int;
            let nli = nlam as int;
            let x1i = x1 as int;
            let y1i = y1 as int;
            let x2i = x2 as int;
            let y2i = y2 as int;
            let x4i = x4 as int;
            let y4i = y4 as int;

            // x1 == (nlam^2 - x4 - x2) mod p
            lemma_mod_mul_int(nli, -li, nli, -li, pi);
            assert((-li) * (-li) == li * li) by (nonlinear_arith);
            let x1_raw: nat = (nlam * nlam + 2 * p - x4 - x2) as nat;
            lemma_mod_congruent_eq(nli * nli - x4i - x2i, x1_raw as int, 2, pi);
            lemma_mod_sub_int(nli * nli, li * li, x4i, li * li - x1i - x2i, pi);
            lemma_mod_sub_int(nli * nli - x4i, li * li - (li * li - x1i - x2i), x2i, x2i, pi);
            assert(li * li - (li * li - x1i - x2i) - x2i == x1i);
            lemma_mod_small_int(x1i, pi);
            assert((x1_raw % p) == x1);

            // y1 == (nlam * (x4 - x1) - y4) mod p
            let dx41: nat = (x4 + p - x1) as nat;
            let y1_raw: nat = (nlam * dx41 + p - y4) as nat;
            assert((y1_raw as int) == nli * (x4i - x1i) - y4i + (nli + 1) * pi) by (nonlinear_arith)
                requires
                    (dx41 as int) == (x4i - x1i) + pi,
                    (y1_raw as int) == nli * (dx41 as int) + pi - y4i,
            ;
            lemma_mod_congruent_eq(nli * (x4i - x1i) - y4i, y1_raw as int, nli + 1, pi);
            lemma_mod_mul_int(nli, -li, x4i - x1i, x4i - x1i, pi);
            lemma_mod_sub_int(
                nli * (x4i - x1i),
                (-li) * (x4i - x1i),
                y4i,
                li * (x1i - x4i) - y1i,
                pi,
            );
            assert((-li) * (x4i - x1i) - (li * (x1i - x4i) - y1i) == y1i) by (nonlinear_arith);
            lemma_mod_small_int(y1i, pi);
            assert((y1_raw % p) == y1);

            if x4 == x2 {
                // y4 + y2 == 0 mod p => y4 == ny2
                lemma_ring_zero_mul(li);
                assert((x4i - x2i) == 0 && -(li * (x4i - x2i)) == 0);
                lemma_mod_sub_int(y4i + y2i, 0, y2i, y2i, pi);
                lemma_mod_small_int(y4i, pi);
                lemma_mod_small_int(ny2 as int, pi);
                assert(y4 == ny2);
                // u4_s == 0 mod p => 2*y2*lam == 3*x2^2 + (p - 3) mod p, so y2 != 0
                let u1 = x1i - x2i;
                let u4_s = li * li - 3 * x2i - u1;
                assert(x4i - x2i == 0);
                lemma_mod_small_int(0, pi);
                lemma_ring_zero_mul(u1);
                lemma_mod_mul_int(u1, u1, u4_s, 0, pi);
                assert(u1 * 0 == 0);
                lemma_mod_sub_int(2 * y2i * li + u1 * u4_s, 3 * x2i * x2i + (pi - 3), u1 * u4_s, 0, pi);
                if y2 == 0 {
                    lemma_ring_zero_mul(li);
                    assert(2 * y2i * li == 0);
                    lemma_p256_no_curve_point_with_3x2_eq_3(x2);
                }
                assert(ny2 != 0);
                lemma_mod_mul_int(2, 2, ny2 as int, -y2i, pi);
                lemma_mod_idem_nat(2 * ny2, p);
                lemma_mod_mul_int(nli, -li, ((2 * ny2) % p) as int, -(2 * y2i), pi);
                assert((-li) * (-(2 * y2i)) == 2 * y2i * li) by (nonlinear_arith);
                assert(((nlam * ((2 * ny2) % p)) % p) as int == (nli * (((2 * ny2) % p) as int)) % pi);
                assert(((3 * x2 * x2 + ((p - 3) as nat)) % p) as int == (3 * x2i * x2i + (pi - 3)) % pi);
                lemma_certify_p256_dbl_with_slope(x2, ny2, nlam, x1, y1);
            } else {
                let dx = lemma_p256_diff_nonzero_mod_p(x2, x4);
                lemma_mod_idem_nat(dx, p);
                lemma_mod_mul_int(nli, -li, (dx % p) as int, x2i - x4i, pi);
                assert((-li) * (x2i - x4i) == li * (x4i - x2i)) by (nonlinear_arith);
                let dy: nat = (ny2 + p - y4) as nat;
                lemma_mod_congruent_eq((ny2 as int) - y4i, dy as int, 1, pi);
                lemma_mod_sub_int(ny2 as int, -y2i, y4i, y4i, pi);
                assert(-y2i - y4i == -(y4i + y2i));
                lemma_mod_sub_int(0, 0, y4i + y2i, -(li * (x4i - x2i)), pi);
                assert(0 - (-(li * (x4i - x2i))) == li * (x4i - x2i));
                assert(((nlam * (dx % p)) % p) as int == (nli * ((dx % p) as int)) % pi);
                assert((dy % p) as int == (dy as int) % pi);
                lemma_certify_p256_add_with_slope(x4, y4, x2, ny2, nlam, x1, y1);
            }
        }
    }
}

proof fn lemma_scale_1_or_2(y_scale: nat, a: int)
    requires
        y_scale == 1 || y_scale == 2,
    ensures
        y_scale == 1 ==> (y_scale as int) * a == a,
        y_scale == 2 ==> (y_scale as int) * a == 2 * a,
{
    let sc = y_scale as int;
    if y_scale == 1 {
        assert(sc * a == a) by (nonlinear_arith)
            requires
                sc == 1,
        ;
    } else {
        assert(sc * a == 2 * a) by (nonlinear_arith)
            requires
                sc == 2,
        ;
    }
}

#[verifier::rlimit(30)]
proof fn lemma_p256_two_slopes_eq_coords(
    xl: nat,
    yl: nat,
    xr: nat,
    yr: nat,
    x2i: int,
    sa: int,
    sb: int,
    da_nat: nat,
    db_nat: nat,
    da: int,
    na: int,
    db: int,
    nb: int,
    ua: int,
    ub: int,
    xa_rel: int,
    xb_rel: int,
    dy_scaled: int,
    y_scale: nat,
)
    requires
        xl < spec_p256_p(),
        yl < spec_p256_p(),
        xr < spec_p256_p(),
        yr < spec_p256_p(),
        da_nat % spec_p256_p() != 0,
        db_nat % spec_p256_p() != 0,
        y_scale == 1 || y_scale == 2,
        ({
            let pi = spec_p256_p() as int;
            let z = 3 * x2i;
            let uxl = (xl as int) - x2i + z;
            let uxr = (xr as int) - x2i + z;
            let den_s = (da * da) * (db * db);
            (da_nat as int) % pi == da % pi
                && (db_nat as int) % pi == db % pi
                && (sa * da) % pi == na % pi
                && (sb * db) % pi == nb % pi
                && uxl % pi == (sa * sa - ua) % pi
                && uxr % pi == (sb * sb - ub) % pi
                && ((na * na) * (db * db) - ua * den_s) % pi
                    == ((nb * nb) * (da * da) - ub * den_s) % pi
                && if y_scale == 1 {
                    ((yl as int) - (yr as int)) % pi
                        == (sa * (xa_rel - uxl) - sb * (xb_rel - uxr) + dy_scaled) % pi
                        && (na * da * ((xa_rel + ub) * (db * db) - nb * nb)
                            - nb * db * ((xb_rel + ua) * (da * da) - na * na)
                            + dy_scaled * den_s)
                            % pi
                            == 0
                } else {
                    (2 * ((yl as int) - (yr as int))) % pi
                        == ((2 * sa) * (xa_rel - uxl) - (2 * sb) * (xb_rel - uxr) + dy_scaled) % pi
                        && (2 * na * da * ((xa_rel + ub) * (db * db) - nb * nb)
                            - 2 * nb * db * ((xb_rel + ua) * (da * da) - na * na)
                            + dy_scaled * den_s)
                            % pi
                            == 0
                }
        }),
    ensures
        xl == xr,
        yl == yr,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    let z = 3 * x2i;
    let xli = xl as int;
    let yli = yl as int;
    let xri = xr as int;
    let yri = yr as int;
    let uxl = xli - x2i + z;
    let uxr = xri - x2i + z;
    let sc_y = y_scale as int;
    let den_s = (da * da) * (db * db);
    lemma_scale_1_or_2(y_scale, yli - yri);
    lemma_scale_1_or_2(y_scale, sa);
    lemma_scale_1_or_2(y_scale, sb);
    lemma_scale_1_or_2(y_scale, na);
    lemma_scale_1_or_2(y_scale, nb);

    let da2_nat = da_nat * da_nat;
    let db2_nat = db_nat * db_nat;
    lemma_fp_nonzero_prod(da_nat, da_nat);
    lemma_fp_nonzero_prod(db_nat, db_nat);
    let den_nat = da2_nat * db2_nat;
    lemma_fp_nonzero_prod(da2_nat, db2_nat);
    lemma_mod_mul_int(da_nat as int, da, da_nat as int, da, pi);
    lemma_mod_mul_int(db_nat as int, db, db_nat as int, db, pi);
    lemma_mod_mul_int(da2_nat as int, da * da, db2_nat as int, db * db, pi);
    assert((den_nat as int) % pi == den_s % pi);

    lemma_mod_mul_int(uxl, sa * sa - ua, den_nat as int, den_s, pi);
    lemma_mod_mul_int(sa * da, na, sa * da, na, pi);
    lemma_mod_mul_int((sa * da) * (sa * da), na * na, db * db, db * db, pi);
    lemma_mod_sub_int(
        ((sa * da) * (sa * da)) * (db * db),
        (na * na) * (db * db),
        ua * den_s,
        ua * den_s,
        pi,
    );
    lemma_ring_mul_add2(sa * sa, ua, den_s);
    lemma_ring_mul_assoc3(sa * sa, da * da, db * db);
    lemma_ring_sq2_ident(sa, da);
    assert((sa * sa - ua) * den_s == ((sa * da) * (sa * da)) * (db * db) - ua * den_s);

    lemma_mod_mul_int(uxr, sb * sb - ub, den_nat as int, den_s, pi);
    lemma_mod_mul_int(sb * db, nb, sb * db, nb, pi);
    lemma_mod_mul_int((sb * db) * (sb * db), nb * nb, da * da, da * da, pi);
    lemma_mod_sub_int(
        ((sb * db) * (sb * db)) * (da * da),
        (nb * nb) * (da * da),
        ub * den_s,
        ub * den_s,
        pi,
    );
    lemma_ring_mul_add2(sb * sb, ub, den_s);
    lemma_ring_mul_assoc3(da * da, db * db, 1);
    lemma_ring_mul_assoc3(sb * sb, db * db, da * da);
    lemma_ring_sq2_ident(sb, db);
    assert((sb * sb - ub) * den_s == ((sb * db) * (sb * db)) * (da * da) - ub * den_s);

    lemma_mod_sub_int(
        uxl * (den_nat as int),
        (na * na) * (db * db) - ua * den_s,
        uxr * (den_nat as int),
        (nb * nb) * (da * da) - ub * den_s,
        pi,
    );
    lemma_ring_mul_add2(uxl, uxr, den_nat as int);
    lemma_ring_mul_assoc3(uxl - uxr, den_nat as int, 1);
    assert(uxl - uxr == xli - xri);
    assert(uxl * (den_nat as int) - uxr * (den_nat as int) == (den_nat as int) * (xli - xri));
    lemma_ring_const_mul(0, den_nat as int);
    lemma_mod_small_int(0, pi);
    assert(((den_nat as int) * 0) % pi == 0);
    lemma_fp_cancel_int(den_nat, xli - xri, 0);
    lemma_mod_add_int(xli - xri, 0, xri, xri, pi);
    lemma_mod_small_int(xli, pi);
    lemma_mod_small_int(xri, pi);
    assert(xl == xr && uxl == uxr);

    lemma_mod_sub_int(xa_rel, xa_rel, uxr, sb * sb - ub, pi);
    lemma_mod_sub_int(xb_rel, xb_rel, uxl, sa * sa - ua, pi);
    assert(xa_rel - (sb * sb - ub) == (xa_rel + ub) - sb * sb);
    assert(xb_rel - (sa * sa - ua) == (xb_rel + ua) - sa * sa);
    lemma_mod_mul_int(sc_y * sa, sc_y * sa, xa_rel - uxr, (xa_rel + ub) - sb * sb, pi);
    lemma_mod_mul_int(sc_y * sb, sc_y * sb, xb_rel - uxl, (xb_rel + ua) - sa * sa, pi);
    lemma_mod_sub_int(
        (sc_y * sa) * (xa_rel - uxr),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb),
        (sc_y * sb) * (xb_rel - uxl),
        (sc_y * sb) * ((xb_rel + ua) - sa * sa),
        pi,
    );
    lemma_mod_add_int(
        (sc_y * sa) * (xa_rel - uxr) - (sc_y * sb) * (xb_rel - uxl),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb) - (sc_y * sb) * ((xb_rel + ua) - sa * sa),
        dy_scaled,
        dy_scaled,
        pi,
    );
    assert(
        sc_y * sa * (xa_rel - uxl) - sc_y * sb * (xb_rel - uxr) + dy_scaled
            == (sc_y * sa) * (xa_rel - uxr) - (sc_y * sb) * (xb_rel - uxl) + dy_scaled
    );

    let sden_nat: nat = y_scale * den_nat;
    lemma_mod_small_int(sc_y, pi);
    lemma_fp_nonzero_prod(y_scale, den_nat);
    lemma_mod_mul_int(
        den_nat as int,
        den_s,
        sc_y * (yli - yri),
        (sc_y * sa) * ((xa_rel + ub) - sb * sb) - (sc_y * sb) * ((xb_rel + ua) - sa * sa)
            + dy_scaled,
        pi,
    );
    lemma_scale_1_or_2(y_scale, den_nat as int);
    assert((sden_nat as int) == sc_y * (den_nat as int));
    lemma_ring_mul_assoc3(den_nat as int, sc_y, yli - yri);
    assert((den_nat as int) * (sc_y * (yli - yri)) == (sden_nat as int) * (yli - yri));

    let qb = (xa_rel + ub) * (db * db) - (sb * db) * (sb * db);
    let qb_s = (xa_rel + ub) * (db * db) - nb * nb;
    let qa = (xb_rel + ua) * (da * da) - (sa * da) * (sa * da);
    let qa_s = (xb_rel + ua) * (da * da) - na * na;
    lemma_mod_sub_int((xa_rel + ub) * (db * db), (xa_rel + ub) * (db * db), (sb * db) * (sb * db), nb * nb, pi);
    lemma_mod_sub_int((xb_rel + ua) * (da * da), (xb_rel + ua) * (da * da), (sa * da) * (sa * da), na * na, pi);
    lemma_mod_mul_int(sc_y, sc_y, sa * da, na, pi);
    lemma_mod_mul_int(sc_y * (sa * da), sc_y * na, da, da, pi);
    lemma_mod_mul_int((sc_y * (sa * da)) * da, (sc_y * na) * da, qb, qb_s, pi);
    lemma_mod_mul_int(sc_y, sc_y, sb * db, nb, pi);
    lemma_mod_mul_int(sc_y * (sb * db), sc_y * nb, db, db, pi);
    lemma_mod_mul_int((sc_y * (sb * db)) * db, (sc_y * nb) * db, qa, qa_s, pi);
    lemma_mod_sub_int(
        ((sc_y * (sa * da)) * da) * qb,
        ((sc_y * na) * da) * qb_s,
        ((sc_y * (sb * db)) * db) * qa,
        ((sc_y * nb) * db) * qa_s,
        pi,
    );
    lemma_mod_add_int(
        ((sc_y * (sa * da)) * da) * qb - ((sc_y * (sb * db)) * db) * qa,
        ((sc_y * na) * da) * qb_s - ((sc_y * nb) * db) * qa_s,
        dy_scaled * den_s,
        dy_scaled * den_s,
        pi,
    );
    let ta = (sc_y * sa) * ((xa_rel + ub) - sb * sb);
    let tb = (sc_y * sb) * ((xb_rel + ua) - sa * sa);
    lemma_ring_mul_add2(ta - tb, dy_scaled, den_s);
    lemma_ring_mul_add2(ta, tb, den_s);
    lemma_ring_mul_assoc3(den_s, dy_scaled, 1);

    lemma_ring_mul4_helpers(da * da, db * db, sc_y * sa, (xa_rel + ub) - sb * sb);
    lemma_ring_mul_assoc3(da * da, sc_y * sa, 1);
    lemma_ring_mul_assoc3(sc_y * sa, da, da);
    lemma_ring_mul_assoc3(sc_y, sa, da);
    lemma_ring_mul_assoc3(db * db, (xa_rel + ub) - sb * sb, 1);
    lemma_ring_mul_add2(xa_rel + ub, sb * sb, db * db);
    assert(den_s * ta == ((sc_y * (sa * da)) * da) * qb);

    lemma_ring_mul4_helpers(db * db, da * da, sc_y * sb, (xb_rel + ua) - sa * sa);
    lemma_ring_mul_assoc3(db * db, sc_y * sb, 1);
    lemma_ring_mul_assoc3(sc_y * sb, db, db);
    lemma_ring_mul_assoc3(sc_y, sb, db);
    lemma_ring_mul_assoc3(da * da, (xb_rel + ua) - sa * sa, 1);
    lemma_ring_mul_add2(xb_rel + ua, sa * sa, da * da);
    assert(den_s * tb == ((sc_y * (sb * db)) * db) * qa);

    assert(
        den_s
            * ((sc_y * sa) * ((xa_rel + ub) - sb * sb) - (sc_y * sb) * ((xb_rel + ua) - sa * sa)
                + dy_scaled)
            == ((sc_y * (sa * da)) * da) * qb - ((sc_y * (sb * db)) * db) * qa + dy_scaled * den_s
    );
    assert(
        ((sc_y * na) * da) * qb_s - ((sc_y * nb) * db) * qa_s + dy_scaled * den_s
            == sc_y * na * da * ((xa_rel + ub) * (db * db) - nb * nb)
                - sc_y * nb * db * ((xb_rel + ua) * (da * da) - na * na)
                + dy_scaled * den_s
    );
    lemma_ring_const_mul(0, sden_nat as int);
    assert(((sden_nat as int) * 0) % pi == 0);
    lemma_fp_cancel_int(sden_nat, yli - yri, 0);
    lemma_mod_add_int(yli - yri, 0, yri, yri, pi);
    lemma_mod_small_int(yli, pi);
    lemma_mod_small_int(yri, pi);
}

/// Generic non-degenerate 3-point associativity (simultaneously covering chord & tangent for
/// `P1 + P2` and `P2 + P3` whenever `x(P1 + P2) != x3` and `x1 != x(P2 + P3)`).
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_p256_assoc_generic(x1: nat, y1: nat, x2: nat, y2: nat, x3: nat, y3: nat)
    requires
        spec_on_p256_affine(x1, y1),
        spec_on_p256_affine(x2, y2),
        spec_on_p256_affine(x3, y3),
        !(x1 == x2 && (y1 + y2) % spec_p256_p() == 0),
        !(x2 == x3 && (y2 + y3) % spec_p256_p() == 0),
        match (
            spec_p256_add_affine(
                P256Affine::Finite { x: x1, y: y1 },
                P256Affine::Finite { x: x2, y: y2 },
            ),
            spec_p256_add_affine(
                P256Affine::Finite { x: x2, y: y2 },
                P256Affine::Finite { x: x3, y: y3 },
            ),
        ) {
            (P256Affine::Finite { x: x4, .. }, P256Affine::Finite { x: x5, .. }) =>
                x4 != x3 && x1 != x5,
            _ => false,
        },
    ensures
        spec_p256_add_affine(
            spec_p256_add_affine(
                P256Affine::Finite { x: x1, y: y1 },
                P256Affine::Finite { x: x2, y: y2 },
            ),
            P256Affine::Finite { x: x3, y: y3 },
        ) == spec_p256_add_affine(
            P256Affine::Finite { x: x1, y: y1 },
            spec_p256_add_affine(
                P256Affine::Finite { x: x2, y: y2 },
                P256Affine::Finite { x: x3, y: y3 },
            ),
        ),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_p_gt_3();
    let p = spec_p256_p();
    let pi = p as int;
    let p1 = P256Affine::Finite { x: x1, y: y1 };
    let p2 = P256Affine::Finite { x: x2, y: y2 };
    let p3 = P256Affine::Finite { x: x3, y: y3 };
    lemma_p256_add_comm(p2, p3);
    assert(!(x3 == x2 && (y3 + y2) % p == 0)) by {
        assert(y2 + y3 == y3 + y2);
    };
    let l1n = lemma_p256_unified_slope(x1, y1, x2, y2);
    let l2n = lemma_p256_unified_slope(x3, y3, x2, y2);

    let p4 = spec_p256_add_affine(p1, p2);
    let p5 = spec_p256_add_affine(p2, p3);
    let (x4, y4) = spec_affine_coords(p4);
    let (x5, y5) = spec_affine_coords(p5);
    lemma_p256_add_comm(p4, p3);
    let s1n = lemma_p256_unified_slope(x3, y3, x4, y4);
    let s2n = lemma_p256_unified_slope(x1, y1, x5, y5);
    let p6_l = spec_p256_add_affine(p3, p4);
    let p6_r = spec_p256_add_affine(p1, p5);
    let (x6_l, y6_l) = spec_affine_coords(p6_l);
    let (x6_r, y6_r) = spec_affine_coords(p6_r);

    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x3i = x3 as int;
    let y3i = y3 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let x5i = x5 as int;
    let y5i = y5 as int;
    let x6_li = x6_l as int;
    let y6_li = y6_l as int;
    let x6_ri = x6_r as int;
    let y6_ri = y6_r as int;
    let l1 = l1n as int;
    let l2 = l2n as int;
    let s1 = s1n as int;
    let s2 = s2n as int;

    let u1 = x1i - x2i;
    let u3 = x3i - x2i;
    let z = 3 * x2i;
    let w = 2 * y2i;
    let u4_s = l1 * l1 - z - u1;
    let u5_s = l2 * l2 - z - u3;
    let t = (w * l1 + u1 * u4_s) - (w * l2 + u3 * u5_s);

    let dx_l = u3 - u4_s;
    let dy_l = w + l2 * u3 + l1 * u4_s;
    let dx_r = u5_s - u1;
    let dy_r = -w - l2 * u5_s - l1 * u1;

    let d_l = lemma_p256_diff_nonzero_mod_p(x3, x4);
    let d_r = lemma_p256_diff_nonzero_mod_p(x5, x1);
    assert(
        (x3i - x4i) % pi == dx_l % pi
            && (x5i - x1i) % pi == dx_r % pi
            && (d_l as int) % pi == dx_l % pi
            && (d_r as int) % pi == dx_r % pi
    ) by {
        lemma_mod_sub_int(u3, u3, x4i - x2i, u4_s, pi);
        assert(u3 - (x4i - x2i) == x3i - x4i);
        lemma_mod_sub_int(x5i - x2i, u5_s, u1, u1, pi);
        assert((x5i - x2i) - u1 == x5i - x1i);
    };

    assert((s1 * dx_l) % pi == dy_l % pi) by {
        lemma_mod_mul_int(s1, s1, x3i - x4i, dx_l, pi);
        lemma_mod_mul_int(l1, l1, x4i - x2i, u4_s, pi);
        lemma_mod_sub_int(y3i - y2i, l2 * u3, y4i + y2i, -(l1 * (x4i - x2i)), pi);
        lemma_mod_add_int(w, w, (y3i - y2i) - (y4i + y2i), l2 * u3 - (-(l1 * (x4i - x2i))), pi);
        lemma_mod_add_int(w + l2 * u3, w + l2 * u3, l1 * (x4i - x2i), l1 * u4_s, pi);
        assert(w + ((y3i - y2i) - (y4i + y2i)) == y3i - y4i);
        assert(w + (l2 * u3 - (-(l1 * (x4i - x2i)))) == w + l2 * u3 + l1 * (x4i - x2i));
    };

    assert((s2 * dx_r) % pi == dy_r % pi) by {
        lemma_mod_sub_int(0, 0, y1i - y5i, s2 * (x1i - x5i), pi);
        lemma_ring_mul_add2(x1i, x5i, s2);
        lemma_ring_mul_add2(x5i, x1i, s2);
        assert(0 - (y1i - y5i) == y5i - y1i && 0 - s2 * (x1i - x5i) == s2 * (x5i - x1i));
        lemma_mod_mul_int(s2, s2, x5i - x1i, dx_r, pi);
        lemma_mod_mul_int(l2, l2, x5i - x2i, u5_s, pi);
        lemma_mod_sub_int(y5i + y2i, -(l2 * (x5i - x2i)), y1i - y2i, l1 * u1, pi);
        lemma_mod_sub_int((y5i + y2i) - (y1i - y2i), -(l2 * (x5i - x2i)) - l1 * u1, w, w, pi);
        lemma_mod_sub_int(-w - l1 * u1, -w - l1 * u1, l2 * (x5i - x2i), l2 * u5_s, pi);
        assert((y5i + y2i) - (y1i - y2i) - w == y5i - y1i);
        assert(-(l2 * (x5i - x2i)) - l1 * u1 - w == -w - l1 * u1 - l2 * (x5i - x2i));
        assert(-w - l1 * u1 - l2 * u5_s == dy_r);
    };

    assert(
        (x6_li - x2i + z) % pi == (s1 * s1 - (u4_s + u3)) % pi
            && (x6_ri - x2i + z) % pi == (s2 * s2 - (u1 + u5_s)) % pi
    ) by {
        lemma_mod_sub_int(x6_li, s1 * s1 - x3i - x4i, x2i - z, x2i - z, pi);
        lemma_mod_add_int(u3, u3, x4i - x2i, u4_s, pi);
        lemma_mod_sub_int(s1 * s1, s1 * s1, x3i + x4i - 2 * x2i, u3 + u4_s, pi);
        assert((s1 * s1 - x3i - x4i) - (x2i - z) == s1 * s1 - (x3i + x4i - 2 * x2i));
        assert(u3 + (x4i - x2i) == x3i + x4i - 2 * x2i && u3 + u4_s == u4_s + u3);

        lemma_mod_sub_int(x6_ri, s2 * s2 - x1i - x5i, x2i - z, x2i - z, pi);
        lemma_mod_add_int(u1, u1, x5i - x2i, u5_s, pi);
        lemma_mod_sub_int(s2 * s2, s2 * s2, x1i + x5i - 2 * x2i, u1 + u5_s, pi);
        assert((s2 * s2 - x1i - x5i) - (x2i - z) == s2 * s2 - (x1i + x5i - 2 * x2i));
        assert(u1 + (x5i - x2i) == x1i + x5i - 2 * x2i);
    };

    assert(
        (y6_li - y6_ri) % pi
            == (s1 * ((u3 + z) - (x6_li - x2i + z)) - s2 * ((u1 + z) - (x6_ri - x2i + z))
                + (l1 * u1 - l2 * u3))
                % pi
    ) by {
        lemma_mod_sub_int(y6_li, s1 * (x3i - x6_li) - y3i, y6_ri, s2 * (x1i - x6_ri) - y1i, pi);
        lemma_mod_sub_int(y1i - y2i, l1 * u1, y3i - y2i, l2 * u3, pi);
        lemma_mod_add_int(
            s1 * (x3i - x6_li) - s2 * (x1i - x6_ri),
            s1 * (x3i - x6_li) - s2 * (x1i - x6_ri),
            (y1i - y2i) - (y3i - y2i),
            l1 * u1 - l2 * u3,
            pi,
        );
        assert(
            (s1 * (x3i - x6_li) - y3i) - (s2 * (x1i - x6_ri) - y1i)
                == s1 * (x3i - x6_li) - s2 * (x1i - x6_ri) + ((y1i - y2i) - (y3i - y2i))
        );
        assert((u3 + z) - (x6_li - x2i + z) == x3i - x6_li);
        assert((u1 + z) - (x6_ri - x2i + z) == x1i - x6_ri);
    };

    let den_s = (dx_l * dx_l) * (dx_r * dx_r);
    assert(
        ((dy_l * dy_l) * (dx_r * dx_r) - (u4_s + u3) * den_s) % pi
            == ((dy_r * dy_r) * (dx_l * dx_l) - (u1 + u5_s) * den_s) % pi
            && (dy_l * dx_l * (((u3 + z) + (u1 + u5_s)) * (dx_r * dx_r) - dy_r * dy_r)
                - dy_r * dx_r * (((u1 + z) + (u4_s + u3)) * (dx_l * dx_l) - dy_l * dy_l)
                + (l1 * u1 - l2 * u3) * den_s)
                % pi
                == 0
    ) by {
        assert(z == l1 * l1 - u1 - u4_s);
        lemma_mod_sub_int(
            w * l1 + u1 * u4_s,
            3 * x2i * x2i + (pi - 3),
            w * l2 + u3 * u5_s,
            3 * x2i * x2i + (pi - 3),
            pi,
        );
        lemma_mod_small_int(0, pi);
        assert(t % pi == 0);
        let cx = lemma_ring_assoc_generic_x(u1, u3, u4_s, w, l1, l2);
        let cy = lemma_ring_assoc_generic_y(u1, u3, u4_s, w, l1, l2);
        lemma_mod_mul_int(cx, cx, t, 0, pi);
        lemma_mod_mul_int(cy, cy, t, 0, pi);
        lemma_ring_const_mul(0, cx);
        lemma_ring_const_mul(0, cy);
        assert(cx * 0 == 0 && cy * 0 == 0);
        let lhs_x = (dy_l * dy_l) * (dx_r * dx_r) - (u4_s + u3) * den_s;
        let rhs_x = (dy_r * dy_r) * (dx_l * dx_l) - (u1 + u5_s) * den_s;
        lemma_mod_add_int(lhs_x - rhs_x, 0, rhs_x, rhs_x, pi);
        assert((lhs_x - rhs_x) + rhs_x == lhs_x);
        assert((u3 + z) + (u1 + u5_s) == u1 + l2 * l2);
        assert((u1 + z) + (u4_s + u3) == u3 + l1 * l1);
    };
    lemma_p256_two_slopes_eq_coords(
        x6_l, y6_l, x6_r, y6_r, x2i, s1, s2, d_l, d_r, dx_l, dy_l, dx_r, dy_r,
        u4_s + u3, u1 + u5_s, u3 + z, u1 + z, l1 * u1 - l2 * u3, 1,
    );
}

proof fn lemma_mod_self_zero_pos(p: nat)
    requires
        p > 0,
    ensures
        p % p == 0,
{
    assert(p % p == 0) by (nonlinear_arith)
        requires
            p > 0,
    ;
}

proof fn lemma_p256_p_gt_3()
    ensures
        spec_p256_p() > 3,
{
    assert(spec_p256_p() > 3) by (compute_only);
}

/// Subcase `y2 == 0` of `lemma_p256_add_assoc_abab`.
#[verifier::rlimit(25)]
proof fn lemma_p256_add_assoc_abab_y2_zero(a: P256Affine, b: P256Affine)
    requires
        spec_affine_wf(a),
        spec_affine_wf(b),
        a != P256Affine::Infinity,
        b != P256Affine::Infinity,
        spec_p256_add_affine(a, b) != P256Affine::Infinity,
        spec_affine_coords(b).1 == 0,
        spec_affine_coords(spec_p256_add_affine(a, b)).1 != 0,
        spec_affine_coords(spec_p256_add_affine(a, b)).0 != spec_affine_coords(b).0,
    ensures
        spec_p256_add_affine(spec_p256_add_affine(a, b), spec_p256_add_affine(a, b))
            == spec_p256_add_affine(a, spec_p256_add_affine(b, spec_p256_add_affine(a, b))),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_p_gt_3();
    let p = spec_p256_p();
    let pi = p as int;
    let c = spec_p256_add_affine(a, b);
    lemma_p256_add_affine_preserves_wf(a, b);
    lemma_p256_add_eq_infinity_iff(a, b);
    let (x1, y1) = match a { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let (x2, y2) = match b { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let (x4, y4) = match c { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let l1n = lemma_p256_unified_slope(x1, y1, x2, y2);
    lemma_mod_small_int(2, pi);
    lemma_mod_small_int(y4 as int, pi);
    lemma_fp_nonzero_prod(2, y4);
    assert(((y4 + y4) % p) == ((2 * y4) % p) && ((2 * y4) % p) != 0);
    let sc_n = lemma_p256_unified_slope(x4, y4, x4, y4);
    let lhs_pt = spec_p256_add_affine(c, c);
    let (xl, yl) = match lhs_pt { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let xli = xl as int;
    let yli = yl as int;
    let l1 = l1n as int;
    let sc = sc_n as int;
    let u1 = x1i - x2i;
    let z = 3 * x2i;
    let u4_s = l1 * l1 - z - u1;
    assert(z == l1 * l1 - u1 - u4_s);

    lemma_mod_sub_int(xli, sc * sc - x4i - x4i, x2i - z, x2i - z, pi);
    lemma_mod_mul_int(2, 2, x4i - x2i, u4_s, pi);
    lemma_mod_sub_int(sc * sc, sc * sc, 2 * (x4i - x2i), 2 * u4_s, pi);
    assert((sc * sc - x4i - x4i) - (x2i - z) == sc * sc - 2 * (x4i - x2i));
    lemma_mod_add_int(x4i - x2i, u4_s, x2i - xli, x2i - xli, pi);
    assert((x4i - x2i) + (x2i - xli) == x4i - xli);
    assert(u4_s + (x2i - xli) == (u4_s + z) - (xli - x2i + z));

    lemma_mod_small_int(0, pi);
    assert(0nat % p == 0);
    lemma_mod_self_zero_pos(p);
    assert(spec_p256_neg_affine(b) == b);
    lemma_p256_add_comm(b, c);
    lemma_p256_add_cancel(a, b);
    if y1 == 0 {
        if x1 != x2 {
            let d12 = lemma_p256_diff_nonzero_mod_p(x1, x2);
            lemma_mod_mul_int(l1, l1, u1, d12 as int, pi);
            lemma_ring_zero_mul(l1);
            assert(y1i - y2i == 0 && (l1 * 0) % pi == 0);
            lemma_fp_cancel_int(d12, l1, 0);
            lemma_mod_sub_int(0, 0, l1, 0, pi);
            lemma_mod_mul_int(-l1, 0, x4i - x2i, x4i - x2i, pi);
            lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
            lemma_ring_zero_mul(x4i - x2i);
            assert(y4i + y2i == y4i);
            lemma_mod_small_int(y4i, pi);
        } else {
            assert(a == b);
            assert(spec_p256_neg_affine(a) == a);
            lemma_p256_add_inverse(a);
        }
        return;
    }
    lemma_mod_small_int(y1i, pi);
    lemma_fp_nonzero_prod(2, y1);
    assert(((y1 + y1) % p) == ((2 * y1) % p) && ((2 * y1) % p) != 0);
    let sa_n = lemma_p256_unified_slope(x1, y1, x1, y1);
    let rhs_pt = spec_p256_add_affine(a, a);
    let (xr, yr) = match rhs_pt { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let sa = sa_n as int;
    let xri = xr as int;
    let yri = yr as int;

    assert(y1i - y2i == y1i && y4i + y2i == y4i && 2 * y2i * l1 == 0);
    lemma_mod_mul_int(-l1, -l1, x4i - x2i, u4_s, pi);
    lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
    lemma_ring_mul_assoc3(l1, u4_s, 1);

    let num_c = u1 * u4_s + 2 * z * u4_s + 3 * u4_s * u4_s;
    let den_c = -2 * l1 * u4_s;
    let num_a = u1 * u4_s + 2 * z * u1 + 3 * u1 * u1;
    let den_a = 2 * l1 * u1;

    lemma_mod_mul_int(2, 2, y4i, -(l1 * u4_s), pi);
    lemma_ring_mul_assoc3(2, l1, u4_s);
    lemma_ring_mul_assoc3(2, -(l1 * u4_s), 1);
    lemma_ring_mul_assoc3(2 * y4i, sc, 1);
    lemma_ring_mul_assoc3(-2, l1, u4_s);
    lemma_ring_zero_mul(sc * sc - 3 * x4i - (x4i - x4i));
    assert(2 * (-(l1 * u4_s)) == den_c && (x4i - x4i) == 0);
    assert(0 * (sc * sc - 3 * x4i - (x4i - x4i)) == 0);
    lemma_mod_mul_int(sc, sc, 2 * y4i, den_c, pi);
    lemma_mod_mul_int(x4i - x2i, u4_s, x4i - x2i, u4_s, pi);
    lemma_mod_mul_int(2 * z, 2 * z, x4i - x2i, u4_s, pi);
    lemma_mod_mul_int(3, 3, (x4i - x2i) * (x4i - x2i), u4_s * u4_s, pi);
    lemma_mod_add_int(3 * x2i * x2i + (pi - 3), u1 * u4_s, (2 * z) * (x4i - x2i), (2 * z) * u4_s, pi);
    lemma_mod_add_int(
        3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i),
        u1 * u4_s + (2 * z) * u4_s,
        3 * ((x4i - x2i) * (x4i - x2i)),
        3 * (u4_s * u4_s),
        pi,
    );
    lemma_ring_3x2_shift(x2i, x4i);
    lemma_ring_mul_assoc3(3, u4_s, u4_s);
    assert(3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i) + 3 * ((x4i - x2i) * (x4i - x2i))
        == 3 * x4i * x4i + (pi - 3));
    assert(u1 * u4_s + (2 * z) * u4_s + 3 * (u4_s * u4_s) == num_c);

    lemma_mod_mul_int(2, 2, y1i, l1 * u1, pi);
    lemma_ring_mul_assoc3(2, l1, u1);
    lemma_ring_mul_assoc3(2 * y1i, sa, 1);
    lemma_ring_zero_mul(sa * sa - 3 * x1i - (x1i - x1i));
    assert(2 * (l1 * u1) == den_a && (x1i - x1i) == 0);
    assert(0 * (sa * sa - 3 * x1i - (x1i - x1i)) == 0);
    lemma_mod_mul_int(sa, sa, 2 * y1i, den_a, pi);
    lemma_mod_add_int(3 * x2i * x2i + (pi - 3), u1 * u4_s, (2 * z) * u1 + 3 * (u1 * u1), (2 * z) * u1 + 3 * (u1 * u1), pi);
    lemma_ring_3x2_shift(x2i, x1i);
    lemma_ring_mul_assoc3(3, u1, u1);
    assert(3 * x2i * x2i + (pi - 3) + ((2 * z) * u1 + 3 * (u1 * u1)) == 3 * x1i * x1i + (pi - 3));

    lemma_mod_sub_int(xri, sa * sa - x1i - x1i, x2i - z, x2i - z, pi);
    assert((sa * sa - x1i - x1i) - (x2i - z) == sa * sa - 2 * u1);
    lemma_mod_sub_int(yli, sc * (x4i - xli) - y4i, yri, sa * (x1i - xri) - y1i, pi);
    lemma_mod_mul_int(sc, sc, x4i - xli, (u4_s + z) - (xli - x2i + z), pi);
    lemma_mod_sub_int(y1i, l1 * u1, y4i, -(l1 * u4_s), pi);
    lemma_ring_mul_add2(u4_s, u1, l1);
    assert((sc * (x4i - xli) - y4i) - (sa * (x1i - xri) - y1i) == sc * (x4i - xli) - sa * (x1i - xri) + (y1i - y4i));
    assert(l1 * u1 - (-(l1 * u4_s)) == l1 * (u4_s + u1));
    assert((u1 + z) - (xri - x2i + z) == x1i - xri);
    lemma_mod_sub_int(
        sc * (x4i - xli),
        sc * ((u4_s + z) - (xli - x2i + z)),
        sa * (x1i - xri),
        sa * ((u1 + z) - (xri - x2i + z)),
        pi,
    );
    lemma_mod_add_int(
        sc * (x4i - xli) - sa * (x1i - xri),
        sc * ((u4_s + z) - (xli - x2i + z)) - sa * ((u1 + z) - (xri - x2i + z)),
        y1i - y4i,
        l1 * (u4_s + u1),
        pi,
    );
    assert(1 * (yli - yri) == yli - yri && 1 * sc == sc && 1 * sa == sa);

    lemma_ring_assoc_abab_y2_zero(u1, u4_s, l1);
    assert(1 * num_c == num_c && 1 * num_a == num_a);
    lemma_mod_small_int(0, pi);
    assert(((2 * y4) as int) % pi == den_c % pi);
    assert(((2 * y1) as int) % pi == den_a % pi);
    assert((sc * den_c) % pi == num_c % pi);
    assert((sa * den_a) % pi == num_a % pi);
    assert((xli - x2i + z) % pi == (sc * sc - 2 * u4_s) % pi);
    assert((xri - x2i + z) % pi == (sa * sa - 2 * u1) % pi);
    assert((yli - yri) % pi == (sc * ((u4_s + z) - (xli - x2i + z)) - sa * ((u1 + z) - (xri - x2i + z)) + l1 * (u4_s + u1)) % pi);
    lemma_p256_two_slopes_eq_coords(
        xl, yl, xr, yr, x2i, sc, sa, 2 * y4, 2 * y1, den_c, num_c, den_a, num_a,
        2 * u4_s, 2 * u1, u4_s + z, u1 + z, l1 * (u4_s + u1), 1,
    );
    assert(lhs_pt == rhs_pt);
    assert(spec_p256_add_affine(b, c) == a);
}

/// Degenerate 2-point doubling-sum law: `(A + B) + (A + B) == A + (B + (A + B))`.
#[verifier::rlimit(25)]
proof fn lemma_p256_add_assoc_abab(a: P256Affine, b: P256Affine)
    requires
        spec_affine_wf(a),
        spec_affine_wf(b),
    ensures
        spec_p256_add_affine(spec_p256_add_affine(a, b), spec_p256_add_affine(a, b))
            == spec_p256_add_affine(a, spec_p256_add_affine(b, spec_p256_add_affine(a, b))),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_p_gt_3();
    let p = spec_p256_p();
    let pi = p as int;
    if a == P256Affine::Infinity || b == P256Affine::Infinity {
        lemma_p256_add_identity(a);
        lemma_p256_add_identity(b);
        lemma_p256_add_identity(spec_p256_add_affine(a, b));
        lemma_p256_add_identity(spec_p256_add_affine(b, b));
        return;
    }
    let c = spec_p256_add_affine(a, b);
    lemma_p256_add_affine_preserves_wf(a, b);
    lemma_p256_add_eq_infinity_iff(a, b);
    if c == P256Affine::Infinity {
        lemma_p256_add_identity(P256Affine::Infinity);
        lemma_p256_add_identity(b);
        lemma_p256_add_inverse(a);
        return;
    }
    let (x1, y1) = match a { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let (x2, y2) = match b { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let (x4, y4) = match c { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };

    if y4 == 0 {
        lemma_mod_small_int(0, pi);
        assert(0nat % p == 0);
        lemma_mod_self_zero_pos(p);
        assert(spec_p256_neg_affine(c) == c);
        lemma_p256_add_inverse(c);
        lemma_p256_add_cancel(a, b);
        lemma_p256_neg_wf(b);
        lemma_p256_neg_add(c, spec_p256_neg_affine(b));
        lemma_p256_add_comm(c, b);
        lemma_p256_add_inverse(a);
        return;
    }
    if x4 == x2 {
        lemma_fp_same_square_eq_or_neg(y4, y2);
        if y4 == y2 {
            assert(c == b);
            lemma_p256_add_cancel(a, b);
            lemma_p256_add_inverse(b);
        } else {
            assert(y2 + y4 == y4 + y2);
            lemma_p256_add_eq_infinity_iff(b, c);
            assert(c == spec_p256_neg_affine(b));
            lemma_p256_add_cancel(a, b);
            lemma_p256_add_inverse(b);
            lemma_p256_add_identity(a);
        }
        return;
    }
    if y2 == 0 {
        lemma_p256_add_assoc_abab_y2_zero(a, b);
        return;
    }

    let l1n = lemma_p256_unified_slope(x1, y1, x2, y2);
    lemma_mod_small_int(2, pi);
    lemma_mod_small_int(y4 as int, pi);
    lemma_fp_nonzero_prod(2, y4);
    assert(((y4 + y4) % p) == ((2 * y4) % p) && ((2 * y4) % p) != 0);
    let sc_n = lemma_p256_unified_slope(x4, y4, x4, y4);
    let lhs_pt = spec_p256_add_affine(c, c);
    let (xl, yl) = match lhs_pt { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };

    let x1i = x1 as int;
    let y1i = y1 as int;
    let x2i = x2 as int;
    let y2i = y2 as int;
    let x4i = x4 as int;
    let y4i = y4 as int;
    let xli = xl as int;
    let yli = yl as int;
    let l1 = l1n as int;
    let sc = sc_n as int;
    let u1 = x1i - x2i;
    let z = 3 * x2i;
    let u4_s = l1 * l1 - z - u1;
    assert(z == l1 * l1 - u1 - u4_s);

    // Common LHS x-congruence: (xl - x2 + z) % pi == (sc^2 - 2*u4_s) % pi
    lemma_mod_sub_int(xli, sc * sc - x4i - x4i, x2i - z, x2i - z, pi);
    lemma_mod_mul_int(2, 2, x4i - x2i, u4_s, pi);
    lemma_mod_sub_int(sc * sc, sc * sc, 2 * (x4i - x2i), 2 * u4_s, pi);
    assert((sc * sc - x4i - x4i) - (x2i - z) == sc * sc - 2 * (x4i - x2i));
    lemma_mod_add_int(x4i - x2i, u4_s, x2i - xli, x2i - xli, pi);
    assert((x4i - x2i) + (x2i - xli) == x4i - xli);
    assert(u4_s + (x2i - xli) == (u4_s + z) - (xli - x2i + z));

    // Main subcase: y2 != 0, y4 != 0, x4 != x2
    lemma_p256_add_comm(b, c);
    let l2n = lemma_p256_unified_slope(x4, y4, x2, y2);
    let d = spec_p256_add_affine(c, b);
    let (x5, y5) = match d { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let l2 = l2n as int;
    let x5i = x5 as int;
    let y5i = y5 as int;

    let w_s = -(l1 + l2) * u4_s;
    lemma_mod_sub_int(y4i + y2i, -(l1 * (x4i - x2i)), y4i - y2i, l2 * (x4i - x2i), pi);
    assert((y4i + y2i) - (y4i - y2i) == 2 * y2i);
    lemma_ring_mul_add2(l1, l2, x4i - x2i);
    lemma_ring_mul_assoc3(l1 + l2, x4i - x2i, 1);
    assert(-(l1 * (x4i - x2i)) - l2 * (x4i - x2i) == (-(l1 + l2)) * (x4i - x2i));
    lemma_mod_mul_int(-(l1 + l2), -(l1 + l2), x4i - x2i, u4_s, pi);

    let u5_s = l2 * l2 - l1 * l1 + u1;
    let dx_r = l2 * l2 - l1 * l1;
    lemma_mod_sub_int(l2 * l2 - z, l2 * l2 - z, x4i - x2i, u4_s, pi);
    assert((l2 * l2 - z) - u4_s == u5_s);
    lemma_mod_sub_int(x5i - x2i, u5_s, u1, u1, pi);
    assert((x5i - x2i) - u1 == x5i - x1i && u5_s - u1 == dx_r);

    if x5 == x1 {
        lemma_mod_small_int(0, pi);
        assert(x5i - x1i == 0 && dx_r % pi == 0);
        let sl_nat: nat = (l2n + l1n) as nat;
        let dl_nat: nat = (l2n + p - l1n) as nat;
        lemma_mod_congruent_eq(l2 - l1, dl_nat as int, 1, pi);
        lemma_mod_mul_int(dl_nat as int, l2 - l1, sl_nat as int, l2 + l1, pi);
        lemma_ring_3x2_shift(l1, l2);
        assert((l2 - l1) * (l2 + l1) == dx_r);
        assert(((dl_nat * sl_nat) % p) as int == ((dl_nat as int) * (sl_nat as int)) % pi);
        lemma_p256_p_is_prime();
        lemma_euclid_prime(p, dl_nat, sl_nat);
        if sl_nat % p == 0 {
            assert(((sl_nat % p) as int) == (l1 + l2) % pi);
            lemma_mod_sub_int(0, 0, l1 + l2, 0, pi);
            lemma_mod_mul_int(-(l1 + l2), 0, x4i - x2i, x4i - x2i, pi);
            lemma_ring_zero_mul(x4i - x2i);
            assert(0 * (x4i - x2i) == 0);
            lemma_mod_small_int(y2i, pi);
            lemma_fp_nonzero_prod(2, y2);
            assert(((2 * y2) % p) as int == (2 * y2i) % pi);
        } else {
            assert(((dl_nat % p) as int) == (dl_nat as int) % pi);
            lemma_mod_add_int(l2 - l1, 0, l1, l1, pi);
            lemma_mod_small_int(l2, pi);
            lemma_mod_small_int(l1, pi);
            assert(l2 == l1);
            lemma_mod_add_int(y4i + y2i, -(l1 * (x4i - x2i)), y4i - y2i, l1 * (x4i - x2i), pi);
            assert((y4i + y2i) + (y4i - y2i) == 2 * y4i);
            assert(-(l1 * (x4i - x2i)) + l1 * (x4i - x2i) == 0);
            assert(((2 * y4) % p) as int == (2 * y4i) % pi);
        }
        return;
    }

    let s2_n = lemma_p256_unified_slope(x1, y1, x5, y5);
    let rhs_pt = spec_p256_add_affine(a, d);
    let (xr, yr) = match rhs_pt { P256Affine::Finite { x, y } => (x, y), P256Affine::Infinity => { return; } };
    let s2 = s2_n as int;
    let xri = xr as int;
    let yri = yr as int;

    let t_s = w_s * l1 + u1 * u4_s;
    let num_s1 = t_s + 2 * z * u4_s + 3 * u4_s * u4_s;
    let den_s1 = -2 * l1 * u4_s - w_s;
    let dy_r = -w_s - l2 * u5_s - l1 * u1;

    lemma_mod_mul_int(-l1, -l1, x4i - x2i, u4_s, pi);
    lemma_ring_mul_assoc3(l1, x4i - x2i, 1);
    lemma_mod_sub_int(y4i + y2i, (-l1) * u4_s, y2i, y2i, pi);
    assert((y4i + y2i) - y2i == y4i);
    lemma_mod_mul_int(2, 2, y4i, (-l1) * u4_s - y2i, pi);
    lemma_ring_mul_assoc3(2, -l1, u4_s);
    assert(2 * ((-l1) * u4_s - y2i) == -2 * l1 * u4_s - 2 * y2i);
    lemma_mod_sub_int(-2 * l1 * u4_s, -2 * l1 * u4_s, 2 * y2i, w_s, pi);

    lemma_mod_mul_int(sc, sc, 2 * y4i, den_s1, pi);
    lemma_ring_mul_assoc3(2 * y4i, sc, 1);
    lemma_ring_zero_mul(sc * sc - 3 * x4i - (x4i - x4i));
    assert((x4i - x4i) == 0 && 0 * (sc * sc - 3 * x4i - (x4i - x4i)) == 0);
    lemma_mod_mul_int(2 * y2i, w_s, l1, l1, pi);
    lemma_mod_add_int((2 * y2i) * l1, w_s * l1, u1 * u4_s, u1 * u4_s, pi);
    lemma_mod_mul_int(x4i - x2i, u4_s, x4i - x2i, u4_s, pi);
    lemma_mod_mul_int(2 * z, 2 * z, x4i - x2i, u4_s, pi);
    lemma_mod_mul_int(3, 3, (x4i - x2i) * (x4i - x2i), u4_s * u4_s, pi);
    lemma_mod_add_int(3 * x2i * x2i + (pi - 3), t_s, (2 * z) * (x4i - x2i), (2 * z) * u4_s, pi);
    lemma_mod_add_int(
        3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i),
        t_s + (2 * z) * u4_s,
        3 * ((x4i - x2i) * (x4i - x2i)),
        3 * (u4_s * u4_s),
        pi,
    );
    lemma_ring_3x2_shift(x2i, x4i);
    lemma_ring_mul_assoc3(3, u4_s, u4_s);
    assert(3 * x2i * x2i + (pi - 3) + (2 * z) * (x4i - x2i) + 3 * ((x4i - x2i) * (x4i - x2i))
        == 3 * x4i * x4i + (pi - 3));
    assert(t_s + (2 * z) * u4_s + 3 * (u4_s * u4_s) == num_s1);

    lemma_mod_sub_int(0, 0, y1i - y5i, s2 * (x1i - x5i), pi);
    lemma_ring_mul_add2(x1i, x5i, s2);
    lemma_ring_mul_add2(x5i, x1i, s2);
    assert(0 - (y1i - y5i) == y5i - y1i && 0 - s2 * (x1i - x5i) == s2 * (x5i - x1i));
    lemma_mod_mul_int(s2, s2, x5i - x1i, dx_r, pi);
    lemma_mod_mul_int(-l2, -l2, x5i - x2i, u5_s, pi);
    lemma_ring_mul_assoc3(l2, x5i - x2i, 1);
    lemma_ring_mul_assoc3(l2, u5_s, 1);
    lemma_mod_sub_int(y5i + y2i, (-l2) * u5_s, y1i - y2i, l1 * u1, pi);
    lemma_mod_sub_int((y5i + y2i) - (y1i - y2i), (-l2) * u5_s - l1 * u1, 2 * y2i, w_s, pi);
    assert((y5i + y2i) - (y1i - y2i) - 2 * y2i == y5i - y1i);
    assert((-l2) * u5_s - l1 * u1 - w_s == dy_r);

    lemma_mod_sub_int(xri, s2 * s2 - x1i - x5i, x2i - z, x2i - z, pi);
    lemma_mod_add_int(u1, u1, x5i - x2i, u5_s, pi);
    lemma_mod_sub_int(s2 * s2, s2 * s2, x1i + x5i - 2 * x2i, u1 + u5_s, pi);
    assert((s2 * s2 - x1i - x5i) - (x2i - z) == s2 * s2 - (x1i + x5i - 2 * x2i));
    assert(u1 + (x5i - x2i) == x1i + x5i - 2 * x2i);

    lemma_mod_sub_int(yli, sc * (x4i - xli) - y4i, yri, s2 * (x1i - xri) - y1i, pi);
    lemma_mod_mul_int(2, 2, yli - yri, (sc * (x4i - xli) - y4i) - (s2 * (x1i - xri) - y1i), pi);
    lemma_mod_mul_int(2 * sc, 2 * sc, x4i - xli, (u4_s + z) - (xli - x2i + z), pi);
    lemma_ring_mul_assoc3(2, sc, x4i - xli);
    lemma_ring_mul_assoc3(2, s2, x1i - xri);
    lemma_ring_mul_assoc3(l1, u4_s, 1);
    lemma_ring_mul_add2(u4_s, u1, 2 * l1);
    lemma_ring_mul_assoc3(2, l1, u4_s);
    lemma_ring_mul_assoc3(2, l1, u1);
    assert((u1 + z) - (xri - x2i + z) == x1i - xri);
    lemma_mod_sub_int(
        (2 * sc) * (x4i - xli),
        (2 * sc) * ((u4_s + z) - (xli - x2i + z)),
        (2 * s2) * (x1i - xri),
        (2 * s2) * ((u1 + z) - (xri - x2i + z)),
        pi,
    );
    lemma_mod_mul_int(2, 2, y1i - y2i, l1 * u1, pi);
    lemma_mod_mul_int(2, 2, y4i + y2i, (-l1) * u4_s, pi);
    lemma_mod_mul_int(2, 2, 2 * y2i, w_s, pi);
    lemma_mod_sub_int(2 * (y1i - y2i), 2 * (l1 * u1), 2 * (y4i + y2i), 2 * ((-l1) * u4_s), pi);
    lemma_mod_add_int(
        2 * (y1i - y2i) - 2 * (y4i + y2i),
        2 * (l1 * u1) - 2 * ((-l1) * u4_s),
        2 * (2 * y2i),
        2 * w_s,
        pi,
    );
    assert(2 * (l1 * u1) - 2 * ((-l1) * u4_s) + 2 * w_s == 2 * w_s + 2 * l1 * (u4_s + u1));
    lemma_mod_add_int(
        (2 * sc) * (x4i - xli) - (2 * s2) * (x1i - xri),
        (2 * sc) * ((u4_s + z) - (xli - x2i + z)) - (2 * s2) * ((u1 + z) - (xri - x2i + z)),
        2 * (y1i - y2i) - 2 * (y4i + y2i) + 2 * (2 * y2i),
        2 * w_s + 2 * l1 * (u4_s + u1),
        pi,
    );
    assert(
        2 * ((sc * (x4i - xli) - y4i) - (s2 * (x1i - xri) - y1i))
            == (2 * sc) * (x4i - xli) - (2 * s2) * (x1i - xri)
                + (2 * (y1i - y2i) - 2 * (y4i + y2i) + 2 * (2 * y2i))
    );

    let dr_nat = lemma_p256_diff_nonzero_mod_p(x5, x1);
    lemma_ring_assoc_abab_nonzero(u1, u4_s, l1, l2);
    lemma_mod_small_int(0, pi);
    lemma_p256_two_slopes_eq_coords(
        xl, yl, xr, yr, x2i, sc, s2, 2 * y4, dr_nat, den_s1, num_s1, dx_r, dy_r,
        2 * u4_s, u1 + u5_s, u4_s + z, u1 + z, 2 * w_s + 2 * l1 * (u4_s + u1), 2,
    );
}

/// Full Weierstrass associativity law: `(P1 + P2) + P3 == P1 + (P2 + P3)` for all well-formed
/// points `P1, P2, P3` on NIST P-256.
pub proof fn lemma_p256_add_assoc(p1: P256Affine, p2: P256Affine, p3: P256Affine)
    requires
        spec_affine_wf(p1),
        spec_affine_wf(p2),
        spec_affine_wf(p3),
    ensures
        spec_p256_add_affine(spec_p256_add_affine(p1, p2), p3)
            == spec_p256_add_affine(p1, spec_p256_add_affine(p2, p3)),
{
    if p1 == P256Affine::Infinity || p2 == P256Affine::Infinity || p3 == P256Affine::Infinity {
        return;
    }
    let p4 = spec_p256_add_affine(p1, p2);
    let p5 = spec_p256_add_affine(p2, p3);
    lemma_p256_add_affine_preserves_wf(p1, p2);
    lemma_p256_add_affine_preserves_wf(p2, p3);

    if p4 == P256Affine::Infinity {
        lemma_p256_add_eq_infinity_iff(p1, p2);
        lemma_p256_neg_wf(p1);
        lemma_p256_add_comm(p1, p5);
        lemma_p256_add_comm(p2, p3);
        lemma_p256_add_cancel(p3, p2);
        return;
    }
    if p5 == P256Affine::Infinity {
        lemma_p256_add_eq_infinity_iff(p2, p3);
        lemma_p256_add_cancel(p1, p2);
        return;
    }
    if spec_p256_add_affine(p4, p3) == P256Affine::Infinity {
        lemma_p256_add_eq_infinity_iff(p4, p3);
        lemma_p256_add_cancel(p1, p2);
        lemma_p256_neg_wf(p2);
        lemma_p256_neg_add(p4, spec_p256_neg_affine(p2));
        lemma_p256_add_comm(p3, p2);
        lemma_p256_add_inverse(p1);
        return;
    }
    if spec_p256_add_affine(p1, p5) == P256Affine::Infinity {
        lemma_p256_add_eq_infinity_iff(p1, p5);
        lemma_p256_neg_wf(p1);
        lemma_p256_add_comm(p2, p3);
        lemma_p256_add_cancel(p3, p2);
        lemma_p256_neg_wf(p2);
        lemma_p256_neg_wf(p3);
        lemma_p256_neg_add(p5, spec_p256_neg_affine(p2));
        lemma_p256_neg_wf(p4);
        lemma_p256_add_inverse(p4);
        return;
    }

    let (x1, y1) = spec_affine_coords(p1);
    let (x2, y2) = spec_affine_coords(p2);
    let (x3, y3) = spec_affine_coords(p3);
    let (x4, y4) = spec_affine_coords(p4);
    let (x5, y5) = spec_affine_coords(p5);
    lemma_affine_wf_coords_zero_iff_inf(p1);
    lemma_affine_wf_coords_zero_iff_inf(p2);
    lemma_affine_wf_coords_zero_iff_inf(p3);
    lemma_affine_wf_coords_zero_iff_inf(p4);
    lemma_affine_wf_coords_zero_iff_inf(p5);

    if x4 == x3 {
        lemma_fp_same_square_eq_or_neg(y4, y3);
        assert(p3 == p4);
        lemma_p256_add_assoc_abab(p1, p2);
        return;
    }
    if x1 == x5 {
        lemma_fp_same_square_eq_or_neg(y1, y5);
        assert(p1 == p5);
        lemma_p256_add_comm(p2, p3);
        lemma_p256_add_comm(spec_p256_add_affine(p5, p2), p3);
        lemma_p256_add_comm(p2, p5);
        lemma_p256_add_assoc_abab(p3, p2);
        return;
    }
    lemma_p256_assoc_generic(x1, y1, x2, y2, x3, y3);
}


} // verus!
