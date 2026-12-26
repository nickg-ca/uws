//! P-256 Jacobian/Montgomery point types and point doubling/addition algorithms.

use vstd::prelude::*;

use super::arith32::*;
use super::arith64::*;
use super::group_law::*;
#[cfg(verus_only)]
use super::inv::*;
#[cfg(verus_only)]
use super::number_theory::*;
#[cfg(verus_only)]
use crate::math::*;

verus! {

// ---------------------------------------------------------------------------
// Textbook Repeated-Addition Scalar Multiplication & Linearity on P-256
// ---------------------------------------------------------------------------

/// Canonical textbook repeated-addition scalar multiplication `[k]P` on NIST P-256.
pub open spec fn spec_p256_scalar_mul(k: nat, pt: P256Affine) -> P256Affine
    decreases k,
{
    if k == 0 {
        P256Affine::Infinity
    } else {
        spec_p256_add_affine(pt, spec_p256_scalar_mul((k - 1) as nat, pt))
    }
}

proof fn lemma_nat_zero_mul(b: nat)
    ensures
        0nat * b == 0,
{
    assert(0nat * b == 0) by (nonlinear_arith);
}

proof fn lemma_nat_mul_succ(am1: nat, b: nat)
    ensures
        (am1 + 1) * b == b + am1 * b,
{
    assert((am1 + 1) * b == b + am1 * b) by (nonlinear_arith);
}

/// `[1]P == P`.
pub proof fn lemma_p256_scalar_mul_one(pt: P256Affine)
    ensures
        spec_p256_scalar_mul(1, pt) == pt,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    reveal_with_fuel(spec_p256_scalar_mul, 2);
    assert(((1nat - 1) as nat) == 0nat);
    lemma_p256_add_identity(pt);
}

/// Scalar multiplication preserves curve well-formedness (`spec_affine_wf`).
pub proof fn lemma_p256_scalar_mul_wf(k: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_affine_wf(spec_p256_scalar_mul(k, pt)),
    decreases k,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    if k > 0 {
        let km1 = (k - 1) as nat;
        lemma_p256_scalar_mul_wf(km1, pt);
        lemma_p256_add_affine_preserves_wf(pt, spec_p256_scalar_mul(km1, pt));
    }
}

/// `[k]Infinity == Infinity` for all `k`.
pub proof fn lemma_p256_scalar_mul_infinity(k: nat)
    ensures
        spec_p256_scalar_mul(k, P256Affine::Infinity) == P256Affine::Infinity,
    decreases k,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    if k > 0 {
        lemma_p256_scalar_mul_infinity((k - 1) as nat);
        lemma_p256_add_identity(P256Affine::Infinity);
    }
}

/// Additive homomorphism of scalar multiplication: `[a + b]P == [a]P + [b]P`.
pub proof fn lemma_p256_scalar_mul_add(a: nat, b: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_scalar_mul(a + b, pt)
            == spec_p256_add_affine(spec_p256_scalar_mul(a, pt), spec_p256_scalar_mul(b, pt)),
    decreases a,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    if a == 0 {
        assert(0nat + b == b);
        lemma_p256_add_identity(spec_p256_scalar_mul(b, pt));
    } else {
        let am1 = (a - 1) as nat;
        assert(((a + b) - 1) as nat == am1 + b);
        lemma_p256_scalar_mul_add(am1, b, pt);
        lemma_p256_scalar_mul_wf(am1, pt);
        lemma_p256_scalar_mul_wf(b, pt);
        lemma_p256_add_assoc(pt, spec_p256_scalar_mul(am1, pt), spec_p256_scalar_mul(b, pt));
    }
}

/// Multiplicative composition of scalar multiplication: `[a * b]P == [a]([b]P)`.
pub proof fn lemma_p256_scalar_mul_mul(a: nat, b: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_scalar_mul(a * b, pt) == spec_p256_scalar_mul(a, spec_p256_scalar_mul(b, pt)),
    decreases a,
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    if a == 0 {
        lemma_nat_zero_mul(b);
    } else {
        let am1 = (a - 1) as nat;
        assert(a == am1 + 1);
        lemma_nat_mul_succ(am1, b);
        lemma_p256_scalar_mul_wf(b, pt);
        lemma_p256_scalar_mul_add(b, am1 * b, pt);
        lemma_p256_scalar_mul_mul(am1, b, pt);
    }
}

/// `[2 * k]P == [k]P + [k]P`.
pub proof fn lemma_p256_scalar_mul_double(k: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_scalar_mul(2 * k, pt)
            == spec_p256_add_affine(spec_p256_scalar_mul(k, pt), spec_p256_scalar_mul(k, pt)),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    assert(2 * k == k + k);
    lemma_p256_scalar_mul_add(k, k, pt);
}

/// `[k + 1]P == [k]P + P`.
pub proof fn lemma_p256_scalar_mul_succ_right(k: nat, pt: P256Affine)
    requires
        spec_affine_wf(pt),
    ensures
        spec_p256_scalar_mul(k + 1, pt)
            == spec_p256_add_affine(spec_p256_scalar_mul(k, pt), pt),
{
    hide(spec_p256_add_affine);
    hide(spec_p256_p);
    hide(spec_p256_b);
    lemma_p256_scalar_mul_add(k, 1, pt);
    lemma_p256_scalar_mul_one(pt);
}

/// Jacobian Weierstrass curve membership on canonical residue triples `(X, Y, Z)`.
pub open spec fn spec_jac_vals_on_p256(x: nat, y: nat, z: nat) -> bool {
    let p = spec_p256_p();
    let z2 = z * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    x < p && y < p && z < p
        && (z == 0
            || ((y * y) % p)
                == ((x * x * x + ((p - 3) as nat) * x * z4 + spec_p256_b() * z6) % p))
}

/// Canonical affine projection of Jacobian residue triple `(X, Y, Z)` (`Z == 0 -> Infinity`).
pub open spec fn spec_jac_vals_to_affine(x: nat, y: nat, z: nat) -> P256Affine {
    let p = spec_p256_p();
    if z == 0 {
        P256Affine::Infinity
    } else {
        let zi = spec_fp_inv(z);
        P256Affine::Finite {
            x: (x * zi * zi) % p,
            y: (y * zi * zi * zi) % p,
        }
    }
}

/// Canonical affine projection of a standard-domain `P256Point` Jacobian triple.
pub open spec fn spec_jac_to_affine(pt: &P256Point) -> P256Affine {
    let p = spec_p256_p();
    spec_jac_vals_to_affine(
        spec_u256_val(&pt.x) % p,
        spec_u256_val(&pt.y) % p,
        spec_u256_val(&pt.z) % p,
    )
}

pub(crate) proof fn lemma_jac_vals_z1(x: nat, y: nat)
    requires
        x < spec_p256_p(),
        y < spec_p256_p(),
    ensures
        spec_jac_vals_to_affine(x, y, 1) == (P256Affine::Finite { x, y }),
        spec_jac_vals_on_p256(x, y, 1) <==> spec_on_p256_affine(x, y),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_fp_inv_one();
    lemma_mod_small_int(x as int, p as int);
    lemma_mod_small_int(y as int, p as int);
    assert(x * 1 * 1 == x && y * 1 * 1 * 1 == y);
    assert(1nat * 1nat == 1nat);
    assert(((p - 3) as nat) * x * 1 == ((p - 3) as nat) * x);
    assert(spec_p256_b() * 1 == spec_p256_b());
}

/// Bidirectional equivalence between Jacobian curve equation and affine curve membership (`Z != 0`).
#[verifier::rlimit(20)]
pub proof fn lemma_jac_vals_on_curve_iff_affine(x: nat, y: nat, z: nat)
    requires
        x < spec_p256_p(),
        y < spec_p256_p(),
        0 < z < spec_p256_p(),
    ensures
        spec_jac_vals_on_p256(x, y, z) <==> spec_affine_wf(spec_jac_vals_to_affine(x, y, z)),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(x as int, pi);
    lemma_mod_small_int(y as int, pi);
    lemma_mod_small_int(z as int, pi);
    lemma_mod_small_int(1, pi);
    let zi = spec_fp_inv(z);
    lemma_fp_inv_props(z);
    let ax = (x * zi * zi) % p;
    let ay = (y * zi * zi * zi) % p;
    lemma_mod_idem_nat(x * zi * zi, p);
    lemma_mod_idem_nat(y * zi * zi * zi, p);

    let z2 = z * z;
    let z3 = z2 * z;
    let z4 = z2 * z2;
    let z6 = z4 * z2;
    lemma_fp_nonzero_prod(z, z);
    lemma_fp_nonzero_prod(z2, z);
    lemma_fp_nonzero_prod(z3, z3);
    assert(z6 == z3 * z3) by (nonlinear_arith)
        requires
            z2 == z * z,
            z3 == z2 * z,
            z4 == z2 * z2,
            z6 == z4 * z2,
    ;
    assert(z6 % p != 0);

    lemma_mod_mul_nat(ax, x * zi * zi, z2, z * z, p);
    assert((x * zi * zi) * (z * z) == x * (z * zi) * (z * zi)) by (nonlinear_arith);
    lemma_mod_mul_nat(z * zi, 1, z * zi, 1, p);
    lemma_mod_mul_nat(x, x, (z * zi) * (z * zi), 1, p);
    assert((x * (z * zi) * (z * zi)) == x * ((z * zi) * (z * zi))) by (nonlinear_arith);
    assert(x * 1 == x);
    assert((ax * z2) % p == x);

    lemma_mod_mul_nat(ay, y * zi * zi * zi, z3, z * z * z, p);
    assert((y * zi * zi * zi) * (z * z * z) == y * ((z * zi) * ((z * zi) * (z * zi))))
        by (nonlinear_arith);
    lemma_mod_mul_nat(z * zi, 1, (z * zi) * (z * zi), 1, p);
    lemma_mod_mul_nat(y, y, (z * zi) * ((z * zi) * (z * zi)), 1, p);
    assert(y * 1 == y);
    assert((ay * z3) % p == y);

    let axi = ax as int;
    let ayi = ay as int;
    let xi = x as int;
    let yi = y as int;
    let z2i = z2 as int;
    let z3i = z3 as int;
    let z4i = z4 as int;
    let z6i = z6 as int;
    let a = pi - 3;
    let bi = spec_p256_b() as int;

    assert((z6i * (ayi * ayi)) == (ayi * z3i) * (ayi * z3i)) by (nonlinear_arith)
        requires
            z6i == z3i * z3i,
    ;
    lemma_mod_mul_int(ayi * z3i, yi, ayi * z3i, yi, pi);
    assert((z6i * (ayi * ayi)) % pi == (yi * yi) % pi);

    let axz2 = axi * z2i;
    lemma_mod_mul_int(axz2, xi, axz2, xi, pi);
    lemma_mod_mul_int(axz2 * axz2, xi * xi, axz2, xi, pi);
    let axi_sq = axi * axi;
    assert(z6i * (axi_sq * axi) == (axz2 * axz2) * axz2) by (nonlinear_arith)
        requires
            axi_sq == axi * axi,
            axz2 == axi * z2i,
            z4i == z2i * z2i,
            z6i == z4i * z2i,
    ;
    assert((z6i * (axi_sq * axi)) % pi == (xi * xi * xi) % pi);

    lemma_mod_mul_int(a * z4i, a * z4i, axz2, xi, pi);
    assert(z6i * (a * axi) == (a * z4i) * axz2) by (nonlinear_arith)
        requires
            axz2 == axi * z2i,
            z6i == z4i * z2i,
    ;
    assert((z6i * (a * axi)) % pi == (a * xi * z4i) % pi) by {
        assert((a * z4i) * xi == a * xi * z4i) by (nonlinear_arith);
    };

    let aff_rhs = axi_sq * axi + a * axi + bi;
    let jac_rhs = xi * xi * xi + a * xi * z4i + bi * z6i;
    assert(z6i * aff_rhs == z6i * (axi_sq * axi) + z6i * (a * axi) + bi * z6i)
        by (nonlinear_arith)
        requires
            aff_rhs == axi_sq * axi + a * axi + bi,
    ;
    lemma_mod_add_int(z6i * (axi_sq * axi), xi * xi * xi, z6i * (a * axi), a * xi * z4i, pi);
    lemma_mod_add_int(
        z6i * (axi_sq * axi) + z6i * (a * axi),
        xi * xi * xi + a * xi * z4i,
        bi * z6i,
        bi * z6i,
        pi,
    );
    assert((z6i * aff_rhs) % pi == jac_rhs % pi);

    assert(((ay * ay) % p) as int == (ayi * ayi) % pi);
    assert(((ax * ax * ax + ((p - 3) as nat) * ax + spec_p256_b()) % p) as int == aff_rhs % pi);
    assert(((y * y) % p) as int == (yi * yi) % pi);
    assert(((x * x * x + ((p - 3) as nat) * x * z4 + spec_p256_b() * z6) % p) as int == jac_rhs % pi);

    if spec_jac_vals_on_p256(x, y, z) {
        assert((z6i * (ayi * ayi)) % pi == (z6i * aff_rhs) % pi);
        lemma_fp_cancel_int(z6, ayi * ayi, aff_rhs);
    }
    if spec_affine_wf(spec_jac_vals_to_affine(x, y, z)) {
        lemma_mod_mul_int(z6i, z6i, ayi * ayi, aff_rhs, pi);
    }
}

/// Branchless constant-time Jacobian point selector (`choice == 0` -> `*a`, `choice == 1` -> `*b`).
#[inline(never)]
pub fn point_cmov(a: &P256Point, b: &P256Point, choice: u32) -> (out: P256Point)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out.x@ == a.x@ && out.y@ == a.y@ && out.z@ == a.z@,
        choice == 1 ==> out.x@ == b.x@ && out.y@ == b.y@ && out.z@ == b.z@,
        (spec_jacobian_wf(a) && spec_jacobian_wf(b)) ==> spec_jacobian_wf(&out),
{
    let out = P256Point {
        x: u256_cmov(&a.x, &b.x, choice),
        y: u256_cmov(&a.y, &b.y, choice),
        z: u256_cmov(&a.z, &b.z, choice),
    };
    out
}

pub fn point_infinity() -> (out: P256Point)
    ensures
        spec_jacobian_wf(&out),
        spec_on_p256_jacobian(&out),
        spec_jac_to_affine(&out) == P256Affine::Infinity,
{
    proof {
        lemma_p256_constants_facts();
        lemma_mod_small_int(0, spec_p256_p() as int);
    }
    P256Point {
        x: u256_one(),
        y: u256_one(),
        z: u256_zero(),
    }
}

pub fn point_infinity_mont() -> (out: P256Point)
    ensures
        spec_jacobian_wf(&out),
{
    proof {
        lemma_p256_constants_facts();
    }
    P256Point {
        x: p256_r_mod_p(),
        y: p256_r_mod_p(),
        z: u256_zero(),
    }
}

pub fn point_base() -> (out: P256Point)
    ensures
        spec_jacobian_wf(&out),
        spec_on_p256_jacobian(&out),
        spec_jac_to_affine(&out) == spec_p256_g(),
{
    proof {
        lemma_p256_constants_facts();
        lemma_p256_g_wf();
        lemma_mod_small_int(spec_p256_gx() as int, spec_p256_p() as int);
        lemma_mod_small_int(spec_p256_gy() as int, spec_p256_p() as int);
        lemma_mod_small_int(1, spec_p256_p() as int);
        lemma_jac_vals_z1(spec_p256_gx(), spec_p256_gy());
    }
    P256Point {
        x: p256_gx(),
        y: p256_gy(),
        z: u256_one(),
    }
}

/// 4x64-bit Jacobian coordinate triple on P-256.
#[derive(Clone, Copy)]
pub struct P256Point64 {
    pub x: U256x64,
    pub y: U256x64,
    pub z: U256x64,
}

/// Canonical 4x64-bit field-element invariant (`X, Y, Z < p`) for a Jacobian coordinate triple.
pub open spec fn spec_jacobian64_wf(pt: &P256Point64) -> bool {
    spec_u64x4_val(&pt.x) < spec_p256_p()
        && spec_u64x4_val(&pt.y) < spec_p256_p()
        && spec_u64x4_val(&pt.z) < spec_p256_p()
}

/// Decode a Montgomery-domain `P256Point64` `(X*R, Y*R, Z*R)` to standard Jacobian residues `(X, Y, Z)`.
pub open spec fn spec_mont64_to_jac_vals(pt: &P256Point64) -> (nat, nat, nat) {
    (
        spec_fp_from_mont(spec_u64x4_val(&pt.x)),
        spec_fp_from_mont(spec_u64x4_val(&pt.y)),
        spec_fp_from_mont(spec_u64x4_val(&pt.z)),
    )
}

/// Montgomery-domain Jacobian curve membership on NIST P-256 (`X_m, Y_m, Z_m < p` and on curve).
pub open spec fn spec_on_p256_mont64(pt: &P256Point64) -> bool {
    let (x, y, z) = spec_mont64_to_jac_vals(pt);
    spec_jacobian64_wf(pt) && spec_jac_vals_on_p256(x, y, z)
}

/// Canonical affine projection of a Montgomery-domain `P256Point64` Jacobian point.
pub open spec fn spec_mont64_to_affine(pt: &P256Point64) -> P256Affine {
    let (x, y, z) = spec_mont64_to_jac_vals(pt);
    spec_jac_vals_to_affine(x, y, z)
}

pub(crate) proof fn lemma_fp_from_mont_consts()
    ensures
        spec_fp_from_mont(0) == 0,
        spec_fp_from_mont(spec_u64x4_val(&spec_p256_r_mod_p64_limbs())) == 1,
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_mod_small_int(0, p as int);
    lemma_mod_small_int(1, p as int);
    assert(0nat * spec_fp_rinv() == 0);
    assert(1nat * pow_256() == pow_256());
    lemma_fp_mont_hom_roundtrip(1, spec_u64x4_val(&spec_p256_r_mod_p64_limbs()));
}

proof fn lemma_fp_from_mont_reduce(am: nat)
    ensures
        spec_fp_from_mont(am % spec_p256_p()) == spec_fp_from_mont(am),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    lemma_mod_idem_nat(am, p);
    lemma_mod_idem_nat(spec_fp_rinv(), p);
    lemma_mod_mul_nat(am % p, am, spec_fp_rinv(), spec_fp_rinv(), p);
}

pub(crate) proof fn lemma_fp_from_mont64_val(am: nat, out: nat)
    requires
        out < spec_p256_p(),
        (out * pow_256()) % spec_p256_p() == am % spec_p256_p(),
    ensures
        out == spec_fp_from_mont(am),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let (rinv, k) = lemma_p256_fp_rinv();
    lemma_fp_mont_hom_roundtrip(0, am);
    let target = spec_fp_from_mont(am);
    lemma_mod_idem_nat(am * rinv, p);
    lemma_cancel_r_mod(out, target, pow_256(), rinv, k, p);
}

#[inline(always)]
pub fn point_to_point64(pt: &P256Point) -> (out: P256Point64)
    ensures
        spec_u64x4_val(&out.x) == spec_u256_val(&pt.x),
        spec_u64x4_val(&out.y) == spec_u256_val(&pt.y),
        spec_u64x4_val(&out.z) == spec_u256_val(&pt.z),
        spec_jacobian64_wf(&out) <==> spec_jacobian_wf(pt),
{
    P256Point64 {
        x: u256_to_u64x4(&pt.x),
        y: u256_to_u64x4(&pt.y),
        z: u256_to_u64x4(&pt.z),
    }
}

#[inline(always)]
pub fn point64_to_point(pt: &P256Point64) -> (out: P256Point)
    ensures
        spec_u256_val(&out.x) == spec_u64x4_val(&pt.x),
        spec_u256_val(&out.y) == spec_u64x4_val(&pt.y),
        spec_u256_val(&out.z) == spec_u64x4_val(&pt.z),
        spec_jacobian_wf(&out) <==> spec_jacobian64_wf(pt),
{
    P256Point {
        x: u64x4_to_u256(&pt.x),
        y: u64x4_to_u256(&pt.y),
        z: u64x4_to_u256(&pt.z),
    }
}

#[inline(always)]
pub fn point64_cmov_inline(a: &P256Point64, b: &P256Point64, choice: u64) -> (out: P256Point64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> (
            out.x@ == a.x@ && out.y@ == a.y@ && out.z@ == a.z@
            && spec_mont64_to_jac_vals(&out) == spec_mont64_to_jac_vals(a)
            && spec_mont64_to_affine(&out) == spec_mont64_to_affine(a)
            && (spec_on_p256_mont64(a) ==> spec_on_p256_mont64(&out))
        ),
        choice == 1 ==> (
            out.x@ == b.x@ && out.y@ == b.y@ && out.z@ == b.z@
            && spec_mont64_to_jac_vals(&out) == spec_mont64_to_jac_vals(b)
            && spec_mont64_to_affine(&out) == spec_mont64_to_affine(b)
            && (spec_on_p256_mont64(b) ==> spec_on_p256_mont64(&out))
        ),
        (spec_jacobian64_wf(a) && spec_jacobian64_wf(b)) ==> spec_jacobian64_wf(&out),
        (spec_on_p256_mont64(a) && spec_on_p256_mont64(b)) ==> spec_on_p256_mont64(&out),
{
    P256Point64 {
        x: u64x4_cmov_inline(&a.x, &b.x, choice),
        y: u64x4_cmov_inline(&a.y, &b.y, choice),
        z: u64x4_cmov_inline(&a.z, &b.z, choice),
    }
}

/// Branchless constant-time 4x64-bit Jacobian point selector (`choice == 0` -> `*a`, `choice == 1` -> `*b`).
#[inline(never)]
pub fn point64_cmov(a: &P256Point64, b: &P256Point64, choice: u64) -> (out: P256Point64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> (
            out.x@ == a.x@ && out.y@ == a.y@ && out.z@ == a.z@
            && spec_mont64_to_jac_vals(&out) == spec_mont64_to_jac_vals(a)
            && spec_mont64_to_affine(&out) == spec_mont64_to_affine(a)
            && (spec_on_p256_mont64(a) ==> spec_on_p256_mont64(&out))
        ),
        choice == 1 ==> (
            out.x@ == b.x@ && out.y@ == b.y@ && out.z@ == b.z@
            && spec_mont64_to_jac_vals(&out) == spec_mont64_to_jac_vals(b)
            && spec_mont64_to_affine(&out) == spec_mont64_to_affine(b)
            && (spec_on_p256_mont64(b) ==> spec_on_p256_mont64(&out))
        ),
        (spec_jacobian64_wf(a) && spec_jacobian64_wf(b)) ==> spec_jacobian64_wf(&out),
        (spec_on_p256_mont64(a) && spec_on_p256_mont64(b)) ==> spec_on_p256_mont64(&out),
{
    point64_cmov_inline(a, b, choice)
}

#[inline(always)]
pub fn point_infinity_mont64() -> (out: P256Point64)
    ensures
        spec_jacobian64_wf(&out),
        spec_on_p256_mont64(&out),
        spec_mont64_to_affine(&out) == P256Affine::Infinity,
{
    proof {
        lemma_p256_constants64_facts();
        lemma_fp_from_mont_consts();
    }
    P256Point64 {
        x: p256_r_mod_p64(),
        y: p256_r_mod_p64(),
        z: u64x4_zero(),
    }
}

proof fn lemma_jac_affine_clear_z(x: nat, y: nat, z: nat)
    requires
        x < spec_p256_p(),
        y < spec_p256_p(),
        0 < z < spec_p256_p(),
    ensures
        ({
            let p = spec_p256_p();
            let pi = p as int;
            let zi = spec_fp_inv(z);
            let ax = (x * zi * zi) % p;
            let ay = (y * zi * zi * zi) % p;
            let z2 = z * z;
            let z3 = z2 * z;
            ax < p && ay < p
                && (ax * z2) % p == x
                && (ay * z3) % p == y
                && ((ax as int) * (z2 as int)) % pi == (x as int)
                && ((ay as int) * (z3 as int)) % pi == (y as int)
                && ((ay == 0) <==> (y == 0))
        }),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(1, pi);
    lemma_mod_small_int(x as int, pi);
    lemma_mod_small_int(y as int, pi);
    lemma_mod_small_int(z as int, pi);
    let zi = spec_fp_inv(z);
    lemma_fp_inv_props(z);
    let ax = (x * zi * zi) % p;
    let ay = (y * zi * zi * zi) % p;
    let z2 = z * z;
    let z3 = z2 * z;
    lemma_mod_idem_nat(x * zi * zi, p);
    lemma_mod_idem_nat(y * zi * zi * zi, p);
    lemma_fp_nonzero_prod(z, z);
    lemma_fp_nonzero_prod(z2, z);

    lemma_mod_mul_nat(ax, x * zi * zi, z2, z * z, p);
    assert((x * zi * zi) * (z * z) == x * ((z * zi) * (z * zi))) by (nonlinear_arith);
    lemma_mod_mul_nat(z * zi, 1, z * zi, 1, p);
    lemma_mod_mul_nat(x, x, (z * zi) * (z * zi), 1, p);
    assert(x * 1 == x);
    assert(((ax * z2) % p) as int == ((ax as int) * (z2 as int)) % pi);

    lemma_mod_mul_nat(ay, y * zi * zi * zi, z3, z * z * z, p);
    assert((y * zi * zi * zi) * (z * z * z) == y * ((z * zi) * ((z * zi) * (z * zi))))
        by (nonlinear_arith);
    lemma_mod_mul_nat(z * zi, 1, (z * zi) * (z * zi), 1, p);
    lemma_mod_mul_nat(y, y, (z * zi) * ((z * zi) * (z * zi)), 1, p);
    assert(y * 1 == y);
    assert(((ay * z3) % p) as int == ((ay as int) * (z3 as int)) % pi);

    if ay == 0 {
        assert(0nat * z3 == 0);
        lemma_mod_small_int(0, pi);
        assert(y == 0);
    }
    if y == 0 {
        assert(0nat * zi * zi * zi == 0);
        lemma_mod_small_int(0, pi);
        assert(ay == 0);
    }
}

#[verifier::rlimit(15)]
proof fn lemma_jacobian_dbl_slope_part(
    x: nat,
    y: nat,
    z: nat,
    vm: nat,
    vz3: nat,
    ax: nat,
    ay: nat,
    lam: nat,
)
    requires
        x < spec_p256_p(),
        y < spec_p256_p(),
        z < spec_p256_p(),
        y != 0,
        z != 0,
        vm < spec_p256_p(),
        vz3 < spec_p256_p(),
        ax < spec_p256_p(),
        ay < spec_p256_p(),
        lam < spec_p256_p(),
        ((ax as int) * ((z * z) as int)) % (spec_p256_p() as int)
            == (x as int) % (spec_p256_p() as int),
        ((ay as int) * ((z * z * z) as int)) % (spec_p256_p() as int)
            == (y as int) % (spec_p256_p() as int),
        ((lam as int) * (vz3 as int)) % (spec_p256_p() as int) == (vm as int),
        (vm as int) % (spec_p256_p() as int)
            == (3 * (x as int) * (x as int)
                + ((spec_p256_p() as int) - 3) * (z as int) * (z as int) * (z as int) * (z as int))
                % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == (2 * (y as int) * (z as int)) % (spec_p256_p() as int),
    ensures
        ay != 0,
        (lam * ((2 * ay) % spec_p256_p())) % spec_p256_p()
            == (3 * ax * ax + ((spec_p256_p() - 3) as nat)) % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(y as int, pi);
    lemma_mod_small_int(z as int, pi);
    lemma_mod_small_int(vm as int, pi);
    lemma_mod_small_int(vz3 as int, pi);
    let z2 = z * z;
    let z3 = z2 * z;
    let z4 = z2 * z2;
    lemma_fp_nonzero_prod(z, z);
    lemma_fp_nonzero_prod(z2, z2);
    if ay == 0 {
        assert(0int * (z3 as int) == 0);
        lemma_mod_small_int(0, pi);
        assert((y as int) == 0);
    }

    let xi = x as int;
    let yi = y as int;
    let zi_v = z as int;
    let z2i = z2 as int;
    let z3i_v = z3 as int;
    let z4i = z4 as int;
    let axi = ax as int;
    let ayi = ay as int;
    let li = lam as int;
    let vmi = vm as int;
    let vz3i = vz3 as int;

    assert(z4i == z3i_v * zi_v) by (nonlinear_arith)
        requires
            z2i == zi_v * zi_v,
            z3i_v == z2i * zi_v,
            z4i == z2i * z2i,
    ;
    assert(z4i * (li * (2 * ayi)) == li * (2 * (ayi * z3i_v) * zi_v)) by (nonlinear_arith)
        requires
            z4i == z3i_v * zi_v,
    ;
    lemma_mod_mul_int(ayi * z3i_v, yi, 2 * zi_v, 2 * zi_v, pi);
    assert((ayi * z3i_v) * (2 * zi_v) == 2 * (ayi * z3i_v) * zi_v) by (nonlinear_arith);
    assert(yi * (2 * zi_v) == 2 * yi * zi_v) by (nonlinear_arith);
    lemma_mod_mul_int(li, li, 2 * (ayi * z3i_v) * zi_v, vz3i, pi);
    assert((z4i * (li * (2 * ayi))) % pi == vmi);

    let axz2 = axi * z2i;
    assert(z4i * (3 * axi * axi + (pi - 3)) == 3 * (axz2 * axz2) + (pi - 3) * z4i)
        by (nonlinear_arith)
        requires
            axz2 == axi * z2i,
            z4i == z2i * z2i,
    ;
    lemma_mod_mul_int(axz2, xi, axz2, xi, pi);
    lemma_mod_mul_int(3, 3, axz2 * axz2, xi * xi, pi);
    lemma_mod_add_int(3 * (axz2 * axz2), 3 * (xi * xi), (pi - 3) * z4i, (pi - 3) * z4i, pi);
    assert(3 * (xi * xi) == 3 * xi * xi) by (nonlinear_arith);
    assert(((pi - 3) * zi_v * zi_v * zi_v * zi_v) == (pi - 3) * z4i) by (nonlinear_arith)
        requires
            z2i == zi_v * zi_v,
            z4i == z2i * z2i,
    ;
    assert((z4i * (3 * axi * axi + (pi - 3))) % pi == vmi);
    lemma_fp_cancel_int(z4, li * (2 * ayi), 3 * axi * axi + (pi - 3));
    lemma_mod_idem_nat(2 * ay, p);
    lemma_mod_mul_nat(lam, lam, (2 * ay) % p, 2 * ay, p);
    assert(((lam * (2 * ay)) % p) as int == (li * (2 * ayi)) % pi);
    assert(((3 * ax * ax + ((p - 3) as nat)) % p) as int == (3 * axi * axi + (pi - 3)) % pi);
}

proof fn lemma_jacobian_dbl_x3_ring(
    p: nat,
    x: nat,
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    vz3: nat,
    ax: nat,
    lam: nat,
)
    requires
        p > 3,
        ax < p,
        ((ax as int) * ((z * z) as int)) % (p as int) == (x as int) % (p as int),
        ((lam as int) * (vz3 as int)) % (p as int) == (vm as int) % (p as int),
        (vs as int) % (p as int) == (4 * (x as int) * (y as int) * (y as int)) % (p as int),
        (vx3 as int) % (p as int)
            == ((vm as int) * (vm as int) - 2 * (vs as int)) % (p as int),
        (vz3 as int) % (p as int) == (2 * (y as int) * (z as int)) % (p as int),
    ensures
        (((vz3 * vz3) as int) * (((lam * lam + 2 * p - 2 * ax) as nat) as int)) % (p as int)
            == (vx3 as int) % (p as int),
        ((ax as int) * ((vz3 * vz3) as int)) % (p as int) == (vs as int) % (p as int),
        (((vz3 * vz3) as int) % (p as int))
            == (4 * ((y as int) * (y as int)) * ((z * z) as int)) % (p as int),
{
    let pi = p as int;
    let z2 = z * z;
    let vz3_sq = vz3 * vz3;
    let xi = x as int;
    let yi = y as int;
    let zi_v = z as int;
    let z2i = z2 as int;
    let axi = ax as int;
    let li = lam as int;
    let vmi = vm as int;
    let vsi = vs as int;
    let vz3i = vz3 as int;
    let vz3_sqi = vz3_sq as int;
    let axz2 = axi * z2i;

    assert(li * li >= 0) by (nonlinear_arith);
    let x3_rhs_nat: nat = (lam * lam + 2 * p - 2 * ax) as nat;
    assert((x3_rhs_nat as int) == (li * li - 2 * axi) + 2 * pi);
    lemma_mod_congruent_eq(li * li - 2 * axi, x3_rhs_nat as int, 2, pi);
    lemma_mod_mul_int(vz3_sqi, vz3_sqi, x3_rhs_nat as int, li * li - 2 * axi, pi);
    let lvz3 = li * vz3i;
    assert(vz3_sqi * (li * li - 2 * axi) == lvz3 * lvz3 - 2 * (axi * vz3_sqi))
        by (nonlinear_arith)
        requires
            lvz3 == li * vz3i,
            vz3_sqi == vz3i * vz3i,
    ;
    lemma_mod_mul_int(lvz3, vmi, lvz3, vmi, pi);
    lemma_mod_mul_int(vz3i, 2 * yi * zi_v, vz3i, 2 * yi * zi_v, pi);
    assert((2 * yi * zi_v) * (2 * yi * zi_v) == 4 * (yi * yi) * z2i) by (nonlinear_arith)
        requires
            z2i == zi_v * zi_v,
    ;
    lemma_mod_mul_int(axi, axi, vz3_sqi, 4 * (yi * yi) * z2i, pi);
    assert(axi * (4 * (yi * yi) * z2i) == axz2 * (4 * (yi * yi))) by (nonlinear_arith)
        requires
            axz2 == axi * z2i,
    ;
    lemma_mod_mul_int(axz2, xi, 4 * (yi * yi), 4 * (yi * yi), pi);
    assert(xi * (4 * (yi * yi)) == 4 * xi * yi * yi) by (nonlinear_arith);
    lemma_mod_mul_int(2, 2, axi * vz3_sqi, vsi, pi);
    lemma_mod_sub_int(lvz3 * lvz3, vmi * vmi, 2 * (axi * vz3_sqi), 2 * vsi, pi);
}

proof fn lemma_mul_comm_int(a: int, b: int)
    ensures
        a * b == b * a,
{
    assert(a * b == b * a) by (nonlinear_arith);
}

proof fn lemma_jacobian_dbl_x3_part(
    x: nat,
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    vz3: nat,
    ax: nat,
    ax3: nat,
    lam: nat,
)
    requires
        x < spec_p256_p(),
        y < spec_p256_p(),
        z < spec_p256_p(),
        vz3 != 0,
        vm < spec_p256_p(),
        vs < spec_p256_p(),
        vx3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        ax < spec_p256_p(),
        ax3 < spec_p256_p(),
        lam < spec_p256_p(),
        ((ax as int) * ((z * z) as int)) % (spec_p256_p() as int)
            == (x as int) % (spec_p256_p() as int),
        ((ax3 as int) * ((vz3 * vz3) as int)) % (spec_p256_p() as int)
            == (vx3 as int) % (spec_p256_p() as int),
        ((lam as int) * (vz3 as int)) % (spec_p256_p() as int) == (vm as int),
        (vs as int) % (spec_p256_p() as int)
            == (4 * (x as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vx3 as int) % (spec_p256_p() as int)
            == ((vm as int) * (vm as int) - 2 * (vs as int)) % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == (2 * (y as int) * (z as int)) % (spec_p256_p() as int),
    ensures
        ax3 == ((lam * lam + 2 * spec_p256_p() - 2 * ax) as nat) % spec_p256_p(),
        ((ax as int) * ((vz3 * vz3) as int)) % (spec_p256_p() as int) == (vs as int),
        (((vz3 * vz3) as int) % (spec_p256_p() as int))
            == (4 * ((y as int) * (y as int)) * ((z * z) as int)) % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(vm as int, pi);
    lemma_mod_small_int(vs as int, pi);
    lemma_mod_small_int(vz3 as int, pi);
    lemma_mod_small_int(ax3 as int, pi);
    lemma_fp_nonzero_prod(vz3, vz3);
    lemma_mul_assoc_nat(lam, 1, lam);
    let x3_rhs_nat: nat = (lam * lam + 2 * p - 2 * ax) as nat;
    lemma_jacobian_dbl_x3_ring(p, x, y, z, vm, vs, vx3, vz3, ax, lam);
    lemma_mul_comm_int((vz3 * vz3) as int, ax3 as int);
    lemma_fp_cancel_int(vz3 * vz3, ax3 as int, x3_rhs_nat as int);
    assert((x3_rhs_nat % p) as int == (x3_rhs_nat as int) % pi);
}

proof fn lemma_jacobian_dbl_y3_ring(
    p: nat,
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    veight_y4: nat,
    vy3: nat,
    vz3: nat,
    ax: nat,
    ay: nat,
    ax3: nat,
    lam: nat,
)
    requires
        p > 3,
        ax < p,
        ay < p,
        ax3 < p,
        ((ay as int) * ((z * z * z) as int)) % (p as int) == (y as int) % (p as int),
        ((ax3 as int) * ((vz3 * vz3) as int)) % (p as int) == (vx3 as int) % (p as int),
        ((lam as int) * (vz3 as int)) % (p as int) == (vm as int) % (p as int),
        ((ax as int) * ((vz3 * vz3) as int)) % (p as int) == (vs as int) % (p as int),
        (((vz3 * vz3) as int) % (p as int))
            == (4 * ((y as int) * (y as int)) * ((z * z) as int)) % (p as int),
        (veight_y4 as int) % (p as int)
            == (8 * (y as int) * (y as int) * (y as int) * (y as int)) % (p as int),
        (vy3 as int) % (p as int)
            == ((vm as int) * ((vs as int) - (vx3 as int)) - (veight_y4 as int)) % (p as int),
        (vz3 as int) % (p as int) == (2 * (y as int) * (z as int)) % (p as int),
    ensures
        (((vz3 * vz3 * vz3) as int)
            * (((lam * ((ax + p - ax3) as nat) + p - ay) as nat) as int))
            % (p as int)
            == (vy3 as int) % (p as int),
{
    let pi = p as int;
    let z2 = z * z;
    let z3 = z2 * z;
    let vz3_sq = vz3 * vz3;
    let vz3_cub = vz3_sq * vz3;

    let yi = y as int;
    let zi_v = z as int;
    let z2i = z2 as int;
    let z3i_v = z3 as int;
    let axi = ax as int;
    let ayi = ay as int;
    let li = lam as int;
    let vmi = vm as int;
    let vsi = vs as int;
    let vx3i = vx3 as int;
    let vz3i = vz3 as int;
    let vz3_sqi = vz3_sq as int;
    let vz3_cubi = vz3_cub as int;
    let ax3i = ax3 as int;
    let lvz3 = li * vz3i;

    let dx_ax: nat = (ax + p - ax3) as nat;
    assert(li * (dx_ax as int) >= 0) by (nonlinear_arith)
        requires
            li >= 0,
            (dx_ax as int) >= 0,
    ;
    let y3_rhs_nat: nat = (lam * dx_ax + p - ay) as nat;
    assert((y3_rhs_nat as int) == (li * (axi - ax3i) - ayi) + (li + 1) * pi)
        by (nonlinear_arith)
        requires
            (dx_ax as int) == (axi - ax3i) + pi,
            (y3_rhs_nat as int) == li * (dx_ax as int) + pi - ayi,
    ;
    lemma_mod_congruent_eq(li * (axi - ax3i) - ayi, y3_rhs_nat as int, li + 1, pi);
    lemma_mod_mul_int(vz3_cubi, vz3_cubi, y3_rhs_nat as int, li * (axi - ax3i) - ayi, pi);
    assert(
        vz3_cubi * (li * (axi - ax3i) - ayi)
            == lvz3 * (axi * vz3_sqi - ax3i * vz3_sqi) - ayi * vz3_cubi
    ) by (nonlinear_arith)
        requires
            lvz3 == li * vz3i,
            vz3_cubi == vz3_sqi * vz3i,
    ;
    lemma_mod_sub_int(axi * vz3_sqi, vsi, ax3i * vz3_sqi, vx3i, pi);
    lemma_mod_mul_int(lvz3, vmi, axi * vz3_sqi - ax3i * vz3_sqi, vsi - vx3i, pi);
    lemma_mod_mul_int(vz3_sqi, 4 * (yi * yi) * z2i, vz3i, 2 * yi * zi_v, pi);
    assert((4 * (yi * yi) * z2i) * (2 * yi * zi_v) == 8 * (yi * yi * yi) * z3i_v)
        by (nonlinear_arith)
        requires
            z3i_v == z2i * zi_v,
    ;
    lemma_mod_mul_int(ayi, ayi, vz3_cubi, 8 * (yi * yi * yi) * z3i_v, pi);
    assert(ayi * (8 * (yi * yi * yi) * z3i_v) == (ayi * z3i_v) * (8 * (yi * yi * yi)))
        by (nonlinear_arith);
    lemma_mod_mul_int(ayi * z3i_v, yi, 8 * (yi * yi * yi), 8 * (yi * yi * yi), pi);
    assert(yi * (8 * (yi * yi * yi)) == 8 * yi * yi * yi * yi) by (nonlinear_arith);
    lemma_mod_sub_int(
        lvz3 * (axi * vz3_sqi - ax3i * vz3_sqi),
        vmi * (vsi - vx3i),
        ayi * vz3_cubi,
        veight_y4 as int,
        pi,
    );
}

proof fn lemma_jacobian_dbl_y3_part(
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    veight_y4: nat,
    vy3: nat,
    vz3: nat,
    ax: nat,
    ay: nat,
    ax3: nat,
    ay3: nat,
    lam: nat,
)
    requires
        y < spec_p256_p(),
        z < spec_p256_p(),
        vz3 != 0,
        vm < spec_p256_p(),
        vs < spec_p256_p(),
        vx3 < spec_p256_p(),
        veight_y4 < spec_p256_p(),
        vy3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        ax < spec_p256_p(),
        ay < spec_p256_p(),
        ax3 < spec_p256_p(),
        ay3 < spec_p256_p(),
        lam < spec_p256_p(),
        ((ay as int) * ((z * z * z) as int)) % (spec_p256_p() as int)
            == (y as int) % (spec_p256_p() as int),
        ((ax3 as int) * ((vz3 * vz3) as int)) % (spec_p256_p() as int)
            == (vx3 as int) % (spec_p256_p() as int),
        ((ay3 as int) * ((vz3 * vz3 * vz3) as int)) % (spec_p256_p() as int)
            == (vy3 as int) % (spec_p256_p() as int),
        ((lam as int) * (vz3 as int)) % (spec_p256_p() as int) == (vm as int),
        ((ax as int) * ((vz3 * vz3) as int)) % (spec_p256_p() as int) == (vs as int),
        (((vz3 * vz3) as int) % (spec_p256_p() as int))
            == (4 * ((y as int) * (y as int)) * ((z * z) as int)) % (spec_p256_p() as int),
        (veight_y4 as int) % (spec_p256_p() as int)
            == (8 * (y as int) * (y as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int)
            == ((vm as int) * ((vs as int) - (vx3 as int)) - (veight_y4 as int))
                % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == (2 * (y as int) * (z as int)) % (spec_p256_p() as int),
    ensures
        ay3 == ((lam * ((ax + spec_p256_p() - ax3) as nat) + spec_p256_p() - ay) as nat)
            % spec_p256_p(),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(vm as int, pi);
    lemma_mod_small_int(vs as int, pi);
    lemma_mod_small_int(vz3 as int, pi);
    lemma_mod_small_int(ay3 as int, pi);
    lemma_fp_nonzero_prod(vz3, vz3);
    lemma_fp_nonzero_prod(vz3 * vz3, vz3);
    let dx_ax: nat = (ax + p - ax3) as nat;
    lemma_mul_assoc_nat(lam, 1, dx_ax);
    let y3_rhs_nat: nat = (lam * dx_ax + p - ay) as nat;
    lemma_jacobian_dbl_y3_ring(p, y, z, vm, vs, vx3, veight_y4, vy3, vz3, ax, ay, ax3, lam);
    lemma_mul_comm_int((vz3 * vz3 * vz3) as int, ay3 as int);
    lemma_fp_cancel_int(vz3 * vz3 * vz3, ay3 as int, y3_rhs_nat as int);
    assert((y3_rhs_nat % p) as int == (y3_rhs_nat as int) % pi);
}

#[verifier::rlimit(10)]
proof fn lemma_jacobian_double_generic_core(
    x: nat,
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    veight_y4: nat,
    vy3: nat,
    vz3: nat,
    ax: nat,
    ay: nat,
    ax3: nat,
    ay3: nat,
    lam: nat,
)
    requires
        spec_jac_vals_on_p256(x, y, z),
        y != 0,
        z != 0,
        vz3 != 0,
        vm < spec_p256_p(),
        vs < spec_p256_p(),
        vx3 < spec_p256_p(),
        veight_y4 < spec_p256_p(),
        vy3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        ax < spec_p256_p(),
        ay < spec_p256_p(),
        ax3 < spec_p256_p(),
        ay3 < spec_p256_p(),
        lam < spec_p256_p(),
        ((ax as int) * ((z * z) as int)) % (spec_p256_p() as int)
            == (x as int) % (spec_p256_p() as int),
        ((ay as int) * ((z * z * z) as int)) % (spec_p256_p() as int)
            == (y as int) % (spec_p256_p() as int),
        ((ax3 as int) * ((vz3 * vz3) as int)) % (spec_p256_p() as int)
            == (vx3 as int) % (spec_p256_p() as int),
        ((ay3 as int) * ((vz3 * vz3 * vz3) as int)) % (spec_p256_p() as int)
            == (vy3 as int) % (spec_p256_p() as int),
        ((lam as int) * (vz3 as int)) % (spec_p256_p() as int) == (vm as int),
        (vm as int) % (spec_p256_p() as int)
            == (3 * (x as int) * (x as int)
                + ((spec_p256_p() as int) - 3) * (z as int) * (z as int) * (z as int) * (z as int))
                % (spec_p256_p() as int),
        (vs as int) % (spec_p256_p() as int)
            == (4 * (x as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vx3 as int) % (spec_p256_p() as int)
            == ((vm as int) * (vm as int) - 2 * (vs as int)) % (spec_p256_p() as int),
        (veight_y4 as int) % (spec_p256_p() as int)
            == (8 * (y as int) * (y as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int)
            == ((vm as int) * ((vs as int) - (vx3 as int)) - (veight_y4 as int))
                % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == (2 * (y as int) * (z as int)) % (spec_p256_p() as int),
    ensures
        spec_p256_add_affine(
            P256Affine::Finite { x: ax, y: ay },
            P256Affine::Finite { x: ax, y: ay },
        ) == (P256Affine::Finite { x: ax3, y: ay3 }),
{
    lemma_jacobian_dbl_slope_part(x, y, z, vm, vz3, ax, ay, lam);
    lemma_jacobian_dbl_x3_part(x, y, z, vm, vs, vx3, vz3, ax, ax3, lam);
    lemma_jacobian_dbl_y3_part(y, z, vm, vs, vx3, veight_y4, vy3, vz3, ax, ay, ax3, ay3, lam);
    lemma_certify_p256_dbl_with_slope(ax, ay, lam, ax3, ay3);
}

#[verifier::rlimit(25)]
pub(crate) proof fn lemma_jacobian_double_generic(
    x: nat,
    y: nat,
    z: nat,
    vm: nat,
    vs: nat,
    vx3: nat,
    veight_y4: nat,
    vy3: nat,
    vz3: nat,
)
    requires
        spec_jac_vals_on_p256(x, y, z),
        y != 0,
        z != 0,
        vm < spec_p256_p(),
        vs < spec_p256_p(),
        vx3 < spec_p256_p(),
        veight_y4 < spec_p256_p(),
        vy3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        (vm as int) % (spec_p256_p() as int)
            == (3 * (x as int) * (x as int)
                + ((spec_p256_p() as int) - 3) * (z as int) * (z as int) * (z as int) * (z as int))
                % (spec_p256_p() as int),
        (vs as int) % (spec_p256_p() as int)
            == (4 * (x as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vx3 as int) % (spec_p256_p() as int)
            == ((vm as int) * (vm as int) - 2 * (vs as int)) % (spec_p256_p() as int),
        (veight_y4 as int) % (spec_p256_p() as int)
            == (8 * (y as int) * (y as int) * (y as int) * (y as int)) % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int)
            == ((vm as int) * ((vs as int) - (vx3 as int)) - (veight_y4 as int))
                % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == (2 * (y as int) * (z as int)) % (spec_p256_p() as int),
    ensures
        vz3 != 0,
        spec_jac_vals_on_p256(vx3, vy3, vz3),
        spec_jac_vals_to_affine(vx3, vy3, vz3)
            == spec_p256_add_affine(
                spec_jac_vals_to_affine(x, y, z),
                spec_jac_vals_to_affine(x, y, z),
            ),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(1, pi);
    lemma_mod_small_int(2, pi);
    lemma_mod_small_int(y as int, pi);
    lemma_mod_small_int(z as int, pi);
    lemma_mod_small_int(vm as int, pi);
    lemma_mod_small_int(vz3 as int, pi);

    lemma_fp_nonzero_prod(2, y);
    lemma_fp_nonzero_prod(2 * y, z);
    assert(((2 * y * z) % p) as int == (2 * (y as int) * (z as int)) % pi);
    assert(vz3 != 0);

    lemma_jac_affine_clear_z(x, y, z);
    lemma_jac_affine_clear_z(vx3, vy3, vz3);
    lemma_jac_vals_on_curve_iff_affine(x, y, z);

    let zi = spec_fp_inv(z);
    let ax = (x * zi * zi) % p;
    let ay = (y * zi * zi * zi) % p;
    let z3i = spec_fp_inv(vz3);
    let ax3 = (vx3 * z3i * z3i) % p;
    let ay3 = (vy3 * z3i * z3i * z3i) % p;
    let lam = (vm * z3i) % p;

    lemma_fp_inv_props(vz3);
    lemma_mod_idem_nat(vm * z3i, p);
    lemma_mod_mul_nat(lam, vm * z3i, vz3, vz3, p);
    lemma_mul_assoc_nat(vm, z3i, vz3);
    lemma_mul_comm_nat(z3i, vz3);
    lemma_mod_mul_nat(vm, vm, vz3 * z3i, 1, p);
    assert(vm * 1 == vm);
    assert(((lam * vz3) % p) as int == ((lam as int) * (vz3 as int)) % pi);

    lemma_jacobian_double_generic_core(
        x, y, z, vm, vs, vx3, veight_y4, vy3, vz3, ax, ay, ax3, ay3, lam,
    );
    lemma_p256_add_affine_preserves_wf(
        spec_jac_vals_to_affine(x, y, z),
        spec_jac_vals_to_affine(x, y, z),
    );
    lemma_jac_vals_on_curve_iff_affine(vx3, vy3, vz3);
}

proof fn lemma_jacobian_double_wire_ring(
    p: nat,
    x: nat,
    y: nat,
    z: nat,
    vz2: nat,
    vxmz2: nat,
    vxpz2: nat,
    vm1: nat,
    vm2: nat,
    vm: nat,
    vy2: nat,
    vxy2: nat,
    vtxy2: nat,
    vs: nat,
    vmsq: nat,
    vts: nat,
    vx3: nat,
    vy4: nat,
    vty4: nat,
    vfy4: nat,
    vey4: nat,
    vsmx3: nat,
    vmsx3: nat,
    vy3: nat,
    vyz: nat,
    vz3: nat,
)
    requires
        p > 3,
        (vz2 as int) % (p as int) == ((z as int) * (z as int)) % (p as int),
        (vxmz2 as int) % (p as int) == ((x as int) - (vz2 as int)) % (p as int),
        (vxpz2 as int) % (p as int) == ((x as int) + (vz2 as int)) % (p as int),
        (vm1 as int) % (p as int) == ((vxmz2 as int) * (vxpz2 as int)) % (p as int),
        (vm2 as int) % (p as int) == ((vm1 as int) + (vm1 as int)) % (p as int),
        (vm as int) % (p as int) == ((vm2 as int) + (vm1 as int)) % (p as int),
        (vy2 as int) % (p as int) == ((y as int) * (y as int)) % (p as int),
        (vxy2 as int) % (p as int) == ((x as int) * (vy2 as int)) % (p as int),
        (vtxy2 as int) % (p as int) == ((vxy2 as int) + (vxy2 as int)) % (p as int),
        (vs as int) % (p as int) == ((vtxy2 as int) + (vtxy2 as int)) % (p as int),
        (vmsq as int) % (p as int) == ((vm as int) * (vm as int)) % (p as int),
        (vts as int) % (p as int) == ((vs as int) + (vs as int)) % (p as int),
        (vx3 as int) % (p as int) == ((vmsq as int) - (vts as int)) % (p as int),
        (vy4 as int) % (p as int) == ((vy2 as int) * (vy2 as int)) % (p as int),
        (vty4 as int) % (p as int) == ((vy4 as int) + (vy4 as int)) % (p as int),
        (vfy4 as int) % (p as int) == ((vty4 as int) + (vty4 as int)) % (p as int),
        (vey4 as int) % (p as int) == ((vfy4 as int) + (vfy4 as int)) % (p as int),
        (vsmx3 as int) % (p as int) == ((vs as int) - (vx3 as int)) % (p as int),
        (vmsx3 as int) % (p as int) == ((vm as int) * (vsmx3 as int)) % (p as int),
        (vy3 as int) % (p as int) == ((vmsx3 as int) - (vey4 as int)) % (p as int),
        (vyz as int) % (p as int) == ((y as int) * (z as int)) % (p as int),
        (vz3 as int) % (p as int) == ((vyz as int) + (vyz as int)) % (p as int),
    ensures
        (vm as int) % (p as int)
            == (3 * (x as int) * (x as int)
                + ((p as int) - 3) * (z as int) * (z as int) * (z as int) * (z as int))
                % (p as int),
        (vs as int) % (p as int) == (4 * (x as int) * (y as int) * (y as int)) % (p as int),
        (vx3 as int) % (p as int)
            == ((vm as int) * (vm as int) - 2 * (vs as int)) % (p as int),
        (vey4 as int) % (p as int)
            == (8 * (y as int) * (y as int) * (y as int) * (y as int)) % (p as int),
        (vy3 as int) % (p as int)
            == ((vm as int) * ((vs as int) - (vx3 as int)) - (vey4 as int)) % (p as int),
        (vz3 as int) % (p as int) == (2 * (y as int) * (z as int)) % (p as int),
{
    let pi = p as int;
    let xi = x as int;
    let yi = y as int;
    let zi_v = z as int;
    lemma_mod_sub_int(xi, xi, vz2 as int, zi_v * zi_v, pi);
    lemma_mod_add_int(xi, xi, vz2 as int, zi_v * zi_v, pi);
    lemma_mod_mul_int(vxmz2 as int, xi - zi_v * zi_v, vxpz2 as int, xi + zi_v * zi_v, pi);
    assert((xi - zi_v * zi_v) * (xi + zi_v * zi_v) == xi * xi - zi_v * zi_v * zi_v * zi_v)
        by (nonlinear_arith);
    lemma_mod_add_int(vm2 as int, 2 * (vm1 as int), vm1 as int, vm1 as int, pi);
    lemma_mod_mul_int(3, 3, vm1 as int, xi * xi - zi_v * zi_v * zi_v * zi_v, pi);
    let z4_i = zi_v * zi_v * zi_v * zi_v;
    assert(3 * (xi * xi - z4_i) + pi * z4_i == 3 * xi * xi + (pi - 3) * zi_v * zi_v * zi_v * zi_v)
        by (nonlinear_arith)
        requires
            z4_i == zi_v * zi_v * zi_v * zi_v,
    ;
    lemma_mod_congruent_eq(
        3 * (xi * xi - z4_i),
        3 * xi * xi + (pi - 3) * zi_v * zi_v * zi_v * zi_v,
        z4_i,
        pi,
    );

    lemma_mod_mul_int(xi, xi, vy2 as int, yi * yi, pi);
    lemma_mod_add_int(vtxy2 as int, 2 * (vxy2 as int), vtxy2 as int, 2 * (vxy2 as int), pi);
    lemma_mod_mul_int(4, 4, vxy2 as int, xi * (yi * yi), pi);
    assert(4 * (xi * (yi * yi)) == 4 * xi * yi * yi) by (nonlinear_arith);

    lemma_mod_sub_int(vmsq as int, (vm as int) * (vm as int), vts as int, 2 * (vs as int), pi);

    lemma_mod_mul_int(vy2 as int, yi * yi, vy2 as int, yi * yi, pi);
    lemma_mod_add_int(vty4 as int, 2 * (vy4 as int), vty4 as int, 2 * (vy4 as int), pi);
    lemma_mod_add_int(vfy4 as int, 4 * (vy4 as int), vfy4 as int, 4 * (vy4 as int), pi);
    lemma_mod_mul_int(8, 8, vy4 as int, (yi * yi) * (yi * yi), pi);
    assert(8 * ((yi * yi) * (yi * yi)) == 8 * yi * yi * yi * yi) by (nonlinear_arith);

    lemma_mod_mul_int(vm as int, vm as int, vsmx3 as int, (vs as int) - (vx3 as int), pi);
    lemma_mod_sub_int(
        vmsx3 as int,
        (vm as int) * ((vs as int) - (vx3 as int)),
        vey4 as int,
        vey4 as int,
        pi,
    );

    lemma_mod_mul_int(2, 2, vyz as int, yi * zi_v, pi);
    assert(2 * (yi * zi_v) == 2 * yi * zi_v) by (nonlinear_arith);
}

proof fn lemma_jacobian_double_wire(
    x: nat,
    y: nat,
    z: nat,
    vz2: nat,
    vxmz2: nat,
    vxpz2: nat,
    vm1: nat,
    vm2: nat,
    vm: nat,
    vy2: nat,
    vxy2: nat,
    vtxy2: nat,
    vs: nat,
    vmsq: nat,
    vts: nat,
    vx3: nat,
    vy4: nat,
    vty4: nat,
    vfy4: nat,
    vey4: nat,
    vsmx3: nat,
    vmsx3: nat,
    vy3: nat,
    vyz: nat,
    vz3: nat,
)
    requires
        spec_jac_vals_on_p256(x, y, z),
        y != 0,
        z != 0,
        vm < spec_p256_p(),
        vs < spec_p256_p(),
        vx3 < spec_p256_p(),
        vey4 < spec_p256_p(),
        vy3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        (vz2 as int) % (spec_p256_p() as int) == ((z as int) * (z as int)) % (spec_p256_p() as int),
        (vxmz2 as int) % (spec_p256_p() as int) == ((x as int) - (vz2 as int)) % (spec_p256_p() as int),
        (vxpz2 as int) % (spec_p256_p() as int) == ((x as int) + (vz2 as int)) % (spec_p256_p() as int),
        (vm1 as int) % (spec_p256_p() as int) == ((vxmz2 as int) * (vxpz2 as int)) % (spec_p256_p() as int),
        (vm2 as int) % (spec_p256_p() as int) == ((vm1 as int) + (vm1 as int)) % (spec_p256_p() as int),
        (vm as int) % (spec_p256_p() as int) == ((vm2 as int) + (vm1 as int)) % (spec_p256_p() as int),
        (vy2 as int) % (spec_p256_p() as int) == ((y as int) * (y as int)) % (spec_p256_p() as int),
        (vxy2 as int) % (spec_p256_p() as int) == ((x as int) * (vy2 as int)) % (spec_p256_p() as int),
        (vtxy2 as int) % (spec_p256_p() as int) == ((vxy2 as int) + (vxy2 as int)) % (spec_p256_p() as int),
        (vs as int) % (spec_p256_p() as int) == ((vtxy2 as int) + (vtxy2 as int)) % (spec_p256_p() as int),
        (vmsq as int) % (spec_p256_p() as int) == ((vm as int) * (vm as int)) % (spec_p256_p() as int),
        (vts as int) % (spec_p256_p() as int) == ((vs as int) + (vs as int)) % (spec_p256_p() as int),
        (vx3 as int) % (spec_p256_p() as int) == ((vmsq as int) - (vts as int)) % (spec_p256_p() as int),
        (vy4 as int) % (spec_p256_p() as int) == ((vy2 as int) * (vy2 as int)) % (spec_p256_p() as int),
        (vty4 as int) % (spec_p256_p() as int) == ((vy4 as int) + (vy4 as int)) % (spec_p256_p() as int),
        (vfy4 as int) % (spec_p256_p() as int) == ((vty4 as int) + (vty4 as int)) % (spec_p256_p() as int),
        (vey4 as int) % (spec_p256_p() as int) == ((vfy4 as int) + (vfy4 as int)) % (spec_p256_p() as int),
        (vsmx3 as int) % (spec_p256_p() as int) == ((vs as int) - (vx3 as int)) % (spec_p256_p() as int),
        (vmsx3 as int) % (spec_p256_p() as int) == ((vm as int) * (vsmx3 as int)) % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int) == ((vmsx3 as int) - (vey4 as int)) % (spec_p256_p() as int),
        (vyz as int) % (spec_p256_p() as int) == ((y as int) * (z as int)) % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int) == ((vyz as int) + (vyz as int)) % (spec_p256_p() as int),
    ensures
        spec_jac_vals_on_p256(vx3, vy3, vz3),
        spec_jac_vals_to_affine(vx3, vy3, vz3)
            == spec_p256_add_affine(
                spec_jac_vals_to_affine(x, y, z),
                spec_jac_vals_to_affine(x, y, z),
            ),
{
    lemma_p256_constants64_facts();
    lemma_jacobian_double_wire_ring(
        spec_p256_p(),
        x,
        y,
        z,
        vz2,
        vxmz2,
        vxpz2,
        vm1,
        vm2,
        vm,
        vy2,
        vxy2,
        vtxy2,
        vs,
        vmsq,
        vts,
        vx3,
        vy4,
        vty4,
        vfy4,
        vey4,
        vsmx3,
        vmsx3,
        vy3,
        vyz,
        vz3,
    );
    lemma_jacobian_double_generic(x, y, z, vm, vs, vx3, vey4, vy3, vz3);
}

/// Constant-time 4x64-bit Jacobian point doubling in Montgomery coordinates `(X*R, Y*R, Z*R)` mod `p`
/// (`4M + 4S = 8` 4-limb Montgomery multiplications exploiting `a = -3`).
#[verifier::rlimit(25)]
#[inline(never)]
/// @ct_contract(id = P256PointDoubleMont64, pub_alt(pt), pub_alt_m2_pub, secret(pt), exit_pub(sret), nonvol = m3_secret_param)
pub fn point_double_mont64(pt: &P256Point64) -> (out: P256Point64)
    ensures
        spec_jacobian64_wf(&out),
        spec_on_p256_mont64(pt) ==> (
            spec_on_p256_mont64(&out)
            && spec_mont64_to_affine(&out)
                == spec_p256_add_affine(spec_mont64_to_affine(pt), spec_mont64_to_affine(pt))
        ),
{
    let p64 = p256_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&pt.x);
        lemma_u64x4_val_bound(&pt.y);
        lemma_u64x4_val_bound(&pt.z);
    }
    let x_in = u64x4_reduce_once(&pt.x, &p64);
    let y_in = u64x4_reduce_once(&pt.y, &p64);
    let z_in = u64x4_reduce_once(&pt.z, &p64);

    let z2 = p256_fp_mont_mul64(&z_in, &z_in);
    let x_minus_z2 = u64x4_sub_mod(&x_in, &z2, &p64);
    let x_plus_z2 = u64x4_add_mod(&x_in, &z2, &p64);
    let m1 = p256_fp_mont_mul64(&x_minus_z2, &x_plus_z2);
    let m2 = u64x4_add_mod(&m1, &m1, &p64);
    let m = u64x4_add_mod(&m2, &m1, &p64);

    let y2 = p256_fp_mont_mul64(&y_in, &y_in);
    let xy2 = p256_fp_mont_mul64(&x_in, &y2);
    let two_xy2 = u64x4_add_mod(&xy2, &xy2, &p64);
    let s = u64x4_add_mod(&two_xy2, &two_xy2, &p64);

    let m_sq = p256_fp_mont_mul64(&m, &m);
    let two_s = u64x4_add_mod(&s, &s, &p64);
    let x3 = u64x4_sub_mod(&m_sq, &two_s, &p64);

    let y4 = p256_fp_mont_mul64(&y2, &y2);
    let two_y4 = u64x4_add_mod(&y4, &y4, &p64);
    let four_y4 = u64x4_add_mod(&two_y4, &two_y4, &p64);
    let eight_y4 = u64x4_add_mod(&four_y4, &four_y4, &p64);

    let s_minus_x3 = u64x4_sub_mod(&s, &x3, &p64);
    let m_s_x3 = p256_fp_mont_mul64(&m, &s_minus_x3);
    let y3 = u64x4_sub_mod(&m_s_x3, &eight_y4, &p64);

    let yz = p256_fp_mont_mul64(&y_in, &z_in);
    let z3 = u64x4_add_mod(&yz, &yz, &p64);

    let raw = P256Point64 { x: x3, y: y3, z: z3 };
    let inf = point_infinity_mont64();
    let z_zero = u64x4_is_zero_ct(&z_in);
    let y_zero = u64x4_is_zero_ct(&y_in);
    let is_inf: u64 = z_zero | y_zero;
    assert(
        is_inf <= 1u64
        && ((is_inf == 1u64) <==> (z_zero == 1u64 || y_zero == 1u64))
    ) by (bit_vector)
        requires
            z_zero <= 1u64,
            y_zero <= 1u64,
            is_inf == (z_zero | y_zero),
    ;
    let out = point64_cmov(&raw, &inf, is_inf);
    proof {
        if spec_on_p256_mont64(pt) {
            let p = spec_p256_p();
            let pi = p as int;
            let (x, y, z) = spec_mont64_to_jac_vals(pt);
            lemma_fp_from_mont_reduce(spec_u64x4_val(&pt.x));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&pt.y));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&pt.z));
            lemma_fp_mont_hom_eq(spec_u64x4_val(&z_in), 0);
            lemma_fp_mont_hom_eq(spec_u64x4_val(&y_in), 0);
            if z == 0 {
                assert(z_zero == 1u64 && is_inf == 1u64);
            } else if y == 0 {
                assert(y_zero == 1u64 && is_inf == 1u64);
                let zi = spec_fp_inv(z);
                assert(0nat * zi * zi * zi == 0);
                lemma_mod_small_int(0, pi);
                assert((0nat + 0nat) % p == 0);
            } else {
                assert(z_zero == 0u64 && y_zero == 0u64 && is_inf == 0u64);
                lemma_fp_mont_hom_mul(spec_u64x4_val(&z_in), spec_u64x4_val(&z_in), spec_u64x4_val(&z2));
                lemma_fp_mont_hom_sub(spec_u64x4_val(&x_in), spec_u64x4_val(&z2), spec_u64x4_val(&x_minus_z2));
                lemma_fp_mont_hom_add(spec_u64x4_val(&x_in), spec_u64x4_val(&z2));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&x_minus_z2), spec_u64x4_val(&x_plus_z2), spec_u64x4_val(&m1));
                lemma_fp_mont_hom_add(spec_u64x4_val(&m1), spec_u64x4_val(&m1));
                lemma_fp_mont_hom_add(spec_u64x4_val(&m2), spec_u64x4_val(&m1));

                lemma_fp_mont_hom_mul(spec_u64x4_val(&y_in), spec_u64x4_val(&y_in), spec_u64x4_val(&y2));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&x_in), spec_u64x4_val(&y2), spec_u64x4_val(&xy2));
                lemma_fp_mont_hom_add(spec_u64x4_val(&xy2), spec_u64x4_val(&xy2));
                lemma_fp_mont_hom_add(spec_u64x4_val(&two_xy2), spec_u64x4_val(&two_xy2));

                lemma_fp_mont_hom_mul(spec_u64x4_val(&m), spec_u64x4_val(&m), spec_u64x4_val(&m_sq));
                lemma_fp_mont_hom_add(spec_u64x4_val(&s), spec_u64x4_val(&s));
                lemma_fp_mont_hom_sub(spec_u64x4_val(&m_sq), spec_u64x4_val(&two_s), spec_u64x4_val(&x3));

                lemma_fp_mont_hom_mul(spec_u64x4_val(&y2), spec_u64x4_val(&y2), spec_u64x4_val(&y4));
                lemma_fp_mont_hom_add(spec_u64x4_val(&y4), spec_u64x4_val(&y4));
                lemma_fp_mont_hom_add(spec_u64x4_val(&two_y4), spec_u64x4_val(&two_y4));
                lemma_fp_mont_hom_add(spec_u64x4_val(&four_y4), spec_u64x4_val(&four_y4));

                lemma_fp_mont_hom_sub(spec_u64x4_val(&s), spec_u64x4_val(&x3), spec_u64x4_val(&s_minus_x3));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&m), spec_u64x4_val(&s_minus_x3), spec_u64x4_val(&m_s_x3));
                lemma_fp_mont_hom_sub(spec_u64x4_val(&m_s_x3), spec_u64x4_val(&eight_y4), spec_u64x4_val(&y3));

                lemma_fp_mont_hom_mul(spec_u64x4_val(&y_in), spec_u64x4_val(&z_in), spec_u64x4_val(&yz));
                lemma_fp_mont_hom_add(spec_u64x4_val(&yz), spec_u64x4_val(&yz));

                lemma_jacobian_double_wire(
                    x,
                    y,
                    z,
                    spec_fp_from_mont(spec_u64x4_val(&z2)),
                    spec_fp_from_mont(spec_u64x4_val(&x_minus_z2)),
                    spec_fp_from_mont(spec_u64x4_val(&x_plus_z2)),
                    spec_fp_from_mont(spec_u64x4_val(&m1)),
                    spec_fp_from_mont(spec_u64x4_val(&m2)),
                    spec_fp_from_mont(spec_u64x4_val(&m)),
                    spec_fp_from_mont(spec_u64x4_val(&y2)),
                    spec_fp_from_mont(spec_u64x4_val(&xy2)),
                    spec_fp_from_mont(spec_u64x4_val(&two_xy2)),
                    spec_fp_from_mont(spec_u64x4_val(&s)),
                    spec_fp_from_mont(spec_u64x4_val(&m_sq)),
                    spec_fp_from_mont(spec_u64x4_val(&two_s)),
                    spec_fp_from_mont(spec_u64x4_val(&x3)),
                    spec_fp_from_mont(spec_u64x4_val(&y4)),
                    spec_fp_from_mont(spec_u64x4_val(&two_y4)),
                    spec_fp_from_mont(spec_u64x4_val(&four_y4)),
                    spec_fp_from_mont(spec_u64x4_val(&eight_y4)),
                    spec_fp_from_mont(spec_u64x4_val(&s_minus_x3)),
                    spec_fp_from_mont(spec_u64x4_val(&m_s_x3)),
                    spec_fp_from_mont(spec_u64x4_val(&y3)),
                    spec_fp_from_mont(spec_u64x4_val(&yz)),
                    spec_fp_from_mont(spec_u64x4_val(&z3)),
                );
            }
        }
    }
    out
}

#[verifier::rlimit(25)]
pub(crate) proof fn lemma_jacobian_add_u_s_iff(
    x1: nat,
    y1: nat,
    z1: nat,
    x2: nat,
    y2: nat,
    z2: nat,
    vu1: nat,
    vu2: nat,
    vs1: nat,
    vs2: nat,
)
    requires
        spec_jac_vals_on_p256(x1, y1, z1),
        spec_jac_vals_on_p256(x2, y2, z2),
        z1 != 0,
        z2 != 0,
        vu1 < spec_p256_p(),
        vu2 < spec_p256_p(),
        vs1 < spec_p256_p(),
        vs2 < spec_p256_p(),
        vu1 == (x1 * ((z2 * z2) % spec_p256_p())) % spec_p256_p(),
        vu2 == (x2 * ((z1 * z1) % spec_p256_p())) % spec_p256_p(),
        vs1 == (y1 * ((z2 * ((z2 * z2) % spec_p256_p())) % spec_p256_p())) % spec_p256_p(),
        vs2 == (y2 * ((z1 * ((z1 * z1) % spec_p256_p())) % spec_p256_p())) % spec_p256_p(),
    ensures
        ({
            let p = spec_p256_p();
            let z1i = spec_fp_inv(z1);
            let z2i = spec_fp_inv(z2);
            let ax1 = (x1 * z1i * z1i) % p;
            let ay1 = (y1 * z1i * z1i * z1i) % p;
            let ax2 = (x2 * z2i * z2i) % p;
            let ay2 = (y2 * z2i * z2i * z2i) % p;
            let w = (z1 * z2) % p;
            w != 0
            && (ax1 * w * w) % p == vu1
            && (ax2 * w * w) % p == vu2
            && (ay1 * w * w * w) % p == vs1
            && (ay2 * w * w * w) % p == vs2
            && ((vu1 == vu2) <==> (ax1 == ax2))
            && ((vs1 == vs2) <==> (ay1 == ay2))
            && (vu1 == vu2 && vs1 != vs2
                ==> spec_p256_add_affine(
                    spec_jac_vals_to_affine(x1, y1, z1),
                    spec_jac_vals_to_affine(x2, y2, z2),
                ) == P256Affine::Infinity)
            && (vu1 == vu2 && vs1 == vs2
                ==> spec_p256_add_affine(
                    spec_jac_vals_to_affine(x1, y1, z1),
                    spec_jac_vals_to_affine(x2, y2, z2),
                ) == spec_p256_add_affine(
                    spec_jac_vals_to_affine(x1, y1, z1),
                    spec_jac_vals_to_affine(x1, y1, z1),
                ))
        }),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(1, pi);
    lemma_mod_small_int(x1 as int, pi);
    lemma_mod_small_int(y1 as int, pi);
    lemma_mod_small_int(z1 as int, pi);
    lemma_mod_small_int(x2 as int, pi);
    lemma_mod_small_int(y2 as int, pi);
    lemma_mod_small_int(z2 as int, pi);
    lemma_jac_vals_on_curve_iff_affine(x1, y1, z1);
    lemma_jac_vals_on_curve_iff_affine(x2, y2, z2);

    let z1i = spec_fp_inv(z1);
    let z2i = spec_fp_inv(z2);
    lemma_fp_inv_props(z1);
    lemma_fp_inv_props(z2);
    let ax1 = (x1 * z1i * z1i) % p;
    let ay1 = (y1 * z1i * z1i * z1i) % p;
    let ax2 = (x2 * z2i * z2i) % p;
    let ay2 = (y2 * z2i * z2i * z2i) % p;
    lemma_mod_idem_nat(x1 * z1i * z1i, p);
    lemma_mod_idem_nat(y1 * z1i * z1i * z1i, p);
    lemma_mod_idem_nat(x2 * z2i * z2i, p);
    lemma_mod_idem_nat(y2 * z2i * z2i * z2i, p);

    let w = (z1 * z2) % p;
    lemma_fp_nonzero_prod(z1, z2);
    assert(w != 0);
    lemma_mod_idem_nat(z1 * z2, p);
    let w2 = w * w;
    let w3 = w2 * w;
    lemma_fp_nonzero_prod(w, w);
    lemma_fp_nonzero_prod(w2, w);

    lemma_mod_idem_nat(z1 * z1, p);
    lemma_mod_idem_nat(z2 * z2, p);
    lemma_mod_mul_nat(x1, x1, (z2 * z2) % p, z2 * z2, p);
    lemma_mod_mul_nat(x2, x2, (z1 * z1) % p, z1 * z1, p);
    lemma_mod_mul_nat(z2, z2, (z2 * z2) % p, z2 * z2, p);
    lemma_mod_idem_nat(z2 * ((z2 * z2) % p), p);
    lemma_mod_mul_nat(y1, y1, (z2 * ((z2 * z2) % p)) % p, z2 * (z2 * z2), p);
    lemma_mod_mul_nat(z1, z1, (z1 * z1) % p, z1 * z1, p);
    lemma_mod_idem_nat(z1 * ((z1 * z1) % p), p);
    lemma_mod_mul_nat(y2, y2, (z1 * ((z1 * z1) % p)) % p, z1 * (z1 * z1), p);

    lemma_mod_mul_nat(w, z1 * z2, w, z1 * z2, p);
    lemma_mod_mul_nat(ax1, x1 * z1i * z1i, w2, (z1 * z2) * (z1 * z2), p);
    assert(((x1 * z1i * z1i) * ((z1 * z2) * (z1 * z2))) == (x1 * (z2 * z2)) * ((z1 * z1i) * (z1 * z1i)))
        by (nonlinear_arith);
    lemma_mod_mul_nat(z1 * z1i, 1, z1 * z1i, 1, p);
    lemma_mod_mul_nat(x1 * (z2 * z2), x1 * (z2 * z2), (z1 * z1i) * (z1 * z1i), 1, p);
    assert((x1 * (z2 * z2)) * 1 == x1 * (z2 * z2));
    assert(ax1 * w * w == ax1 * w2) by (nonlinear_arith)
        requires
            w2 == w * w,
    ;
    assert((ax1 * w * w) % p == vu1);

    lemma_mod_mul_nat(ax2, x2 * z2i * z2i, w2, (z1 * z2) * (z1 * z2), p);
    assert(((x2 * z2i * z2i) * ((z1 * z2) * (z1 * z2))) == (x2 * (z1 * z1)) * ((z2 * z2i) * (z2 * z2i)))
        by (nonlinear_arith);
    lemma_mod_mul_nat(z2 * z2i, 1, z2 * z2i, 1, p);
    lemma_mod_mul_nat(x2 * (z1 * z1), x2 * (z1 * z1), (z2 * z2i) * (z2 * z2i), 1, p);
    assert((x2 * (z1 * z1)) * 1 == x2 * (z1 * z1));
    assert(ax2 * w * w == ax2 * w2) by (nonlinear_arith)
        requires
            w2 == w * w,
    ;
    assert((ax2 * w * w) % p == vu2);

    lemma_mod_mul_nat(w2, (z1 * z2) * (z1 * z2), w, z1 * z2, p);
    lemma_mod_mul_nat(ay1, y1 * z1i * z1i * z1i, w3, ((z1 * z2) * (z1 * z2)) * (z1 * z2), p);
    assert(
        ((y1 * z1i * z1i * z1i) * (((z1 * z2) * (z1 * z2)) * (z1 * z2)))
            == (y1 * (z2 * (z2 * z2))) * ((z1 * z1i) * ((z1 * z1i) * (z1 * z1i)))
    ) by (nonlinear_arith);
    lemma_mod_mul_nat(z1 * z1i, 1, (z1 * z1i) * (z1 * z1i), 1, p);
    lemma_mod_mul_nat(y1 * (z2 * (z2 * z2)), y1 * (z2 * (z2 * z2)), (z1 * z1i) * ((z1 * z1i) * (z1 * z1i)), 1, p);
    assert((y1 * (z2 * (z2 * z2))) * 1 == y1 * (z2 * (z2 * z2)));
    assert(ay1 * w * w * w == ay1 * w3) by (nonlinear_arith)
        requires
            w2 == w * w,
            w3 == w2 * w,
    ;
    assert((ay1 * w * w * w) % p == vs1);

    lemma_mod_mul_nat(ay2, y2 * z2i * z2i * z2i, w3, ((z1 * z2) * (z1 * z2)) * (z1 * z2), p);
    assert(
        ((y2 * z2i * z2i * z2i) * (((z1 * z2) * (z1 * z2)) * (z1 * z2)))
            == (y2 * (z1 * (z1 * z1))) * ((z2 * z2i) * ((z2 * z2i) * (z2 * z2i)))
    ) by (nonlinear_arith);
    lemma_mod_mul_nat(z2 * z2i, 1, (z2 * z2i) * (z2 * z2i), 1, p);
    lemma_mod_mul_nat(y2 * (z1 * (z1 * z1)), y2 * (z1 * (z1 * z1)), (z2 * z2i) * ((z2 * z2i) * (z2 * z2i)), 1, p);
    assert((y2 * (z1 * (z1 * z1))) * 1 == y2 * (z1 * (z1 * z1)));
    assert(ay2 * w * w * w == ay2 * w3) by (nonlinear_arith)
        requires
            w2 == w * w,
            w3 == w2 * w,
    ;
    assert((ay2 * w * w * w) % p == vs2);

    if vu1 == vu2 {
        assert(w2 * ax1 == ax1 * w2 && w2 * ax2 == ax2 * w2) by (nonlinear_arith);
        lemma_fp_mul_cancel(w2, ax1, ax2);
        lemma_mod_small_int(ax1 as int, pi);
        lemma_mod_small_int(ax2 as int, pi);
        assert(ax1 == ax2);
    }
    if vs1 == vs2 {
        assert(w3 * ay1 == ay1 * w3 && w3 * ay2 == ay2 * w3) by (nonlinear_arith);
        lemma_fp_mul_cancel(w3, ay1, ay2);
        lemma_mod_small_int(ay1 as int, pi);
        lemma_mod_small_int(ay2 as int, pi);
        assert(ay1 == ay2);
    }
    if vu1 == vu2 && vs1 != vs2 {
        lemma_fp_same_square_eq_or_neg(ay1, ay2);
        assert((ay1 + ay2) % p == 0);
    }
}

proof fn lemma_jacobian_add_slope_ring(
    p: nat,
    ax1: nat,
    ay1: nat,
    ax2: nat,
    ay2: nat,
    lam: nat,
    w: nat,
    w2: nat,
    w3: nat,
    vu1: nat,
    vu2: nat,
    vs1: nat,
    vs2: nat,
    vh: nat,
    vr: nat,
    vz3: nat,
)
    requires
        p > 3,
        ax1 < p,
        ay1 < p,
        ax2 < p,
        ay2 < p,
        w2 == w * w,
        w3 == w2 * w,
        ((lam as int) * (vz3 as int)) % (p as int) == (vr as int) % (p as int),
        ((ax1 as int) * (w2 as int)) % (p as int) == (vu1 as int) % (p as int),
        ((ax2 as int) * (w2 as int)) % (p as int) == (vu2 as int) % (p as int),
        ((ay1 as int) * (w3 as int)) % (p as int) == (vs1 as int) % (p as int),
        ((ay2 as int) * (w3 as int)) % (p as int) == (vs2 as int) % (p as int),
        (vh as int) % (p as int) == ((vu2 as int) - (vu1 as int)) % (p as int),
        (vr as int) % (p as int) == ((vs2 as int) - (vs1 as int)) % (p as int),
        (vz3 as int) % (p as int) == ((w as int) * (vh as int)) % (p as int),
    ensures
        ((w3 as int) * ((lam as int) * (((ax2 + p - ax1) as nat) as int))) % (p as int)
            == (vr as int) % (p as int),
        ((w3 as int) * (((ay2 + p - ay1) as nat) as int)) % (p as int)
            == (vr as int) % (p as int),
{
    let pi = p as int;
    let ax1i = ax1 as int;
    let ay1i = ay1 as int;
    let ax2i = ax2 as int;
    let ay2i = ay2 as int;
    let li = lam as int;
    let wi = w as int;
    let w2i = w2 as int;
    let w3i = w3 as int;
    let vu1i = vu1 as int;
    let vu2i = vu2 as int;
    let vs1i = vs1 as int;
    let vs2i = vs2 as int;
    let vhi = vh as int;
    let vri = vr as int;
    let vz3i = vz3 as int;

    let dx12: nat = (ax2 + p - ax1) as nat;
    let dy12: nat = (ay2 + p - ay1) as nat;
    lemma_mod_congruent_eq(ax2i - ax1i, dx12 as int, 1, pi);
    lemma_mod_congruent_eq(ay2i - ay1i, dy12 as int, 1, pi);
    lemma_mod_sub_int(ax2i * w2i, vu2i, ax1i * w2i, vu1i, pi);
    assert((ax2i - ax1i) * w2i == ax2i * w2i - ax1i * w2i) by (nonlinear_arith);
    lemma_mod_mul_int((ax2i - ax1i) * w2i, vhi, wi, wi, pi);
    assert(((ax2i - ax1i) * w2i) * wi == (ax2i - ax1i) * w3i) by (nonlinear_arith)
        requires
            w3i == w2i * wi,
    ;
    assert(vhi * wi == wi * vhi) by (nonlinear_arith);

    lemma_mod_mul_int(li, li, dx12 as int, ax2i - ax1i, pi);
    lemma_mod_mul_int(w3i, w3i, li * (dx12 as int), li * (ax2i - ax1i), pi);
    assert(w3i * (li * (ax2i - ax1i)) == li * ((ax2i - ax1i) * w3i)) by (nonlinear_arith);
    lemma_mod_mul_int(li, li, (ax2i - ax1i) * w3i, vz3i, pi);

    lemma_mod_mul_int(w3i, w3i, dy12 as int, ay2i - ay1i, pi);
    assert(w3i * (ay2i - ay1i) == ay2i * w3i - ay1i * w3i) by (nonlinear_arith);
    lemma_mod_sub_int(ay2i * w3i, vs2i, ay1i * w3i, vs1i, pi);
}

#[verifier::rlimit(40)]
proof fn lemma_jacobian_add_x3_ring(
    p: nat,
    ax1: nat,
    ax2: nat,
    lam: nat,
    w: nat,
    w2: nat,
    vu1: nat,
    vu2: nat,
    vh: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vx3: nat,
    vz3: nat,
    vz3_sq: nat,
)
    requires
        p > 3,
        ax1 < p,
        ax2 < p,
        w2 == w * w,
        vz3_sq == vz3 * vz3,
        ((lam as int) * (vz3 as int)) % (p as int) == (vr as int) % (p as int),
        ((ax1 as int) * (w2 as int)) % (p as int) == (vu1 as int) % (p as int),
        ((ax2 as int) * (w2 as int)) % (p as int) == (vu2 as int) % (p as int),
        (vh as int) % (p as int) == ((vu2 as int) - (vu1 as int)) % (p as int),
        (vhh as int) % (p as int) == ((vh as int) * (vh as int)) % (p as int),
        (vhhh as int) % (p as int) == ((vh as int) * (vhh as int)) % (p as int),
        (vz3 as int) % (p as int) == ((w as int) * (vh as int)) % (p as int),
        (vx3 as int) % (p as int)
            == ((vr as int) * (vr as int) - (vhhh as int) - 2 * (vu1 as int) * (vhh as int))
                % (p as int),
    ensures
        ((vz3_sq as int) * (((lam * lam + 2 * p - ax1 - ax2) as nat) as int)) % (p as int)
            == (vx3 as int) % (p as int),
        ((ax1 as int) * (vz3_sq as int)) % (p as int)
            == ((vu1 as int) * (vhh as int)) % (p as int),
        ((vz3_sq as int) % (p as int)) == ((w2 as int) * (vhh as int)) % (p as int),
{
    let pi = p as int;
    let ax1i = ax1 as int;
    let ax2i = ax2 as int;
    let li = lam as int;
    let wi = w as int;
    let w2i = w2 as int;
    let vu1i = vu1 as int;
    let vu2i = vu2 as int;
    let vhi = vh as int;
    let vri = vr as int;
    let vhhi = vhh as int;
    let vhhhi = vhhh as int;
    let vz3i = vz3 as int;
    let vz3_sqi = vz3_sq as int;

    assert(li * li >= 0) by (nonlinear_arith);
    let x3_rhs_nat: nat = (lam * lam + 2 * p - ax1 - ax2) as nat;
    assert((x3_rhs_nat as int) == (li * li - ax1i - ax2i) + 2 * pi);
    lemma_mod_congruent_eq(li * li - ax1i - ax2i, x3_rhs_nat as int, 2, pi);
    lemma_mod_mul_int(vz3_sqi, vz3_sqi, x3_rhs_nat as int, li * li - ax1i - ax2i, pi);
    let lvz3 = li * vz3i;
    assert(
        vz3_sqi * (li * li - ax1i - ax2i)
            == lvz3 * lvz3 - ax1i * vz3_sqi - ax2i * vz3_sqi
    ) by (nonlinear_arith)
        requires
            lvz3 == li * vz3i,
            vz3_sqi == vz3i * vz3i,
    ;
    lemma_mod_mul_int(lvz3, vri, lvz3, vri, pi);
    lemma_mod_mul_int(vz3i, wi * vhi, vz3i, wi * vhi, pi);
    assert((wi * vhi) * (wi * vhi) == w2i * (vhi * vhi)) by (nonlinear_arith)
        requires
            w2i == wi * wi,
    ;
    lemma_mod_mul_int(w2i, w2i, vhi * vhi, vhhi, pi);

    lemma_mod_mul_int(ax1i, ax1i, vz3_sqi, w2i * vhhi, pi);
    assert(ax1i * (w2i * vhhi) == (ax1i * w2i) * vhhi) by (nonlinear_arith);
    lemma_mod_mul_int(ax1i * w2i, vu1i, vhhi, vhhi, pi);

    lemma_mod_mul_int(ax2i, ax2i, vz3_sqi, w2i * vhhi, pi);
    assert(ax2i * (w2i * vhhi) == (ax2i * w2i) * vhhi) by (nonlinear_arith);
    lemma_mod_mul_int(ax2i * w2i, vu2i, vhhi, vhhi, pi);
    lemma_mod_add_int(vu1i, vu1i, vhi, vu2i - vu1i, pi);
    assert(vu1i + (vu2i - vu1i) == vu2i);
    lemma_mod_mul_int(vu2i, vu1i + vhi, vhhi, vhhi, pi);
    assert((vu1i + vhi) * vhhi == vu1i * vhhi + vhi * vhhi) by (nonlinear_arith);
    lemma_mod_add_int(vu1i * vhhi, vu1i * vhhi, vhi * vhhi, vhhhi, pi);

    lemma_mod_sub_int(lvz3 * lvz3, vri * vri, ax1i * vz3_sqi, vu1i * vhhi, pi);
    lemma_mod_sub_int(
        lvz3 * lvz3 - ax1i * vz3_sqi,
        vri * vri - vu1i * vhhi,
        ax2i * vz3_sqi,
        vu1i * vhhi + vhhhi,
        pi,
    );
    assert(
        (vri * vri - vu1i * vhhi) - (vu1i * vhhi + vhhhi)
            == vri * vri - vhhhi - 2 * vu1i * vhhi
    ) by (nonlinear_arith);
}

#[verifier::rlimit(40)]
proof fn lemma_jacobian_add_y3_ring(
    p: nat,
    ax1: nat,
    ay1: nat,
    ax3: nat,
    lam: nat,
    w: nat,
    w2: nat,
    w3: nat,
    vu1: nat,
    vs1: nat,
    vh: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vx3: nat,
    vy3: nat,
    vz3: nat,
    vz3_sq: nat,
    vz3_cub: nat,
)
    requires
        p > 3,
        ax1 < p,
        ay1 < p,
        ax3 < p,
        w3 == w2 * w,
        vz3_cub == vz3_sq * vz3,
        ((lam as int) * (vz3 as int)) % (p as int) == (vr as int) % (p as int),
        ((ay1 as int) * (w3 as int)) % (p as int) == (vs1 as int) % (p as int),
        ((ax1 as int) * (vz3_sq as int)) % (p as int)
            == ((vu1 as int) * (vhh as int)) % (p as int),
        ((ax3 as int) * (vz3_sq as int)) % (p as int) == (vx3 as int) % (p as int),
        ((vz3_sq as int) % (p as int)) == ((w2 as int) * (vhh as int)) % (p as int),
        (vhhh as int) % (p as int) == ((vh as int) * (vhh as int)) % (p as int),
        (vz3 as int) % (p as int) == ((w as int) * (vh as int)) % (p as int),
        (vy3 as int) % (p as int)
            == ((vr as int) * ((vu1 as int) * (vhh as int) - (vx3 as int))
                - (vs1 as int) * (vhhh as int))
                % (p as int),
    ensures
        ((vz3_cub as int) * (((lam * ((ax1 + p - ax3) as nat) + p - ay1) as nat) as int))
            % (p as int)
            == (vy3 as int) % (p as int),
{
    let pi = p as int;
    let ax1i = ax1 as int;
    let ay1i = ay1 as int;
    let ax3i = ax3 as int;
    let li = lam as int;
    let wi = w as int;
    let w2i = w2 as int;
    let w3i = w3 as int;
    let vu1i = vu1 as int;
    let vs1i = vs1 as int;
    let vhi = vh as int;
    let vri = vr as int;
    let vhhi = vhh as int;
    let vhhhi = vhhh as int;
    let vx3i = vx3 as int;
    let vz3i = vz3 as int;
    let vz3_sqi = vz3_sq as int;
    let vz3_cubi = vz3_cub as int;
    let lvz3 = li * vz3i;

    let dx_ax13: nat = (ax1 + p - ax3) as nat;
    assert(li * (dx_ax13 as int) >= 0) by (nonlinear_arith)
        requires
            li >= 0,
            (dx_ax13 as int) >= 0,
    ;
    let y3_rhs_nat: nat = (lam * dx_ax13 + p - ay1) as nat;
    assert((y3_rhs_nat as int) == (li * (ax1i - ax3i) - ay1i) + (li + 1) * pi)
        by (nonlinear_arith)
        requires
            (dx_ax13 as int) == (ax1i - ax3i) + pi,
            (y3_rhs_nat as int) == li * (dx_ax13 as int) + pi - ay1i,
    ;
    lemma_mod_congruent_eq(li * (ax1i - ax3i) - ay1i, y3_rhs_nat as int, li + 1, pi);
    lemma_mod_mul_int(vz3_cubi, vz3_cubi, y3_rhs_nat as int, li * (ax1i - ax3i) - ay1i, pi);
    assert(
        vz3_cubi * (li * (ax1i - ax3i) - ay1i)
            == lvz3 * (ax1i * vz3_sqi - ax3i * vz3_sqi) - ay1i * vz3_cubi
    ) by (nonlinear_arith)
        requires
            lvz3 == li * vz3i,
            vz3_cubi == vz3_sqi * vz3i,
    ;
    lemma_mod_sub_int(ax1i * vz3_sqi, vu1i * vhhi, ax3i * vz3_sqi, vx3i, pi);
    lemma_mod_mul_int(lvz3, vri, ax1i * vz3_sqi - ax3i * vz3_sqi, vu1i * vhhi - vx3i, pi);

    lemma_mod_mul_int(vz3_sqi, w2i * vhhi, vz3i, wi * vhi, pi);
    assert((w2i * vhhi) * (wi * vhi) == w3i * (vhi * vhhi)) by (nonlinear_arith)
        requires
            w3i == w2i * wi,
    ;
    lemma_mod_mul_int(w3i, w3i, vhi * vhhi, vhhhi, pi);
    lemma_mod_mul_int(ay1i, ay1i, vz3_cubi, w3i * vhhhi, pi);
    assert(ay1i * (w3i * vhhhi) == (ay1i * w3i) * vhhhi) by (nonlinear_arith);
    lemma_mod_mul_int(ay1i * w3i, vs1i, vhhhi, vhhhi, pi);

    lemma_mod_sub_int(
        lvz3 * (ax1i * vz3_sqi - ax3i * vz3_sqi),
        vri * (vu1i * vhhi - vx3i),
        ay1i * vz3_cubi,
        vs1i * vhhhi,
        pi,
    );
}

proof fn lemma_jacobian_add_distinct_setup(
    ax1: nat,
    ay1: nat,
    ax2: nat,
    ay2: nat,
    w: nat,
    w2: nat,
    w3: nat,
    vu1: nat,
    vu2: nat,
    vs1: nat,
    vs2: nat,
    vh: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vz3: nat,
    z3i: nat,
    lam: nat,
)
    requires
        vu1 < spec_p256_p(),
        vu2 < spec_p256_p(),
        vu1 != vu2,
        w < spec_p256_p(),
        w != 0,
        w2 == w * w,
        w3 == w2 * w,
        vh == ((vu2 + spec_p256_p() - vu1) as nat) % spec_p256_p(),
        vr == ((vs2 + spec_p256_p() - vs1) as nat) % spec_p256_p(),
        vhh == (vh * vh) % spec_p256_p(),
        vhhh == (vh * vhh) % spec_p256_p(),
        vz3 == (w * vh) % spec_p256_p(),
        (ax1 * w * w) % spec_p256_p() == vu1,
        (ax2 * w * w) % spec_p256_p() == vu2,
        (ay1 * w * w * w) % spec_p256_p() == vs1,
        (ay2 * w * w * w) % spec_p256_p() == vs2,
        z3i == spec_fp_inv(vz3),
        lam == (vr * z3i) % spec_p256_p(),
    ensures
        vz3 != 0,
        lam < spec_p256_p(),
        ((lam as int) * (vz3 as int)) % (spec_p256_p() as int)
            == (vr as int) % (spec_p256_p() as int),
        ((ax1 as int) * (w2 as int)) % (spec_p256_p() as int)
            == (vu1 as int) % (spec_p256_p() as int),
        ((ax2 as int) * (w2 as int)) % (spec_p256_p() as int)
            == (vu2 as int) % (spec_p256_p() as int),
        ((ay1 as int) * (w3 as int)) % (spec_p256_p() as int)
            == (vs1 as int) % (spec_p256_p() as int),
        ((ay2 as int) * (w3 as int)) % (spec_p256_p() as int)
            == (vs2 as int) % (spec_p256_p() as int),
        (vh as int) % (spec_p256_p() as int)
            == ((vu2 as int) - (vu1 as int)) % (spec_p256_p() as int),
        (vr as int) % (spec_p256_p() as int)
            == ((vs2 as int) - (vs1 as int)) % (spec_p256_p() as int),
        (vhh as int) % (spec_p256_p() as int)
            == ((vh as int) * (vh as int)) % (spec_p256_p() as int),
        (vhhh as int) % (spec_p256_p() as int)
            == ((vh as int) * (vhh as int)) % (spec_p256_p() as int),
        (vz3 as int) % (spec_p256_p() as int)
            == ((w as int) * (vh as int)) % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_mod_small_int(vu1 as int, pi);
    lemma_mod_small_int(vu2 as int, pi);
    lemma_mod_small_int(vs1 as int, pi);
    lemma_mod_small_int(vs2 as int, pi);
    lemma_mod_small_int(vh as int, pi);
    lemma_mod_small_int(vr as int, pi);
    lemma_mod_small_int(vhh as int, pi);
    lemma_mod_small_int(vhhh as int, pi);
    lemma_mod_small_int(vz3 as int, pi);

    let du_raw: nat = (vu2 + p - vu1) as nat;
    if vh == 0 {
        let q = du_raw / p;
        assert(du_raw == q * p && q == 1) by (nonlinear_arith)
            requires
                p > 0,
                0 < du_raw < 2 * p,
                q == du_raw / p,
                du_raw % p == 0,
        ;
        assert(false);
    }
    lemma_fp_nonzero_prod(w, vh);

    lemma_fp_inv_props(vz3);
    lemma_mod_idem_nat(vr * z3i, p);
    lemma_mod_mul_nat(lam, vr * z3i, vz3, vz3, p);
    assert((vr * z3i) * vz3 == vr * (vz3 * z3i)) by (nonlinear_arith);
    lemma_mod_mul_nat(vr, vr, vz3 * z3i, 1, p);
    assert(vr * 1 == vr);
    assert(((lam * vz3) % p) as int == ((lam as int) * (vz3 as int)) % pi);

    assert(ax1 * w * w == ax1 * w2 && ax2 * w * w == ax2 * w2) by (nonlinear_arith)
        requires
            w2 == w * w,
    ;
    assert(ay1 * w * w * w == ay1 * w3 && ay2 * w * w * w == ay2 * w3) by (nonlinear_arith)
        requires
            w2 == w * w,
            w3 == w2 * w,
    ;
    assert(((ax1 * w2) % p) as int == ((ax1 as int) * (w2 as int)) % pi);
    assert(((ax2 * w2) % p) as int == ((ax2 as int) * (w2 as int)) % pi);
    assert(((ay1 * w3) % p) as int == ((ay1 as int) * (w3 as int)) % pi);
    assert(((ay2 * w3) % p) as int == ((ay2 as int) * (w3 as int)) % pi);

    lemma_mod_congruent_eq((vu2 as int) - (vu1 as int), (vu2 + p - vu1) as int, 1, pi);
    assert((((vu2 + p - vu1) as nat) % p) as int == ((vu2 + p - vu1) as int) % pi);
    lemma_mod_congruent_eq((vs2 as int) - (vs1 as int), (vs2 + p - vs1) as int, 1, pi);
    assert((((vs2 + p - vs1) as nat) % p) as int == ((vs2 + p - vs1) as int) % pi);
    assert(((vh * vh) % p) as int == ((vh as int) * (vh as int)) % pi);
    assert(((vh * vhh) % p) as int == ((vh as int) * (vhh as int)) % pi);
    assert(((w * vh) % p) as int == ((w as int) * (vh as int)) % pi);
}

#[verifier::rlimit(120)]
pub(crate) proof fn lemma_jacobian_add_distinct(
    x1: nat,
    y1: nat,
    z1: nat,
    x2: nat,
    y2: nat,
    z2: nat,
    vu1: nat,
    vu2: nat,
    vs1: nat,
    vs2: nat,
    vh: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vx3: nat,
    vy3: nat,
    vz3: nat,
)
    requires
        spec_jac_vals_on_p256(x1, y1, z1),
        spec_jac_vals_on_p256(x2, y2, z2),
        z1 != 0,
        z2 != 0,
        vu1 < spec_p256_p(),
        vu2 < spec_p256_p(),
        vu1 != vu2,
        vs1 < spec_p256_p(),
        vs2 < spec_p256_p(),
        vh < spec_p256_p(),
        vr < spec_p256_p(),
        vhh < spec_p256_p(),
        vhhh < spec_p256_p(),
        vx3 < spec_p256_p(),
        vy3 < spec_p256_p(),
        vz3 < spec_p256_p(),
        vu1 == (x1 * ((z2 * z2) % spec_p256_p())) % spec_p256_p(),
        vu2 == (x2 * ((z1 * z1) % spec_p256_p())) % spec_p256_p(),
        vs1 == (y1 * ((z2 * ((z2 * z2) % spec_p256_p())) % spec_p256_p())) % spec_p256_p(),
        vs2 == (y2 * ((z1 * ((z1 * z1) % spec_p256_p())) % spec_p256_p())) % spec_p256_p(),
        vh == ((vu2 + spec_p256_p() - vu1) as nat) % spec_p256_p(),
        vr == ((vs2 + spec_p256_p() - vs1) as nat) % spec_p256_p(),
        vhh == (vh * vh) % spec_p256_p(),
        vhhh == (vh * vhh) % spec_p256_p(),
        (vx3 as int) % (spec_p256_p() as int)
            == ((vr as int) * (vr as int)
                - (vhhh as int)
                - 2 * (vu1 as int) * (vhh as int))
                % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int)
            == ((vr as int) * ((vu1 as int) * (vhh as int) - (vx3 as int))
                - (vs1 as int) * (vhhh as int))
                % (spec_p256_p() as int),
        vz3 == (((z1 * z2) % spec_p256_p()) * vh) % spec_p256_p(),
    ensures
        vz3 != 0,
        spec_jac_vals_on_p256(vx3, vy3, vz3),
        spec_jac_vals_to_affine(vx3, vy3, vz3)
            == spec_p256_add_affine(
                spec_jac_vals_to_affine(x1, y1, z1),
                spec_jac_vals_to_affine(x2, y2, z2),
            ),
{
    lemma_p256_constants64_facts();
    let p = spec_p256_p();
    let pi = p as int;
    lemma_jacobian_add_u_s_iff(x1, y1, z1, x2, y2, z2, vu1, vu2, vs1, vs2);
    lemma_jac_vals_on_curve_iff_affine(x1, y1, z1);
    lemma_jac_vals_on_curve_iff_affine(x2, y2, z2);
    let z1i = spec_fp_inv(z1);
    let z2i = spec_fp_inv(z2);
    let ax1 = (x1 * z1i * z1i) % p;
    let ay1 = (y1 * z1i * z1i * z1i) % p;
    let ax2 = (x2 * z2i * z2i) % p;
    let ay2 = (y2 * z2i * z2i * z2i) % p;
    let w = (z1 * z2) % p;
    let w2 = w * w;
    let w3 = w2 * w;
    let z3i = spec_fp_inv(vz3);
    let lam = (vr * z3i) % p;
    lemma_mod_idem_nat(x1 * z1i * z1i, p);
    lemma_mod_idem_nat(y1 * z1i * z1i * z1i, p);
    lemma_mod_idem_nat(x2 * z2i * z2i, p);
    lemma_mod_idem_nat(y2 * z2i * z2i * z2i, p);
    lemma_mod_idem_nat(z1 * z2, p);

    lemma_jacobian_add_distinct_setup(
        ax1, ay1, ax2, ay2, w, w2, w3, vu1, vu2, vs1, vs2, vh, vr, vhh, vhhh, vz3, z3i, lam,
    );
    lemma_mod_small_int(w as int, pi);
    lemma_mod_small_int(vz3 as int, pi);
    lemma_fp_nonzero_prod(w, w);
    lemma_fp_nonzero_prod(w2, w);

    lemma_jac_affine_clear_z(vx3, vy3, vz3);
    let ax3 = (vx3 * z3i * z3i) % p;
    let ay3 = (vy3 * z3i * z3i * z3i) % p;
    lemma_mod_idem_nat(vx3 * z3i * z3i, p);
    lemma_mod_idem_nat(vy3 * z3i * z3i * z3i, p);
    let vz3_sq = vz3 * vz3;
    let vz3_cub = vz3_sq * vz3;
    lemma_fp_nonzero_prod(vz3, vz3);
    lemma_fp_nonzero_prod(vz3_sq, vz3);

    lemma_jacobian_add_slope_ring(
        p, ax1, ay1, ax2, ay2, lam, w, w2, w3, vu1, vu2, vs1, vs2, vh, vr, vz3,
    );
    let dx12: nat = (ax2 + p - ax1) as nat;
    let dy12: nat = (ay2 + p - ay1) as nat;
    lemma_mul_assoc_nat(lam, 1, dx12);
    lemma_fp_cancel_int(w3, (lam * dx12) as int, dy12 as int);
    lemma_mod_idem_nat(dx12, p);
    lemma_mod_mul_nat(lam, lam, dx12 % p, dx12, p);
    assert(((lam * (dx12 % p)) % p) as int == ((lam * dx12) as int) % pi);
    assert((dy12 % p) as int == (dy12 as int) % pi);

    lemma_jacobian_add_x3_ring(
        p, ax1, ax2, lam, w, w2, vu1, vu2, vh, vr, vhh, vhhh, vx3, vz3, vz3_sq,
    );
    lemma_mul_assoc_nat(lam, 1, lam);
    let x3_rhs_nat: nat = (lam * lam + 2 * p - ax1 - ax2) as nat;
    lemma_mod_small_int(ax3 as int, pi);
    lemma_mod_small_int(vx3 as int, pi);
    lemma_mul_comm_int(vz3_sq as int, ax3 as int);
    lemma_fp_cancel_int(vz3_sq, ax3 as int, x3_rhs_nat as int);
    assert((x3_rhs_nat % p) as int == (x3_rhs_nat as int) % pi);

    lemma_jacobian_add_y3_ring(
        p, ax1, ay1, ax3, lam, w, w2, w3, vu1, vs1, vh, vr, vhh, vhhh, vx3, vy3, vz3, vz3_sq,
        vz3_cub,
    );
    let dx_ax13: nat = (ax1 + p - ax3) as nat;
    lemma_mul_assoc_nat(lam, 1, dx_ax13);
    let y3_rhs_nat: nat = (lam * dx_ax13 + p - ay1) as nat;
    lemma_mod_small_int(ay3 as int, pi);
    lemma_mul_comm_int(vz3_cub as int, ay3 as int);
    lemma_fp_cancel_int(vz3_cub, ay3 as int, y3_rhs_nat as int);
    assert((y3_rhs_nat % p) as int == (y3_rhs_nat as int) % pi);

    lemma_certify_p256_add_with_slope(ax1, ay1, ax2, ay2, lam, ax3, ay3);
    lemma_p256_add_affine_preserves_wf(
        spec_jac_vals_to_affine(x1, y1, z1),
        spec_jac_vals_to_affine(x2, y2, z2),
    );
    lemma_jac_vals_on_curve_iff_affine(vx3, vy3, vz3);
}

#[verifier::rlimit(40)]
proof fn lemma_jacobian_add_wire_xy3_ring(
    p: nat,
    vu1: nat,
    vs1: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vu1hh: nat,
    vr2: nat,
    vtu1hh: nat,
    vx3t: nat,
    vx3: nat,
    vu1mx3: nat,
    vrterm: nat,
    vs1hhh: nat,
    vy3: nat,
)
    requires
        p > 3,
        (vu1hh as int) % (p as int) == ((vu1 as int) * (vhh as int)) % (p as int),
        (vr2 as int) % (p as int) == ((vr as int) * (vr as int)) % (p as int),
        (vtu1hh as int) % (p as int) == ((vu1hh as int) + (vu1hh as int)) % (p as int),
        (vx3t as int) % (p as int) == ((vr2 as int) - (vhhh as int)) % (p as int),
        (vx3 as int) % (p as int) == ((vx3t as int) - (vtu1hh as int)) % (p as int),
        (vu1mx3 as int) % (p as int) == ((vu1hh as int) - (vx3 as int)) % (p as int),
        (vrterm as int) % (p as int) == ((vr as int) * (vu1mx3 as int)) % (p as int),
        (vs1hhh as int) % (p as int) == ((vs1 as int) * (vhhh as int)) % (p as int),
        (vy3 as int) % (p as int) == ((vrterm as int) - (vs1hhh as int)) % (p as int),
    ensures
        (vx3 as int) % (p as int)
            == ((vr as int) * (vr as int) - (vhhh as int) - 2 * (vu1 as int) * (vhh as int))
                % (p as int),
        (vy3 as int) % (p as int)
            == ((vr as int) * ((vu1 as int) * (vhh as int) - (vx3 as int))
                - (vs1 as int) * (vhhh as int))
                % (p as int),
{
    let pi = p as int;
    lemma_mod_add_int(
        vu1hh as int,
        (vu1 as int) * (vhh as int),
        vu1hh as int,
        (vu1 as int) * (vhh as int),
        pi,
    );
    assert((vu1 as int) * (vhh as int) + (vu1 as int) * (vhh as int) == 2 * (vu1 as int) * (vhh as int))
        by (nonlinear_arith);
    lemma_mod_sub_int(vr2 as int, (vr as int) * (vr as int), vhhh as int, vhhh as int, pi);
    lemma_mod_sub_int(
        vx3t as int,
        (vr as int) * (vr as int) - (vhhh as int),
        vtu1hh as int,
        2 * (vu1 as int) * (vhh as int),
        pi,
    );
    lemma_mod_sub_int(vu1hh as int, (vu1 as int) * (vhh as int), vx3 as int, vx3 as int, pi);
    lemma_mod_mul_int(vr as int, vr as int, vu1mx3 as int, (vu1 as int) * (vhh as int) - (vx3 as int), pi);
    lemma_mod_sub_int(
        vrterm as int,
        (vr as int) * ((vu1 as int) * (vhh as int) - (vx3 as int)),
        vs1hhh as int,
        (vs1 as int) * (vhhh as int),
        pi,
    );
}

proof fn lemma_jacobian_add_wire_xy3(
    vu1: nat,
    vs1: nat,
    vr: nat,
    vhh: nat,
    vhhh: nat,
    vu1hh: nat,
    vr2: nat,
    vtu1hh: nat,
    vx3t: nat,
    vx3: nat,
    vu1mx3: nat,
    vrterm: nat,
    vs1hhh: nat,
    vy3: nat,
)
    requires
        (vu1hh as int) % (spec_p256_p() as int) == ((vu1 as int) * (vhh as int)) % (spec_p256_p() as int),
        (vr2 as int) % (spec_p256_p() as int) == ((vr as int) * (vr as int)) % (spec_p256_p() as int),
        (vtu1hh as int) % (spec_p256_p() as int) == ((vu1hh as int) + (vu1hh as int)) % (spec_p256_p() as int),
        (vx3t as int) % (spec_p256_p() as int) == ((vr2 as int) - (vhhh as int)) % (spec_p256_p() as int),
        (vx3 as int) % (spec_p256_p() as int) == ((vx3t as int) - (vtu1hh as int)) % (spec_p256_p() as int),
        (vu1mx3 as int) % (spec_p256_p() as int) == ((vu1hh as int) - (vx3 as int)) % (spec_p256_p() as int),
        (vrterm as int) % (spec_p256_p() as int) == ((vr as int) * (vu1mx3 as int)) % (spec_p256_p() as int),
        (vs1hhh as int) % (spec_p256_p() as int) == ((vs1 as int) * (vhhh as int)) % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int) == ((vrterm as int) - (vs1hhh as int)) % (spec_p256_p() as int),
    ensures
        (vx3 as int) % (spec_p256_p() as int)
            == ((vr as int) * (vr as int) - (vhhh as int) - 2 * (vu1 as int) * (vhh as int))
                % (spec_p256_p() as int),
        (vy3 as int) % (spec_p256_p() as int)
            == ((vr as int) * ((vu1 as int) * (vhh as int) - (vx3 as int))
                - (vs1 as int) * (vhhh as int))
                % (spec_p256_p() as int),
{
    lemma_p256_constants64_facts();
    lemma_jacobian_add_wire_xy3_ring(
        spec_p256_p(),
        vu1,
        vs1,
        vr,
        vhh,
        vhhh,
        vu1hh,
        vr2,
        vtu1hh,
        vx3t,
        vx3,
        vu1mx3,
        vrterm,
        vs1hhh,
        vy3,
    );
}

/// Constant-time 4x64-bit Jacobian point addition `p1 + p2` in Montgomery coordinates.
#[verifier::rlimit(25)]
#[inline(never)]
/// @ct_contract(id = P256PointAddMont64, pub_alt(p1, p2), pub_alt_m2_pub, secret(p1, p2), exit_pub(sret), nonvol = m3_secret_param)
pub fn point_add_mont64(p1: &P256Point64, p2: &P256Point64) -> (out: P256Point64)
    ensures
        spec_jacobian64_wf(&out),
        (spec_on_p256_mont64(p1) && spec_on_p256_mont64(p2)) ==> (
            spec_on_p256_mont64(&out)
            && spec_mont64_to_affine(&out)
                == spec_p256_add_affine(spec_mont64_to_affine(p1), spec_mont64_to_affine(p2))
        ),
{
    let p64 = p256_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&p1.x);
        lemma_u64x4_val_bound(&p1.y);
        lemma_u64x4_val_bound(&p1.z);
        lemma_u64x4_val_bound(&p2.x);
        lemma_u64x4_val_bound(&p2.y);
        lemma_u64x4_val_bound(&p2.z);
    }
    let p1_red = P256Point64 {
        x: u64x4_reduce_once(&p1.x, &p64),
        y: u64x4_reduce_once(&p1.y, &p64),
        z: u64x4_reduce_once(&p1.z, &p64),
    };
    let p2_red = P256Point64 {
        x: u64x4_reduce_once(&p2.x, &p64),
        y: u64x4_reduce_once(&p2.y, &p64),
        z: u64x4_reduce_once(&p2.z, &p64),
    };

    let z1z1 = p256_fp_mont_mul64(&p1_red.z, &p1_red.z);
    let z2z2 = p256_fp_mont_mul64(&p2_red.z, &p2_red.z);
    let u1 = p256_fp_mont_mul64(&p1_red.x, &z2z2);
    let u2 = p256_fp_mont_mul64(&p2_red.x, &z1z1);

    let z2_cub = p256_fp_mont_mul64(&p2_red.z, &z2z2);
    let z1_cub = p256_fp_mont_mul64(&p1_red.z, &z1z1);
    let s1 = p256_fp_mont_mul64(&p1_red.y, &z2_cub);
    let s2 = p256_fp_mont_mul64(&p2_red.y, &z1_cub);

    let h = u64x4_sub_mod(&u2, &u1, &p64);
    let r = u64x4_sub_mod(&s2, &s1, &p64);
    let hh = p256_fp_mont_mul64(&h, &h);
    let hhh = p256_fp_mont_mul64(&h, &hh);
    let u1_hh = p256_fp_mont_mul64(&u1, &hh);

    let r2 = p256_fp_mont_mul64(&r, &r);
    let two_u1_hh = u64x4_add_mod(&u1_hh, &u1_hh, &p64);
    let x3_tmp = u64x4_sub_mod(&r2, &hhh, &p64);
    let x3 = u64x4_sub_mod(&x3_tmp, &two_u1_hh, &p64);

    let u1_hh_minus_x3 = u64x4_sub_mod(&u1_hh, &x3, &p64);
    let r_term = p256_fp_mont_mul64(&r, &u1_hh_minus_x3);
    let s1_hhh = p256_fp_mont_mul64(&s1, &hhh);
    let y3 = u64x4_sub_mod(&r_term, &s1_hhh, &p64);

    let z1z2 = p256_fp_mont_mul64(&p1_red.z, &p2_red.z);
    let z3 = p256_fp_mont_mul64(&z1z2, &h);

    let generic = P256Point64 { x: x3, y: y3, z: z3 };
    let dbl = point_double_mont64(&p1_red);
    let inf = point_infinity_mont64();

    let u_eq = u64x4_eq_ct(&u1, &u2);
    let s_eq = u64x4_eq_ct(&s1, &s2);
    let same_or_inv = point64_cmov_inline(&inf, &dbl, s_eq);
    let out1 = point64_cmov_inline(&generic, &same_or_inv, u_eq);

    let p2_zero = u64x4_is_zero_ct(&p2_red.z);
    let out2 = point64_cmov_inline(&out1, &p1_red, p2_zero);
    let p1_zero = u64x4_is_zero_ct(&p1_red.z);
    let out = point64_cmov_inline(&out2, &p2_red, p1_zero);
    proof {
        if spec_on_p256_mont64(p1) && spec_on_p256_mont64(p2) {
            let (x1, y1, z1) = spec_mont64_to_jac_vals(p1);
            let (x2, y2, z2) = spec_mont64_to_jac_vals(p2);
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.x));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.y));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.z));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p2.x));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p2.y));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p2.z));
            assert(spec_mont64_to_jac_vals(&p1_red) == (x1, y1, z1));
            assert(spec_mont64_to_jac_vals(&p2_red) == (x2, y2, z2));
            assert(spec_on_p256_mont64(&p1_red));
            assert(spec_on_p256_mont64(&p2_red));
            lemma_fp_mont_hom_eq(spec_u64x4_val(&p1_red.z), 0);
            lemma_fp_mont_hom_eq(spec_u64x4_val(&p2_red.z), 0);

            if z1 == 0 {
                assert(p1_zero == 1u64);
            } else if z2 == 0 {
                assert(p1_zero == 0u64 && p2_zero == 1u64);
            } else {
                assert(p1_zero == 0u64 && p2_zero == 0u64);
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p1_red.z), spec_u64x4_val(&p1_red.z), spec_u64x4_val(&z1z1));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p2_red.z), spec_u64x4_val(&p2_red.z), spec_u64x4_val(&z2z2));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p1_red.x), spec_u64x4_val(&z2z2), spec_u64x4_val(&u1));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p2_red.x), spec_u64x4_val(&z1z1), spec_u64x4_val(&u2));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p2_red.z), spec_u64x4_val(&z2z2), spec_u64x4_val(&z2_cub));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p1_red.z), spec_u64x4_val(&z1z1), spec_u64x4_val(&z1_cub));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p1_red.y), spec_u64x4_val(&z2_cub), spec_u64x4_val(&s1));
                lemma_fp_mont_hom_mul(spec_u64x4_val(&p2_red.y), spec_u64x4_val(&z1_cub), spec_u64x4_val(&s2));
                lemma_fp_mont_hom_eq(spec_u64x4_val(&u1), spec_u64x4_val(&u2));
                lemma_fp_mont_hom_eq(spec_u64x4_val(&s1), spec_u64x4_val(&s2));

                let vu1 = spec_fp_from_mont(spec_u64x4_val(&u1));
                let vu2 = spec_fp_from_mont(spec_u64x4_val(&u2));
                let vs1 = spec_fp_from_mont(spec_u64x4_val(&s1));
                let vs2 = spec_fp_from_mont(spec_u64x4_val(&s2));
                lemma_jacobian_add_u_s_iff(x1, y1, z1, x2, y2, z2, vu1, vu2, vs1, vs2);

                if vu1 == vu2 {
                    assert(u_eq == 1u64);
                    if vs1 == vs2 {
                        assert(s_eq == 1u64);
                    } else {
                        assert(s_eq == 0u64);
                    }
                } else {
                    assert(u_eq == 0u64);
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&u2), spec_u64x4_val(&u1), spec_u64x4_val(&h));
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&s2), spec_u64x4_val(&s1), spec_u64x4_val(&r));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&h), spec_u64x4_val(&h), spec_u64x4_val(&hh));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&h), spec_u64x4_val(&hh), spec_u64x4_val(&hhh));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&u1), spec_u64x4_val(&hh), spec_u64x4_val(&u1_hh));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&r), spec_u64x4_val(&r), spec_u64x4_val(&r2));
                    lemma_fp_mont_hom_add(spec_u64x4_val(&u1_hh), spec_u64x4_val(&u1_hh));
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&r2), spec_u64x4_val(&hhh), spec_u64x4_val(&x3_tmp));
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&x3_tmp), spec_u64x4_val(&two_u1_hh), spec_u64x4_val(&x3));
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&u1_hh), spec_u64x4_val(&x3), spec_u64x4_val(&u1_hh_minus_x3));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&r), spec_u64x4_val(&u1_hh_minus_x3), spec_u64x4_val(&r_term));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&s1), spec_u64x4_val(&hhh), spec_u64x4_val(&s1_hhh));
                    lemma_fp_mont_hom_sub(spec_u64x4_val(&r_term), spec_u64x4_val(&s1_hhh), spec_u64x4_val(&y3));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&p1_red.z), spec_u64x4_val(&p2_red.z), spec_u64x4_val(&z1z2));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&z1z2), spec_u64x4_val(&h), spec_u64x4_val(&z3));

                    let vh = spec_fp_from_mont(spec_u64x4_val(&h));
                    let vr = spec_fp_from_mont(spec_u64x4_val(&r));
                    let vhh = spec_fp_from_mont(spec_u64x4_val(&hh));
                    let vhhh = spec_fp_from_mont(spec_u64x4_val(&hhh));
                    let vx3 = spec_fp_from_mont(spec_u64x4_val(&x3));
                    let vy3 = spec_fp_from_mont(spec_u64x4_val(&y3));
                    let vz3 = spec_fp_from_mont(spec_u64x4_val(&z3));

                    lemma_jacobian_add_wire_xy3(
                        vu1,
                        vs1,
                        vr,
                        vhh,
                        vhhh,
                        spec_fp_from_mont(spec_u64x4_val(&u1_hh)),
                        spec_fp_from_mont(spec_u64x4_val(&r2)),
                        spec_fp_from_mont(spec_u64x4_val(&two_u1_hh)),
                        spec_fp_from_mont(spec_u64x4_val(&x3_tmp)),
                        vx3,
                        spec_fp_from_mont(spec_u64x4_val(&u1_hh_minus_x3)),
                        spec_fp_from_mont(spec_u64x4_val(&r_term)),
                        spec_fp_from_mont(spec_u64x4_val(&s1_hhh)),
                        vy3,
                    );
                    lemma_jacobian_add_distinct(
                        x1, y1, z1, x2, y2, z2, vu1, vu2, vs1, vs2, vh, vr, vhh, vhhh, vx3, vy3, vz3,
                    );
                }
            }
        }
    }
    out
}

/// Complete constant-time mixed Jacobian-Affine point addition `p1 + (qx_m, qy_m)` in Montgomery
/// coordinates exploiting `Z_2 = R` (`8M + 3S = 11` 4-limb multiplications for the generic formula,
/// with branchless constant-time handling of `p1 == +/-q`, `p1 == O`, and `q_is_inf == 1`).
#[verifier::rlimit(25)]
#[inline(never)]
pub fn point_add_mixed_mont64(
    p1: &P256Point64,
    qx_m: &U256x64,
    qy_m: &U256x64,
    q_is_inf: u64,
) -> (out: P256Point64)
    requires
        q_is_inf <= 1,
    ensures
        spec_jacobian64_wf(&out),
        ({
            let q_aff = if q_is_inf == 1 {
                P256Affine::Infinity
            } else {
                P256Affine::Finite {
                    x: spec_fp_from_mont(spec_u64x4_val(qx_m)),
                    y: spec_fp_from_mont(spec_u64x4_val(qy_m)),
                }
            };
            (spec_on_p256_mont64(p1) && spec_affine_wf(q_aff)) ==> (
                spec_on_p256_mont64(&out)
                && spec_mont64_to_affine(&out)
                    == spec_p256_add_affine(spec_mont64_to_affine(p1), q_aff)
            )
        }),
{
    let p64 = p256_p64();
    proof {
        lemma_p256_constants64_facts();
        lemma_u64x4_val_bound(&p1.x);
        lemma_u64x4_val_bound(&p1.y);
        lemma_u64x4_val_bound(&p1.z);
        lemma_u64x4_val_bound(qx_m);
        lemma_u64x4_val_bound(qy_m);
    }
    let u1 = u64x4_reduce_once(&p1.x, &p64);
    let s1 = u64x4_reduce_once(&p1.y, &p64);
    let z1_red = u64x4_reduce_once(&p1.z, &p64);
    let qx_red = u64x4_reduce_once(qx_m, &p64);
    let qy_red = u64x4_reduce_once(qy_m, &p64);
    let p1_red = P256Point64 {
        x: u1,
        y: s1,
        z: z1_red,
    };
    let q_jac = P256Point64 {
        x: qx_red,
        y: qy_red,
        z: p256_r_mod_p64(),
    };

    let z1z1 = p256_fp_mont_mul64(&z1_red, &z1_red);
    let u2 = p256_fp_mont_mul64(&qx_red, &z1z1);
    let z1_cub = p256_fp_mont_mul64(&z1_red, &z1z1);
    let s2 = p256_fp_mont_mul64(&qy_red, &z1_cub);

    let h = u64x4_sub_mod(&u2, &u1, &p64);
    let r = u64x4_sub_mod(&s2, &s1, &p64);
    let hh = p256_fp_mont_mul64(&h, &h);
    let hhh = p256_fp_mont_mul64(&h, &hh);
    let u1_hh = p256_fp_mont_mul64(&u1, &hh);

    let r2 = p256_fp_mont_mul64(&r, &r);
    let two_u1_hh = u64x4_add_mod(&u1_hh, &u1_hh, &p64);
    let x3_tmp = u64x4_sub_mod(&r2, &hhh, &p64);
    let x3 = u64x4_sub_mod(&x3_tmp, &two_u1_hh, &p64);

    let u1_hh_minus_x3 = u64x4_sub_mod(&u1_hh, &x3, &p64);
    let r_term = p256_fp_mont_mul64(&r, &u1_hh_minus_x3);
    let s1_hhh = p256_fp_mont_mul64(&s1, &hhh);
    let y3 = u64x4_sub_mod(&r_term, &s1_hhh, &p64);
    let z3 = p256_fp_mont_mul64(&z1_red, &h);

    let generic = P256Point64 { x: x3, y: y3, z: z3 };
    let dbl = point_double_mont64(&p1_red);
    let inf = point_infinity_mont64();

    let u_eq = u64x4_eq_ct(&u1, &u2);
    let s_eq = u64x4_eq_ct(&s1, &s2);
    let same_or_inv = point64_cmov(&inf, &dbl, s_eq);
    let out1 = point64_cmov(&generic, &same_or_inv, u_eq);

    // Order matters: apply `p1_zero -> q_jac` first, then `q_is_inf -> p1_red` so `(O + O)` stays `O` (`z == 0`).
    let p1_zero = u64x4_is_zero_ct(&z1_red);
    let out2 = point64_cmov(&out1, &q_jac, p1_zero);
    let out = point64_cmov(&out2, &p1_red, q_is_inf);
    proof {
        let p = spec_p256_p();
        let pi = p as int;
        let qx = spec_fp_from_mont(spec_u64x4_val(qx_m));
        let qy = spec_fp_from_mont(spec_u64x4_val(qy_m));
        let q_aff = if q_is_inf == 1 {
            P256Affine::Infinity
        } else {
            P256Affine::Finite { x: qx, y: qy }
        };
        if spec_on_p256_mont64(p1) && spec_affine_wf(q_aff) {
            let (x1, y1, z1) = spec_mont64_to_jac_vals(p1);
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.x));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.y));
            lemma_fp_from_mont_reduce(spec_u64x4_val(&p1.z));
            assert(spec_mont64_to_jac_vals(&p1_red) == (x1, y1, z1));
            assert(spec_on_p256_mont64(&p1_red));
            lemma_fp_from_mont_consts();
            lemma_fp_from_mont_reduce(spec_u64x4_val(qx_m));
            lemma_fp_from_mont_reduce(spec_u64x4_val(qy_m));
            assert(spec_mont64_to_jac_vals(&q_jac) == (qx, qy, 1nat));

            if q_is_inf == 1 {
            } else {
                lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(qx_m));
                lemma_fp_mont_hom_roundtrip(0, spec_u64x4_val(qy_m));
                lemma_jac_vals_z1(qx, qy);
                assert(spec_on_p256_mont64(&q_jac));
                assert(spec_mont64_to_affine(&q_jac) == q_aff);
                lemma_fp_mont_hom_eq(spec_u64x4_val(&z1_red), 0);
                if z1 == 0 {
                    assert(p1_zero == 1u64);
                } else {
                    assert(p1_zero == 0u64);
                    lemma_mod_small_int(1, pi);
                    lemma_mod_small_int(x1 as int, pi);
                    lemma_mod_small_int(y1 as int, pi);
                    lemma_mod_small_int(z1 as int, pi);
                    assert(1nat * 1nat == 1nat && x1 * 1 == x1 && y1 * 1 == y1 && z1 * 1 == z1);

                    lemma_fp_mont_hom_mul(spec_u64x4_val(&z1_red), spec_u64x4_val(&z1_red), spec_u64x4_val(&z1z1));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&qx_red), spec_u64x4_val(&z1z1), spec_u64x4_val(&u2));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&z1_red), spec_u64x4_val(&z1z1), spec_u64x4_val(&z1_cub));
                    lemma_fp_mont_hom_mul(spec_u64x4_val(&qy_red), spec_u64x4_val(&z1_cub), spec_u64x4_val(&s2));
                    lemma_fp_mont_hom_eq(spec_u64x4_val(&u1), spec_u64x4_val(&u2));
                    lemma_fp_mont_hom_eq(spec_u64x4_val(&s1), spec_u64x4_val(&s2));

                    let vu1 = spec_fp_from_mont(spec_u64x4_val(&u1));
                    let vu2 = spec_fp_from_mont(spec_u64x4_val(&u2));
                    let vs1 = spec_fp_from_mont(spec_u64x4_val(&s1));
                    let vs2 = spec_fp_from_mont(spec_u64x4_val(&s2));
                    lemma_jacobian_add_u_s_iff(x1, y1, z1, qx, qy, 1, vu1, vu2, vs1, vs2);

                    if vu1 == vu2 {
                        assert(u_eq == 1u64);
                        if vs1 == vs2 {
                            assert(s_eq == 1u64);
                        } else {
                            assert(s_eq == 0u64);
                        }
                    } else {
                        assert(u_eq == 0u64);
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&u2), spec_u64x4_val(&u1), spec_u64x4_val(&h));
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&s2), spec_u64x4_val(&s1), spec_u64x4_val(&r));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&h), spec_u64x4_val(&h), spec_u64x4_val(&hh));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&h), spec_u64x4_val(&hh), spec_u64x4_val(&hhh));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&u1), spec_u64x4_val(&hh), spec_u64x4_val(&u1_hh));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&r), spec_u64x4_val(&r), spec_u64x4_val(&r2));
                        lemma_fp_mont_hom_add(spec_u64x4_val(&u1_hh), spec_u64x4_val(&u1_hh));
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&r2), spec_u64x4_val(&hhh), spec_u64x4_val(&x3_tmp));
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&x3_tmp), spec_u64x4_val(&two_u1_hh), spec_u64x4_val(&x3));
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&u1_hh), spec_u64x4_val(&x3), spec_u64x4_val(&u1_hh_minus_x3));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&r), spec_u64x4_val(&u1_hh_minus_x3), spec_u64x4_val(&r_term));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&s1), spec_u64x4_val(&hhh), spec_u64x4_val(&s1_hhh));
                        lemma_fp_mont_hom_sub(spec_u64x4_val(&r_term), spec_u64x4_val(&s1_hhh), spec_u64x4_val(&y3));
                        lemma_fp_mont_hom_mul(spec_u64x4_val(&z1_red), spec_u64x4_val(&h), spec_u64x4_val(&z3));

                        let vh = spec_fp_from_mont(spec_u64x4_val(&h));
                        let vr = spec_fp_from_mont(spec_u64x4_val(&r));
                        let vhh = spec_fp_from_mont(spec_u64x4_val(&hh));
                        let vhhh = spec_fp_from_mont(spec_u64x4_val(&hhh));
                        let vx3 = spec_fp_from_mont(spec_u64x4_val(&x3));
                        let vy3 = spec_fp_from_mont(spec_u64x4_val(&y3));
                        let vz3 = spec_fp_from_mont(spec_u64x4_val(&z3));

                        lemma_jacobian_add_wire_xy3(
                            vu1,
                            vs1,
                            vr,
                            vhh,
                            vhhh,
                            spec_fp_from_mont(spec_u64x4_val(&u1_hh)),
                            spec_fp_from_mont(spec_u64x4_val(&r2)),
                            spec_fp_from_mont(spec_u64x4_val(&two_u1_hh)),
                            spec_fp_from_mont(spec_u64x4_val(&x3_tmp)),
                            vx3,
                            spec_fp_from_mont(spec_u64x4_val(&u1_hh_minus_x3)),
                            spec_fp_from_mont(spec_u64x4_val(&r_term)),
                            spec_fp_from_mont(spec_u64x4_val(&s1_hhh)),
                            vy3,
                        );
                        lemma_jacobian_add_distinct(
                            x1, y1, z1, qx, qy, 1, vu1, vu2, vs1, vs2, vh, vr, vhh, vhhh, vx3, vy3, vz3,
                        );
                    }
                }
            }
        }
    }
    out
}


} // verus!
