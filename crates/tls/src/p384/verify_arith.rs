//! NIST P-384 12-limb CIOS Montgomery field and scalar arithmetic.

use vstd::prelude::*;

use crate::math::{mul_u32_to_u64, split_u64_lo_hi};
use crate::sha256::read_u32_be;

verus! {

#[cfg(verus_only)]
use crate::math::{lemma_be_bytes_word_step, lemma_cancel_r_mod, lemma_mod_congruent_eq, lemma_mod_small_int, lemma_mont_mixed_eval, lemma_mont_to_eval, lemma_u256_prefix_bound, lemma_u256_prefix_frame, lemma_u256_prefix_injective, lemma_u256_prefix_step, lemma_u256_prefix_zero_iff, spec_be_bytes_prefix, spec_pow32, spec_u256_prefix};


// ===========================================================================
// 2. Fast 12-Limb CIOS Montgomery NIST P-384 (`secp384r1`) ECDSA Verification
// ===========================================================================

/// 384-bit unsigned integer in little-endian 32-bit limbs (`limb[0]` = LSB, `limb[11]` = MSB).
pub type U384 = [u32; 12];

pub open spec fn pow_384() -> nat {
    spec_pow32(12)
}

pub open spec fn spec_u384_val(a: &U384) -> nat {
    spec_u256_prefix(a@, 12)
}

pub open spec fn spec_be48_val(b: &[u8; 48]) -> nat {
    spec_be_bytes_prefix(b@, 48)
}

pub open spec fn spec_p384_p_limbs() -> U384 {
    [
        0xffffffff, 0x00000000, 0x00000000, 0xffffffff,
        0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub open spec fn spec_p384_b_limbs() -> U384 {
    [
        0xd3ec2aef, 0x2a85c8ed, 0x8a2ed19d, 0xc656398d,
        0x5013875a, 0x0314088f, 0xfe814112, 0x181d9c6e,
        0xe3f82d19, 0x988e056b, 0xe23ee7e4, 0xb3312fa7,
    ]
}

pub open spec fn spec_p384_n_limbs() -> U384 {
    [
        0xccc52973, 0xecec196a, 0x48b0a77a, 0x581a0db2,
        0xf4372ddf, 0xc7634d81, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub open spec fn spec_p384_r2_mod_p_limbs() -> U384 {
    [
        0x00000001, 0xfffffffe, 0x00000000, 0x00000002,
        0x00000000, 0xfffffffe, 0x00000000, 0x00000002,
        0x00000001, 0x00000000, 0x00000000, 0x00000000,
    ]
}

pub open spec fn spec_p384_r2_mod_n_limbs() -> U384 {
    [
        0x19b409a9, 0x2d319b24, 0xdf1aa419, 0xff3d81e5,
        0xfcb82947, 0xbc3e483a, 0x4aab1cc5, 0xd40d4917,
        0x28266895, 0x3fb05b7a, 0x2b39bf21, 0x0c84ee01,
    ]
}

pub open spec fn spec_p384_p_minus_2_limbs() -> U384 {
    [
        0xfffffffd, 0x00000000, 0x00000000, 0xffffffff,
        0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub open spec fn spec_p384_n_minus_2_limbs() -> U384 {
    [
        0xccc52971, 0xecec196a, 0x48b0a77a, 0x581a0db2,
        0xf4372ddf, 0xc7634d81, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub open spec fn spec_p384_gx_limbs() -> U384 {
    [
        0x72760ab7, 0x3a545e38, 0xbf55296c, 0x5502f25d,
        0x82542a38, 0x59f741e0, 0x8ba79b98, 0x6e1d3b62,
        0xf320ad74, 0x8eb1c71e, 0xbe8b0537, 0xaa87ca22,
    ]
}

pub open spec fn spec_p384_gy_limbs() -> U384 {
    [
        0x90ea0e5f, 0x7a431d7c, 0x1d7e819d, 0x0a60b1ce,
        0xb5f0b8c0, 0xe9da3113, 0x289a147c, 0xf8f41dbd,
        0x9292dc29, 0x5d9e98bf, 0x96262c6f, 0x3617de4a,
    ]
}

pub open spec fn spec_p384_rinv_mod_p_limbs() -> U384 {
    [
        0x00000006, 0xffffffe1, 0xffffffd8, 0xffffffeb,
        0xfffffffd, 0xfffffffb, 0xfffffffa, 0xfffffffc,
        0x00000002, 0x0000000c, 0x00000014, 0x00000014,
    ]
}

pub open spec fn spec_p384_p() -> nat {
    spec_u384_val(&spec_p384_p_limbs())
}

pub open spec fn spec_p384_b() -> nat {
    spec_u384_val(&spec_p384_b_limbs())
}

pub open spec fn spec_p384_n() -> nat {
    spec_u384_val(&spec_p384_n_limbs())
}

pub open spec fn spec_p384_gx() -> nat {
    spec_u384_val(&spec_p384_gx_limbs())
}

pub open spec fn spec_p384_gy() -> nat {
    spec_u384_val(&spec_p384_gy_limbs())
}

pub open spec fn spec_p384_rinv_mod_p() -> nat {
    spec_u384_val(&spec_p384_rinv_mod_p_limbs())
}

/// Canonical Montgomery-to-standard conversion `(xm * 2^-384) mod p`.
#[verifier::opaque]
pub open spec fn spec_p384_unmont(xm: nat) -> nat {
    (xm * spec_p384_rinv_mod_p()) % spec_p384_p()
}

/// Mathematical affine point membership on NIST P-384: `x < p`, `y < p`, and
/// `y^2 == x^3 - 3x + b (mod p)`.
pub open spec fn spec_on_p384_affine(x: nat, y: nat) -> bool {
    let p = spec_p384_p();
    x < p && y < p
        && ((y * y) % p) == ((x * x * x + ((p - 3) as nat) * x + spec_p384_b()) % p)
}

pub open spec fn spec_u384_mont_params_ok(m: &U384, m0_inv: u32) -> bool {
    spec_u384_val(m) > 0
        && (((m@[0] as nat) * (m0_inv as nat) + 1) % 0x1_0000_0000) == 0
}

pub fn p384_p() -> (out: U384)
    ensures
        out == spec_p384_p_limbs(),
{
    [
        0xffffffff, 0x00000000, 0x00000000, 0xffffffff,
        0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub fn p384_p_minus_2() -> (out: U384)
    ensures
        out == spec_p384_p_minus_2_limbs(),
{
    [
        0xfffffffd, 0x00000000, 0x00000000, 0xffffffff,
        0xfffffffe, 0xffffffff, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub fn p384_b() -> (out: U384)
    ensures
        out == spec_p384_b_limbs(),
{
    [
        0xd3ec2aef, 0x2a85c8ed, 0x8a2ed19d, 0xc656398d,
        0x5013875a, 0x0314088f, 0xfe814112, 0x181d9c6e,
        0xe3f82d19, 0x988e056b, 0xe23ee7e4, 0xb3312fa7,
    ]
}

pub fn p384_n() -> (out: U384)
    ensures
        out == spec_p384_n_limbs(),
{
    [
        0xccc52973, 0xecec196a, 0x48b0a77a, 0x581a0db2,
        0xf4372ddf, 0xc7634d81, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub fn p384_n_minus_2() -> (out: U384)
    ensures
        out == spec_p384_n_minus_2_limbs(),
{
    [
        0xccc52971, 0xecec196a, 0x48b0a77a, 0x581a0db2,
        0xf4372ddf, 0xc7634d81, 0xffffffff, 0xffffffff,
        0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff,
    ]
}

pub fn p384_r2_mod_p() -> (out: U384)
    ensures
        out == spec_p384_r2_mod_p_limbs(),
{
    [
        0x00000001, 0xfffffffe, 0x00000000, 0x00000002,
        0x00000000, 0xfffffffe, 0x00000000, 0x00000002,
        0x00000001, 0x00000000, 0x00000000, 0x00000000,
    ]
}

pub fn p384_r2_mod_n() -> (out: U384)
    ensures
        out == spec_p384_r2_mod_n_limbs(),
{
    [
        0x19b409a9, 0x2d319b24, 0xdf1aa419, 0xff3d81e5,
        0xfcb82947, 0xbc3e483a, 0x4aab1cc5, 0xd40d4917,
        0x28266895, 0x3fb05b7a, 0x2b39bf21, 0x0c84ee01,
    ]
}

pub fn p384_gx() -> (out: U384)
    ensures
        out == spec_p384_gx_limbs(),
{
    [
        0x72760ab7, 0x3a545e38, 0xbf55296c, 0x5502f25d,
        0x82542a38, 0x59f741e0, 0x8ba79b98, 0x6e1d3b62,
        0xf320ad74, 0x8eb1c71e, 0xbe8b0537, 0xaa87ca22,
    ]
}

pub fn p384_gy() -> (out: U384)
    ensures
        out == spec_p384_gy_limbs(),
{
    [
        0x90ea0e5f, 0x7a431d7c, 0x1d7e819d, 0x0a60b1ce,
        0xb5f0b8c0, 0xe9da3113, 0x289a147c, 0xf8f41dbd,
        0x9292dc29, 0x5d9e98bf, 0x96262c6f, 0x3617de4a,
    ]
}

pub(crate) proof fn lemma_u384_val_bound(a: &U384)
    ensures
        spec_u384_val(a) < pow_384(),
{
    lemma_u256_prefix_bound(a@, 12);
}

pub(crate) proof fn lemma_u384_expand_12(a: Seq<u32>)
    requires
        a.len() == 12,
    ensures
        spec_u256_prefix(a, 12)
            == (a[0] as nat)
                + (a[1] as nat) * 0x1_0000_0000
                + (a[2] as nat) * 0x1_0000_0000_0000_0000
                + (a[3] as nat) * 0x1_0000_0000_0000_0000_0000_0000
                + (a[4] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[5] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[6] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[7] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[8] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[9] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[10] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000
                + (a[11] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
{
    assert(spec_pow32(0) == 1);
    assert(spec_pow32(1) == 0x1_0000_0000);
    assert(spec_pow32(2) == 0x1_0000_0000_0000_0000);
    assert(spec_pow32(3) == 0x1_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(4) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(5) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(6) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(7) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(8) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(9) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(10) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_pow32(11) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000);
    assert(spec_u256_prefix(a, 0) == 0);
    lemma_u256_prefix_step(a, 0);
    lemma_u256_prefix_step(a, 1);
    lemma_u256_prefix_step(a, 2);
    lemma_u256_prefix_step(a, 3);
    lemma_u256_prefix_step(a, 4);
    lemma_u256_prefix_step(a, 5);
    lemma_u256_prefix_step(a, 6);
    lemma_u256_prefix_step(a, 7);
    lemma_u256_prefix_step(a, 8);
    lemma_u256_prefix_step(a, 9);
    lemma_u256_prefix_step(a, 10);
    lemma_u256_prefix_step(a, 11);
}

proof fn lemma_sq_invertible_mod_m(p: nat, u: nat, k: nat, m: nat) -> (res: (nat, nat))
    requires
        p * u == k * m + 1,
    ensures
        (p * p) * res.0 == res.1 * m + 1,
{
    let u2 = u * u;
    let pu = p * u;
    let p_u2 = p * u2;
    let k2 = k * k * m + 2 * k;
    assert(pu * u == p_u2) by (nonlinear_arith)
        requires
            pu == p * u,
            u2 == u * u,
            p_u2 == p * u2,
    ;
    assert((p * p) * u2 == pu * pu) by (nonlinear_arith)
        requires
            pu == p * u,
            pu * u == p_u2,
            p_u2 == p * u2,
    ;
    assert((k * m + 1) * (k * m + 1) == k2 * m + 1) by (nonlinear_arith)
        requires
            k2 == k * k * m + 2 * k,
    ;
    (u2, k2)
}

proof fn lemma_pow32_invertible_mod_odd(m: nat, limbs: nat) -> (res: (nat, nat))
    requires
        m > 1,
        m % 2 == 1,
    ensures
        spec_pow32(limbs) * res.0 == res.1 * m + 1,
    decreases limbs,
{
    if limbs == 0 {
        assert(spec_pow32(0) == 1);
        assert(1nat * 1nat == 0nat * m + 1);
        (1nat, 0nat)
    } else {
        let (u_prev, k_prev) = lemma_pow32_invertible_mod_odd(m, (limbs - 1) as nat);
        let u0: nat = (m + 1) / 2;
        assert(2 * u0 == 1 * m + 1) by (nonlinear_arith)
            requires
                m % 2 == 1,
                u0 == (m + 1) / 2,
        ;
        let (u1, k1) = lemma_sq_invertible_mod_m(2, u0, 1, m);
        let (u2, k2) = lemma_sq_invertible_mod_m(4, u1, k1, m);
        let (u3, k3) = lemma_sq_invertible_mod_m(16, u2, k2, m);
        let (u4, k4) = lemma_sq_invertible_mod_m(256, u3, k3, m);
        let (u5, k5) = lemma_sq_invertible_mod_m(65536, u4, k4, m);
        assert(65536nat * 65536nat == 0x1_0000_0000nat) by (compute_only);
        let p_prev = spec_pow32((limbs - 1) as nat);
        let u_out = u5 * u_prev;
        let k_out = k5 * k_prev * m + k5 + k_prev;
        assert((0x1_0000_0000nat * p_prev) * u_out == (0x1_0000_0000nat * u5) * (p_prev * u_prev))
            by (nonlinear_arith)
            requires
                u_out == u5 * u_prev,
        ;
        assert((k5 * m + 1) * (k_prev * m + 1) == k_out * m + 1) by (nonlinear_arith)
            requires
                k_out == k5 * k_prev * m + k5 + k_prev,
        ;
        (u_out, k_out)
    }
}

pub(crate) proof fn lemma_p384_constants_facts()
    ensures
        spec_p384_p() > 3,
        spec_p384_p() % 2 == 1,
        spec_p384_b() < spec_p384_p(),
        spec_p384_n() > 3,
        spec_p384_n() % 2 == 1,
        spec_p384_n() < spec_p384_p(),
        pow_384() < 2 * spec_p384_p(),
        pow_384() < 2 * spec_p384_n(),
        spec_u384_mont_params_ok(&spec_p384_p_limbs(), 1u32),
        spec_u384_mont_params_ok(&spec_p384_n_limbs(), 0xe88f_dc45u32),
        spec_u384_val(&spec_p384_r2_mod_p_limbs()) < spec_p384_p(),
        spec_u384_val(&spec_p384_r2_mod_p_limbs()) == (pow_384() * pow_384()) % spec_p384_p(),
        spec_u384_val(&spec_p384_r2_mod_n_limbs()) < spec_p384_n(),
        spec_u384_val(&spec_p384_r2_mod_n_limbs()) == (pow_384() * pow_384()) % spec_p384_n(),
        spec_u384_val(&spec_p384_p_minus_2_limbs()) == (spec_p384_p() - 2) as nat,
        spec_u384_val(&spec_p384_n_minus_2_limbs()) == (spec_p384_n() - 2) as nat,
        spec_p384_gx() < spec_p384_p(),
        spec_p384_gy() < spec_p384_p(),
        spec_p384_rinv_mod_p() < spec_p384_p(),
        pow_384() * spec_p384_rinv_mod_p()
            == ((pow_384() * spec_p384_rinv_mod_p()) / spec_p384_p()) * spec_p384_p() + 1,
{
    assert(
        spec_p384_p() > 3
        && spec_p384_p() % 2 == 1
        && spec_p384_b() < spec_p384_p()
        && spec_p384_n() > 3
        && spec_p384_n() % 2 == 1
        && spec_p384_n() < spec_p384_p()
        && pow_384() < 2 * spec_p384_p()
        && pow_384() < 2 * spec_p384_n()
        && (((spec_p384_p_limbs()@[0] as nat) * 1nat + 1) % 0x1_0000_0000) == 0
        && (((spec_p384_n_limbs()@[0] as nat) * (0xe88f_dc45u32 as nat) + 1) % 0x1_0000_0000) == 0
        && spec_u384_val(&spec_p384_r2_mod_p_limbs()) < spec_p384_p()
        && spec_u384_val(&spec_p384_r2_mod_p_limbs()) == (pow_384() * pow_384()) % spec_p384_p()
        && spec_u384_val(&spec_p384_r2_mod_n_limbs()) < spec_p384_n()
        && spec_u384_val(&spec_p384_r2_mod_n_limbs()) == (pow_384() * pow_384()) % spec_p384_n()
        && spec_u384_val(&spec_p384_p_minus_2_limbs()) == (spec_p384_p() - 2) as nat
        && spec_u384_val(&spec_p384_n_minus_2_limbs()) == (spec_p384_n() - 2) as nat
        && spec_p384_gx() < spec_p384_p()
        && spec_p384_gy() < spec_p384_p()
        && spec_p384_rinv_mod_p() < spec_p384_p()
        && pow_384() * spec_p384_rinv_mod_p()
            == ((pow_384() * spec_p384_rinv_mod_p()) / spec_p384_p()) * spec_p384_p() + 1
    ) by (compute_only);
}

/// Proof that the NIST P-384 generator `(G_x, G_y)` lies on the curve `y^2 == x^3 - 3x + b (mod p)`.
pub proof fn lemma_p384_basepoint_on_curve()
    ensures
        spec_on_p384_affine(
            spec_u384_val(&spec_p384_gx_limbs()),
            spec_u384_val(&spec_p384_gy_limbs()),
        ),
{
    assert(spec_on_p384_affine(
        spec_u384_val(&spec_p384_gx_limbs()),
        spec_u384_val(&spec_p384_gy_limbs()),
    )) by (compute_only);
}

pub(crate) proof fn lemma_p384_unmont_bound(xm: nat)
    ensures
        spec_p384_unmont(xm) < spec_p384_p(),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants_facts();
    vstd::arithmetic::div_mod::lemma_mod_bound(
        (xm * spec_p384_rinv_mod_p()) as int,
        spec_p384_p() as int,
    );
}

pub(crate) proof fn lemma_p384_unmont_roundtrip(x: nat)
    ensures
        spec_p384_unmont((x * pow_384()) % spec_p384_p()) == x % spec_p384_p(),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    let k = (r * rinv) / p;
    let xi = x as int;
    let ri = r as int;
    let rinvi = rinv as int;
    let ki = k as int;
    let xm = (x * r) % p;
    vstd::arithmetic::div_mod::lemma_mod_bound(xi * ri, pi);
    assert((xm as int) == (xi * ri) % pi);
    assert(((xm * rinv) as int) == (xm as int) * rinvi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(xi * ri, rinvi, pi);
    assert((xi * ri) * rinvi - xi == (xi * ki) * pi) by (nonlinear_arith)
        requires
            ri * rinvi == ki * pi + 1,
    ;
    lemma_mod_congruent_eq(xi, (xi * ri) * rinvi, xi * ki, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(xi, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((xm * rinv) as int, pi);
}

pub(crate) proof fn lemma_p384_mont_unmont_roundtrip(xm: nat)
    ensures
        (spec_p384_unmont(xm) * pow_384()) % spec_p384_p() == xm % spec_p384_p(),
{
    reveal(spec_p384_unmont);
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    let r = pow_384();
    let rinv = spec_p384_rinv_mod_p();
    let k = (r * rinv) / p;
    let xmi = xm as int;
    let ri = r as int;
    let rinvi = rinv as int;
    let ki = k as int;
    let u = spec_p384_unmont(xm);
    vstd::arithmetic::div_mod::lemma_mod_bound(xmi * rinvi, pi);
    assert((u as int) == (xmi * rinvi) % pi);
    assert(((u * r) as int) == (u as int) * ri);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(xmi * rinvi, ri, pi);
    assert((xmi * rinvi) * ri - xmi == (xmi * ki) * pi) by (nonlinear_arith)
        requires
            ri * rinvi == ki * pi + 1,
    ;
    lemma_mod_congruent_eq(xmi, (xmi * rinvi) * ri, xmi * ki, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(xmi, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound((u * r) as int, pi);
}

pub fn u384_zero() -> (z: U384)
    ensures
        spec_u384_val(&z) == 0,
{
    let z = [0u32; 12];
    proof {
        lemma_u256_prefix_zero_iff(z@, 12);
    }
    z
}

pub fn u384_one() -> (one: U384)
    ensures
        spec_u384_val(&one) == 1,
{
    let one: U384 = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    proof {
        lemma_u384_expand_12(one@);
    }
    one
}

pub fn u384_is_zero(a: &U384) -> (z: bool)
    ensures
        z <==> (spec_u384_val(a) == 0),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            (acc == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == 0u32),
        decreases 12 - i,
    {
        let prev = acc;
        let ai = a[i];
        assert(((prev | ai) == 0u32) <==> (prev == 0u32 && ai == 0u32)) by (bit_vector);
        acc = prev | ai;
        i += 1;
    }
    proof {
        lemma_u256_prefix_zero_iff(a@, 12);
    }
    acc == 0
}

pub fn u384_eq(a: &U384, b: &U384) -> (eq: bool)
    ensures
        eq <==> (spec_u384_val(a) == spec_u384_val(b)),
{
    let mut diff: u32 = 0;
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            (diff == 0u32) <==> (forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k]),
        decreases 12 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        assert(((prev | (ai ^ bi)) == 0u32) <==> (prev == 0u32 && ai == bi)) by (bit_vector);
        diff = prev | (ai ^ bi);
        i += 1;
    }
    proof {
        lemma_u256_prefix_injective(a@, b@, 12);
    }
    diff == 0
}

#[verifier::rlimit(30)]
pub fn u384_from_be_bytes(b: &[u8; 48]) -> (out: U384)
    ensures
        spec_u384_val(&out) == spec_be48_val(b),
{
    let mut out = [0u32; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int|
                12 - i <= j < 12
                    ==> (#[trigger] out@[j] as nat)
                        == (b@[(11 - j) * 4] as nat) * 0x100_0000
                            + (b@[(11 - j) * 4 + 1] as nat) * 0x1_0000
                            + (b@[(11 - j) * 4 + 2] as nat) * 0x100
                            + (b@[(11 - j) * 4 + 3] as nat),
        decreases 12 - i,
    {
        out[11 - i] = read_u32_be(b, i * 4);
        i += 1;
    }
    proof {
        lemma_u384_expand_12(out@);
        assert(spec_be_bytes_prefix(b@, 0) == 0);
        lemma_be_bytes_word_step(b@, 0);
        lemma_be_bytes_word_step(b@, 4);
        lemma_be_bytes_word_step(b@, 8);
        lemma_be_bytes_word_step(b@, 12);
        lemma_be_bytes_word_step(b@, 16);
        lemma_be_bytes_word_step(b@, 20);
        lemma_be_bytes_word_step(b@, 24);
        lemma_be_bytes_word_step(b@, 28);
        lemma_be_bytes_word_step(b@, 32);
        lemma_be_bytes_word_step(b@, 36);
        lemma_be_bytes_word_step(b@, 40);
        lemma_be_bytes_word_step(b@, 44);
        assert((out@[11] as nat) == (b@[0] as nat) * 0x100_0000 + (b@[1] as nat) * 0x1_0000 + (b@[2] as nat) * 0x100 + (b@[3] as nat));
        assert((out@[10] as nat) == (b@[4] as nat) * 0x100_0000 + (b@[5] as nat) * 0x1_0000 + (b@[6] as nat) * 0x100 + (b@[7] as nat));
        assert((out@[9] as nat) == (b@[8] as nat) * 0x100_0000 + (b@[9] as nat) * 0x1_0000 + (b@[10] as nat) * 0x100 + (b@[11] as nat));
        assert((out@[8] as nat) == (b@[12] as nat) * 0x100_0000 + (b@[13] as nat) * 0x1_0000 + (b@[14] as nat) * 0x100 + (b@[15] as nat));
        assert((out@[7] as nat) == (b@[16] as nat) * 0x100_0000 + (b@[17] as nat) * 0x1_0000 + (b@[18] as nat) * 0x100 + (b@[19] as nat));
        assert((out@[6] as nat) == (b@[20] as nat) * 0x100_0000 + (b@[21] as nat) * 0x1_0000 + (b@[22] as nat) * 0x100 + (b@[23] as nat));
        assert((out@[5] as nat) == (b@[24] as nat) * 0x100_0000 + (b@[25] as nat) * 0x1_0000 + (b@[26] as nat) * 0x100 + (b@[27] as nat));
        assert((out@[4] as nat) == (b@[28] as nat) * 0x100_0000 + (b@[29] as nat) * 0x1_0000 + (b@[30] as nat) * 0x100 + (b@[31] as nat));
        assert((out@[3] as nat) == (b@[32] as nat) * 0x100_0000 + (b@[33] as nat) * 0x1_0000 + (b@[34] as nat) * 0x100 + (b@[35] as nat));
        assert((out@[2] as nat) == (b@[36] as nat) * 0x100_0000 + (b@[37] as nat) * 0x1_0000 + (b@[38] as nat) * 0x100 + (b@[39] as nat));
        assert((out@[1] as nat) == (b@[40] as nat) * 0x100_0000 + (b@[41] as nat) * 0x1_0000 + (b@[42] as nat) * 0x100 + (b@[43] as nat));
        assert((out@[0] as nat) == (b@[44] as nat) * 0x100_0000 + (b@[45] as nat) * 0x1_0000 + (b@[46] as nat) * 0x100 + (b@[47] as nat));
        assert(spec_pow32(1) == 0x1_0000_0000) by (compute_only);
        assert(spec_pow32(2) == 0x1_0000_0000 * spec_pow32(1));
        assert(spec_pow32(3) == 0x1_0000_0000 * spec_pow32(2));
        assert(spec_pow32(4) == 0x1_0000_0000 * spec_pow32(3));
        assert(spec_pow32(5) == 0x1_0000_0000 * spec_pow32(4));
        assert(spec_pow32(6) == 0x1_0000_0000 * spec_pow32(5));
        assert(spec_pow32(7) == 0x1_0000_0000 * spec_pow32(6));
        assert(spec_pow32(8) == 0x1_0000_0000 * spec_pow32(7));
        assert(spec_pow32(9) == 0x1_0000_0000 * spec_pow32(8));
        assert(spec_pow32(10) == 0x1_0000_0000 * spec_pow32(9));
        assert(spec_pow32(11) == 0x1_0000_0000 * spec_pow32(10));
    }
    out
}

pub fn u384_add_raw(a: &U384, b: &U384) -> (res: (U384, u64))
    ensures
        res.1 <= 1,
        spec_u384_val(&res.0) + (res.1 as nat) * pow_384()
            == spec_u384_val(a) + spec_u384_val(b),
{
    let mut out = [0u32; 12];
    let mut carry: u64 = 0;
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            carry <= 1,
            spec_u256_prefix(out@, i as nat) + (carry as nat) * spec_pow32(i as nat)
                == spec_u256_prefix(a@, i as nat) + spec_u256_prefix(b@, i as nat),
        decreases 12 - i,
    {
        let ghost prev_out = out@;
        let prev_c = carry;
        let ai = a[i];
        let bi = b[i];
        let s: u64 = (ai as u64) + (bi as u64) + prev_c;
        let (lo, hi) = split_u64_lo_hi(s);
        assert(hi <= 1u64) by (nonlinear_arith)
            requires
                s <= 0x1_ffff_ffffu64,
                (lo as nat) + (hi as nat) * 0x1_0000_0000 == (s as nat),
        ;
        out[i] = lo;
        carry = hi;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            lemma_u256_prefix_step(out@, i as nat);
            lemma_u256_prefix_step(a@, i as nat);
            lemma_u256_prefix_step(b@, i as nat);
            let p = spec_pow32(i as nat);
            let p_next = spec_pow32((i + 1) as nat);
            assert(p_next == 0x1_0000_0000 * p);
            let lo_n = lo as nat;
            let hi_n = hi as nat;
            let ai_n = ai as nat;
            let bi_n = bi as nat;
            let pc_n = prev_c as nat;
            assert(lo_n * p + hi_n * p_next == ai_n * p + bi_n * p + pc_n * p)
                by (nonlinear_arith)
                requires
                    lo_n + hi_n * 0x1_0000_0000 == ai_n + bi_n + pc_n,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    (out, carry)
}

pub fn u384_sub_raw(a: &U384, b: &U384) -> (res: (U384, u64))
    ensures
        res.1 <= 1,
        spec_u384_val(&res.0) + spec_u384_val(b)
            == spec_u384_val(a) + (res.1 as nat) * pow_384(),
        (res.1 == 0) <==> (spec_u384_val(a) >= spec_u384_val(b)),
{
    let mut out = [0u32; 12];
    let mut borrow: u64 = 0;
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            borrow <= 1,
            spec_u256_prefix(out@, i as nat) + spec_u256_prefix(b@, i as nat)
                == spec_u256_prefix(a@, i as nat) + (borrow as nat) * spec_pow32(i as nat),
        decreases 12 - i,
    {
        let ghost prev_out = out@;
        let prev_b = borrow;
        let ai = a[i];
        let bi = b[i];
        let lhs: u64 = (ai as u64) + 0x1_0000_0000u64;
        let rhs: u64 = (bi as u64) + prev_b;
        let d: u64 = lhs - rhs;
        let (lo, hi) = split_u64_lo_hi(d);
        assert(hi <= 1u64) by (nonlinear_arith)
            requires
                d <= 0x1_ffff_ffffu64,
                (lo as nat) + (hi as nat) * 0x1_0000_0000 == (d as nat),
        ;
        out[i] = lo;
        borrow = 1u64 - hi;
        proof {
            lemma_u256_prefix_frame(prev_out, out@, i as nat);
            lemma_u256_prefix_step(out@, i as nat);
            lemma_u256_prefix_step(a@, i as nat);
            lemma_u256_prefix_step(b@, i as nat);
            let p = spec_pow32(i as nat);
            let p_next = spec_pow32((i + 1) as nat);
            assert(p_next == 0x1_0000_0000 * p);
            let lo_n = lo as nat;
            let nb_n = borrow as nat;
            let ai_n = ai as nat;
            let bi_n = bi as nat;
            let pb_n = prev_b as nat;
            let hi_n = hi as nat;
            assert(lo_n + (1 - nb_n) * 0x1_0000_0000 + bi_n + pb_n == ai_n + 0x1_0000_0000)
                by (nonlinear_arith)
                requires
                    nb_n == 1 - hi_n,
                    hi_n <= 1,
                    lo_n + hi_n * 0x1_0000_0000 == (ai_n + 0x1_0000_0000) - (bi_n + pb_n),
                    bi_n + pb_n <= 0x1_0000_0000,
            ;
            assert(lo_n * p + bi_n * p + pb_n * p == ai_n * p + nb_n * p_next)
                by (nonlinear_arith)
                requires
                    lo_n + (1 - nb_n) * 0x1_0000_0000 + bi_n + pb_n == ai_n + 0x1_0000_0000,
                    nb_n <= 1,
                    p_next == 0x1_0000_0000 * p,
            ;
        }
        i += 1;
    }
    proof {
        lemma_u384_val_bound(&out);
        lemma_u384_val_bound(a);
        lemma_u384_val_bound(b);
        assert(0nat * pow_384() == 0 && 1nat * pow_384() == pow_384());
    }
    (out, borrow)
}

/// @ct_contract(id = U384ReduceOnce, exit_pub(sret))
pub fn u384_reduce_once(a: &U384, m: &U384) -> (out: U384)
    ensures
        (spec_u384_val(m) > 0 && spec_u384_val(a) < 2 * spec_u384_val(m))
            ==> (spec_u384_val(&out) < spec_u384_val(m)
                && spec_u384_val(&out) == spec_u384_val(a) % spec_u384_val(m)),
{
    let (diff, borrow) = u384_sub_raw(a, m);
    let out = if borrow == 0 { diff } else { *a };
    proof {
        let av = spec_u384_val(a) as int;
        let mv = spec_u384_val(m) as int;
        if mv > 0 && av < 2 * mv {
            if borrow == 0 {
                lemma_mod_small_int(av - mv, mv);
                lemma_mod_congruent_eq(av - mv, av, 1, mv);
            } else {
                lemma_mod_small_int(av, mv);
            }
        }
    }
    out
}

/// @ct_contract(id = U384AddMod, alias(a, b), nonvol = m3_param, exit_pub(sret))
pub fn u384_add_mod(a: &U384, b: &U384, m: &U384) -> (out: U384)
    ensures
        (spec_u384_val(m) > 0
            && spec_u384_val(a) < spec_u384_val(m)
            && spec_u384_val(b) < spec_u384_val(m))
            ==> (spec_u384_val(&out) < spec_u384_val(m)
                && spec_u384_val(&out) == (spec_u384_val(a) + spec_u384_val(b)) % spec_u384_val(m)),
{
    let (sum, carry) = u384_add_raw(a, b);
    let (diff, borrow) = u384_sub_raw(&sum, m);
    let out = if carry != 0 || borrow == 0 { diff } else { sum };
    proof {
        lemma_u384_val_bound(m);
        let av = spec_u384_val(a) as int;
        let bv = spec_u384_val(b) as int;
        let mv = spec_u384_val(m) as int;
        let sv = spec_u384_val(&sum) as int;
        let dv = spec_u384_val(&diff) as int;
        let p = pow_384() as int;
        if mv > 0 && av < mv && bv < mv {
            if av + bv < mv {
                assert(carry == 0 && borrow == 1 && sv == av + bv);
                lemma_mod_small_int(av + bv, mv);
            } else {
                if carry == 0 {
                    assert(borrow == 0 && dv == av + bv - mv);
                } else {
                    assert(carry == 1);
                    assert((1 as nat) * pow_384() == pow_384());
                    assert(sv == av + bv - p && borrow == 1 && dv == av + bv - mv);
                }
                lemma_mod_small_int(av + bv - mv, mv);
                lemma_mod_congruent_eq(av + bv - mv, av + bv, 1, mv);
            }
        }
    }
    out
}

/// @ct_contract(id = U384SubMod, nonvol = m3_param, exit_pub(sret))
pub fn u384_sub_mod(a: &U384, b: &U384, m: &U384) -> (out: U384)
    ensures
        (spec_u384_val(m) > 0
            && spec_u384_val(a) < spec_u384_val(m)
            && spec_u384_val(b) < spec_u384_val(m))
            ==> (spec_u384_val(&out) < spec_u384_val(m)
                && (spec_u384_val(&out) + spec_u384_val(b)) % spec_u384_val(m)
                    == spec_u384_val(a)),
{
    let (diff, borrow) = u384_sub_raw(a, b);
    let out = if borrow != 0 {
        let (sum, _c) = u384_add_raw(&diff, m);
        proof {
            lemma_u384_val_bound(m);
            lemma_u384_val_bound(&sum);
            let av = spec_u384_val(a) as int;
            let bv = spec_u384_val(b) as int;
            let mv = spec_u384_val(m) as int;
            if mv > 0 && av < mv && bv < mv {
                assert(borrow == 1);
                assert((1 as nat) * pow_384() == pow_384());
                assert(_c == 1);
                assert((spec_u384_val(&sum) as int) == av - bv + mv);
                lemma_mod_small_int(av, mv);
                lemma_mod_congruent_eq(av, av + mv, 1, mv);
            }
        }
        sum
    } else {
        proof {
            let av = spec_u384_val(a) as int;
            let mv = spec_u384_val(m) as int;
            if mv > 0 && av < mv {
                lemma_mod_small_int(av, mv);
            }
        }
        diff
    };
    out
}

/// 12-limb CIOS Montgomery multiplication `(a * b * 2^-384) mod m`.
/// @ct_contract(id = U384MontMul, alias(a, b), range(m0_inv = 0..=u32::MAX), nonvol = m3_param, exit_pub(sret))
pub fn u384_mont_mul(a: &U384, b: &U384, m: &U384, m0_inv: u32) -> (out: U384)
    ensures
        (spec_u384_mont_params_ok(m, m0_inv) && spec_u384_val(b) < spec_u384_val(m))
            ==> (spec_u384_val(&out) < spec_u384_val(m)
                && (spec_u384_val(&out) * pow_384()) % spec_u384_val(m)
                    == (spec_u384_val(a) * spec_u384_val(b)) % spec_u384_val(m)),
{
    let mut t: U384 = u384_zero();
    let mut t_hi: u64 = 0;
    let ghost mut k_acc: nat = 0;
    proof {
        assert(spec_u384_val(&t) == 0);
        assert(spec_pow32(0) == 1);
        assert(spec_u256_prefix(a@, 0) == 0);
        assert(0nat * pow_384() == 0);
        assert(0nat * spec_u384_val(b) == 0);
        assert(0nat * spec_u384_val(m) == 0);
    }
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            t_hi <= 2,
            (spec_u384_mont_params_ok(m, m0_inv) && spec_u384_val(b) < spec_u384_val(m)) ==> (
                t_hi <= 1
                && spec_u384_val(&t) + (t_hi as nat) * pow_384() < 2 * spec_u384_val(m)
                && (spec_u384_val(&t) + (t_hi as nat) * pow_384()) * spec_pow32(i as nat)
                    == spec_u256_prefix(a@, i as nat) * spec_u384_val(b)
                        + k_acc * spec_u384_val(m)
            ),
        decreases 12 - i,
    {
        let ai: u32 = a[i];
        let mut s: U384 = [0u32; 12];
        let mut carry1: u64 = 0;
        proof {
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(t@, 0) == 0);
            assert(spec_u256_prefix(b@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((ai as nat) * 0 == 0);
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
                carry1 <= 0xffff_ffffu64,
                spec_u256_prefix(s@, j as nat) + (carry1 as nat) * spec_pow32(j as nat)
                    == spec_u256_prefix(t@, j as nat)
                        + (ai as nat) * spec_u256_prefix(b@, j as nat),
            decreases 12 - j,
        {
            let ghost prev_s = s@;
            let prev_c = carry1;
            let tj = t[j];
            let bj = b[j];
            let prod: u64 = mul_u32_to_u64(ai, bj);
            let acc1: u64 = (tj as u64) + prod + prev_c;
            let (sj, next_c1) = split_u64_lo_hi(acc1);
            s[j] = sj;
            carry1 = next_c1;
            proof {
                lemma_u256_prefix_frame(prev_s, s@, j as nat);
                lemma_u256_prefix_step(s@, j as nat);
                lemma_u256_prefix_step(t@, j as nat);
                lemma_u256_prefix_step(b@, j as nat);
                let p = spec_pow32(j as nat);
                let p_next = spec_pow32((j + 1) as nat);
                assert(p_next == 0x1_0000_0000 * p);
                let sj_n = sj as nat;
                let cn = carry1 as nat;
                let tj_n = tj as nat;
                let ai_n = ai as nat;
                let bj_n = bj as nat;
                let pc_n = prev_c as nat;
                assert(sj_n * p + cn * p_next == tj_n * p + ai_n * (bj_n * p) + pc_n * p)
                    by (nonlinear_arith)
                    requires
                        sj_n + cn * 0x1_0000_0000 == tj_n + ai_n * bj_n + pc_n,
                        p_next == 0x1_0000_0000 * p,
                ;
                let ai_b_prev = ai_n * spec_u256_prefix(b@, j as nat);
                assert(ai_n * spec_u256_prefix(b@, (j + 1) as nat) == ai_b_prev + ai_n * (bj_n * p))
                    by (nonlinear_arith)
                    requires
                        spec_u256_prefix(b@, (j + 1) as nat) == spec_u256_prefix(b@, j as nat) + bj_n * p,
                        ai_b_prev == ai_n * spec_u256_prefix(b@, j as nat),
                ;
            }
            j += 1;
        }
        let s_hi: u64 = t_hi + carry1;

        let s0: u32 = s[0];
        let m0: u32 = m[0];
        let q_raw: u64 = mul_u32_to_u64(s0, m0_inv);
        let (q, _q_hi_val) = split_u64_lo_hi(q_raw);
        let ghost q_hi: u64 = _q_hi_val;

        let prod0: u64 = mul_u32_to_u64(q, m0);
        let acc0: u64 = (s0 as u64) + prod0;
        let (_rem0_val, c2_init) = split_u64_lo_hi(acc0);
        let ghost rem0: u32 = _rem0_val;
        let mut carry2: u64 = c2_init;

        let mut t_next: U384 = [0u32; 12];
        proof {
            lemma_u256_prefix_step(s@, 0);
            lemma_u256_prefix_step(m@, 0);
            assert(spec_u256_prefix(t_next@, 0) == 0);
            assert(spec_u256_prefix(s@, 0) == 0);
            assert(spec_u256_prefix(m@, 0) == 0);
            assert(spec_pow32(0) == 1);
            assert((s0 as nat) * 1 == (s0 as nat));
            assert((m0 as nat) * 1 == (m0 as nat));
            assert(0x1_0000_0000nat * 0 == 0);
            assert(spec_u256_prefix(s@, 1) == (s0 as nat));
            assert(spec_u256_prefix(m@, 1) == (m0 as nat));
            assert(spec_pow32(1) == 0x1_0000_0000);
        }
        let mut k: usize = 1;
        while k < 12
            invariant
                1 <= k <= 12,
                carry2 <= 0xffff_ffffu64,
                (rem0 as nat)
                    + 0x1_0000_0000 * spec_u256_prefix(t_next@, (k - 1) as nat)
                    + (carry2 as nat) * spec_pow32(k as nat)
                    == spec_u256_prefix(s@, k as nat) + (q as nat) * spec_u256_prefix(m@, k as nat),
            decreases 12 - k,
        {
            let ghost prev_tn = t_next@;
            let prev_c2 = carry2;
            let sk = s[k];
            let mk = m[k];
            let prodk: u64 = mul_u32_to_u64(q, mk);
            let acc2: u64 = (sk as u64) + prodk + prev_c2;
            let (tk_m1, next_c2) = split_u64_lo_hi(acc2);
            t_next[k - 1] = tk_m1;
            carry2 = next_c2;
            proof {
                lemma_u256_prefix_frame(prev_tn, t_next@, (k - 1) as nat);
                lemma_u256_prefix_step(t_next@, (k - 1) as nat);
                lemma_u256_prefix_step(s@, k as nat);
                lemma_u256_prefix_step(m@, k as nat);
                let p_km1 = spec_pow32((k - 1) as nat);
                let p_k = spec_pow32(k as nat);
                let p_kp1 = spec_pow32((k + 1) as nat);
                assert(p_k == 0x1_0000_0000 * p_km1);
                assert(p_kp1 == 0x1_0000_0000 * p_k);
                let t_n = tk_m1 as nat;
                let c_n = carry2 as nat;
                let sk_n = sk as nat;
                let q_n = q as nat;
                let mk_n = mk as nat;
                let pc_n = prev_c2 as nat;
                assert(
                    0x1_0000_0000 * (t_n * p_km1) + c_n * p_kp1
                        == sk_n * p_k + q_n * (mk_n * p_k) + pc_n * p_k
                ) by (nonlinear_arith)
                    requires
                        t_n + c_n * 0x1_0000_0000 == sk_n + q_n * mk_n + pc_n,
                        p_k == 0x1_0000_0000 * p_km1,
                        p_kp1 == 0x1_0000_0000 * p_k,
                ;
                let tn_prev_val = spec_u256_prefix(t_next@, (k - 1) as nat);
                assert(
                    0x1_0000_0000 * spec_u256_prefix(t_next@, k as nat)
                        == 0x1_0000_0000 * tn_prev_val + 0x1_0000_0000 * (t_n * p_km1)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(t_next@, k as nat) == tn_prev_val + t_n * p_km1,
                ;
                let m_prev_val = spec_u256_prefix(m@, k as nat);
                assert(
                    q_n * spec_u256_prefix(m@, (k + 1) as nat)
                        == q_n * m_prev_val + q_n * (mk_n * p_k)
                ) by (nonlinear_arith)
                    requires
                        spec_u256_prefix(m@, (k + 1) as nat) == m_prev_val + mk_n * p_k,
                ;
            }
            k += 1;
        }
        let top: u64 = s_hi + carry2;
        let (t11, t_hi_next) = split_u64_lo_hi(top);
        assert(t_hi_next <= 2u64) by (nonlinear_arith)
            requires
                top <= 0x2_0000_0000u64,
                (t11 as nat) + (t_hi_next as nat) * 0x1_0000_0000 == (top as nat),
        ;
        let ghost prev_tn11 = t_next@;
        t_next[11] = t11;

        let ghost prev_t_val = spec_u384_val(&t);
        let ghost prev_t_hi = t_hi;
        let ghost prev_tv = prev_t_val + (prev_t_hi as nat) * pow_384();
        t = t_next;
        t_hi = t_hi_next;

        proof {
            lemma_u256_prefix_frame(prev_tn11, t@, 11);
            lemma_u256_prefix_step(t@, 11);
            lemma_u384_val_bound(&t);
            lemma_u384_val_bound(m);
            let w: nat = 0x1_0000_0000;
            let p11 = spec_pow32(11);
            let r = pow_384();
            assert(r == w * p11);
            let t_pref11 = spec_u256_prefix(t@, 11);
            let tv_cur = spec_u384_val(&t);
            assert(tv_cur == t_pref11 + (t11 as nat) * p11);
            let s_val = spec_u384_val(&s);
            let c1_n = carry1 as nat;
            let shi_n = s_hi as nat;
            let c2_n = carry2 as nat;
            let top_n = top as nat;
            let t11_n = t11 as nat;
            let thi_n = t_hi as nat;
            let rem0_n = rem0 as nat;
            let mv = spec_u384_val(m);
            let bv = spec_u384_val(b);
            let ai_n = ai as nat;
            let q_n = q as nat;
            let sv = s_val + shi_n * r;
            assert(sv == prev_tv + ai_n * bv) by (nonlinear_arith)
                requires
                    s_val + c1_n * r == prev_t_val + ai_n * bv,
                    shi_n == (prev_t_hi as nat) + c1_n,
                    prev_tv == prev_t_val + (prev_t_hi as nat) * r,
                    sv == s_val + shi_n * r,
            ;
            let new_tv = tv_cur + thi_n * r;
            assert(w * new_tv == w * t_pref11 + c2_n * r + shi_n * r) by (nonlinear_arith)
                requires
                    new_tv == tv_cur + thi_n * r,
                    tv_cur == t_pref11 + t11_n * p11,
                    r == w * p11,
                    t11_n + thi_n * w == top_n,
                    top_n == shi_n + c2_n,
            ;
            assert(rem0_n + w * new_tv == prev_tv + ai_n * bv + q_n * mv) by (nonlinear_arith)
                requires
                    rem0_n + w * t_pref11 + c2_n * r == s_val + q_n * mv,
                    sv == s_val + shi_n * r,
                    sv == prev_tv + ai_n * bv,
                    w * new_tv == w * t_pref11 + c2_n * r + shi_n * r,
            ;

            if spec_u384_mont_params_ok(m, m0_inv) && bv < mv {
                let wi: int = 0x1_0000_0000;
                let s0_i = s0 as int;
                let m0_i = m0 as int;
                let inv_i = m0_inv as int;
                let q_i = q as int;
                let qh_i = q_hi as int;
                let c2_i = c2_init as int;
                let rem0_i = rem0 as int;
                let prod_m0 = m0_i * inv_i + 1;
                assert(prod_m0 % wi == 0);
                let u_i = prod_m0 / wi;
                assert(prod_m0 == u_i * wi) by (nonlinear_arith)
                    requires
                        wi > 0,
                        u_i == prod_m0 / wi,
                        prod_m0 % wi == 0,
                ;
                let d_i = s0_i * u_i - qh_i * m0_i - c2_i;
                assert(rem0_i == d_i * wi) by (nonlinear_arith)
                    requires
                        m0_i * inv_i + 1 == u_i * wi,
                        s0_i * inv_i == q_i + qh_i * wi,
                        rem0_i + c2_i * wi == s0_i + q_i * m0_i,
                        d_i == s0_i * u_i - qh_i * m0_i - c2_i,
                ;
                assert(d_i == 0 && rem0_i == 0) by (nonlinear_arith)
                    requires
                        0 <= rem0_i < wi,
                        rem0_i == d_i * wi,
                ;
                assert(rem0_n == 0);
                assert(w * new_tv == prev_tv + ai_n * bv + q_n * mv);
                assert(new_tv < 2 * mv) by (nonlinear_arith)
                    requires
                        w == 0x1_0000_0000,
                        mv > 0,
                        bv < mv,
                        prev_tv < 2 * mv,
                        ai_n < w,
                        q_n < w,
                        w * new_tv == prev_tv + ai_n * bv + q_n * mv,
                ;
                assert(thi_n <= 1) by (nonlinear_arith)
                    requires
                        mv < r,
                        new_tv < 2 * mv,
                        new_tv == tv_cur + thi_n * r,
                ;

                lemma_u256_prefix_step(a@, i as nat);
                let p_i = spec_pow32(i as nat);
                let p_ip1 = spec_pow32((i + 1) as nat);
                assert(p_ip1 == w * p_i);
                let a_pref_i = spec_u256_prefix(a@, i as nat);
                let a_pref_ip1 = spec_u256_prefix(a@, (i + 1) as nat);
                assert(a_pref_ip1 == a_pref_i + ai_n * p_i);
                let k_prev = k_acc;
                let k_next: nat = k_prev + q_n * p_i;
                let ai_pi = ai_n * p_i;
                let qn_pi = q_n * p_i;
                assert(new_tv * p_ip1 == (w * new_tv) * p_i) by (nonlinear_arith)
                    requires
                        p_ip1 == w * p_i,
                ;
                assert((prev_tv + ai_n * bv + q_n * mv) * p_i == prev_tv * p_i + (ai_n * bv) * p_i + (q_n * mv) * p_i)
                    by (nonlinear_arith);
                assert((ai_n * bv) * p_i == ai_pi * bv) by (nonlinear_arith)
                    requires
                        ai_pi == ai_n * p_i,
                ;
                assert((q_n * mv) * p_i == qn_pi * mv) by (nonlinear_arith)
                    requires
                        qn_pi == q_n * p_i,
                ;
                assert(a_pref_ip1 * bv == a_pref_i * bv + ai_pi * bv) by (nonlinear_arith)
                    requires
                        a_pref_ip1 == a_pref_i + ai_pi,
                ;
                assert(k_next * mv == k_prev * mv + qn_pi * mv) by (nonlinear_arith)
                    requires
                        k_next == k_prev + qn_pi,
                ;
                assert(new_tv * p_ip1 == a_pref_ip1 * bv + k_next * mv);
                k_acc = k_next;
            }
        }
        i += 1;
    }

    let (diff, borrow) = u384_sub_raw(&t, m);
    let out = if t_hi != 0 || borrow == 0 { diff } else { t };
    proof {
        if spec_u384_mont_params_ok(m, m0_inv) && spec_u384_val(b) < spec_u384_val(m) {
            lemma_u384_val_bound(&t);
            lemma_u384_val_bound(m);
            let mv = spec_u384_val(m) as int;
            let av = spec_u384_val(a) as int;
            let bv = spec_u384_val(b) as int;
            let t_val = spec_u384_val(&t) as int;
            let d_val = spec_u384_val(&diff) as int;
            let r_i = pow_384() as int;
            let tv = t_val + (t_hi as int) * r_i;
            let ka = k_acc as int;
            assert(tv * r_i == av * bv + ka * mv);
            if t_hi == 0 && borrow == 1 {
                assert(out == t);
                assert(tv == t_val && t_val < mv);
                lemma_mod_congruent_eq(av * bv, t_val * r_i, ka, mv);
            } else {
                assert(out == diff);
                if t_hi == 0 {
                    assert(borrow == 0 && d_val == tv - mv);
                } else {
                    assert(t_hi == 1);
                    assert((1 as nat) * pow_384() == pow_384());
                    assert(t_val < mv && borrow == 1 && d_val == tv - mv);
                }
                assert(0 <= d_val < mv);
                assert(d_val * r_i - av * bv == (ka - r_i) * mv) by (nonlinear_arith)
                    requires
                        tv * r_i == av * bv + ka * mv,
                        d_val == tv - mv,
                ;
                lemma_mod_congruent_eq(av * bv, d_val * r_i, ka - r_i, mv);
            }
        }
    }
    out
}

#[inline]
pub fn p384_fp_mont_mul(a: &U384, b: &U384) -> (out: U384)
    ensures
        spec_u384_val(b) < spec_p384_p() ==> (
            spec_u384_val(&out) < spec_p384_p()
            && (spec_u384_val(&out) * pow_384()) % spec_p384_p()
                == (spec_u384_val(a) * spec_u384_val(b)) % spec_p384_p()
        ),
{
    let p = p384_p();
    proof {
        lemma_p384_constants_facts();
    }
    u384_mont_mul(a, b, &p, 1u32)
}

pub fn p384_fp_mul_mod(a: &U384, b: &U384) -> (out: U384)
    ensures
        (spec_u384_val(a) < 2 * spec_p384_p() && spec_u384_val(b) < 2 * spec_p384_p()) ==> (
            spec_u384_val(&out) < spec_p384_p()
            && spec_u384_val(&out) == (spec_u384_val(a) * spec_u384_val(b)) % spec_p384_p()
        ),
{
    let p = p384_p();
    let r2 = p384_r2_mod_p();
    proof {
        lemma_p384_constants_facts();
    }
    let a_red = u384_reduce_once(a, &p);
    let b_red = u384_reduce_once(b, &p);
    let a_m = p384_fp_mont_mul(&a_red, &r2);
    let out = p384_fp_mont_mul(&a_m, &b_red);
    proof {
        if spec_u384_val(a) < 2 * spec_p384_p() && spec_u384_val(b) < 2 * spec_p384_p() {
            let (rinv, k) = lemma_pow32_invertible_mod_odd(spec_p384_p(), 12);
            lemma_mont_to_eval(
                spec_u384_val(a),
                spec_u384_val(&a_red),
                spec_u384_val(&r2),
                spec_u384_val(&a_m),
                pow_384(),
                rinv,
                k,
                spec_p384_p(),
            );
            lemma_mont_mixed_eval(
                spec_u384_val(a),
                spec_u384_val(b),
                spec_u384_val(&a_m),
                spec_u384_val(&b_red),
                spec_u384_val(&out),
                pow_384(),
                rinv,
                k,
                spec_p384_p(),
            );
        }
    }
    out
}

/// Check whether affine coordinates `(qx, qy)` represent a valid point on NIST P-384:
/// `qx < p`, `qy < p`, and `qy^2 == qx^3 - 3 * qx + b (mod p)`.
pub fn p384_is_on_curve_affine(qx: &U384, qy: &U384) -> (ok: bool)
    ensures
        ok <==> spec_on_p384_affine(spec_u384_val(qx), spec_u384_val(qy)),
{
    let p = p384_p();
    let b_coeff = p384_b();
    proof {
        lemma_p384_constants_facts();
    }
    let (_, bx) = u384_sub_raw(qx, &p);
    let (_, by_b) = u384_sub_raw(qy, &p);
    if bx == 0 || by_b == 0 {
        return false;
    }
    let y2 = p384_fp_mul_mod(qy, qy);
    let x2 = p384_fp_mul_mod(qx, qx);
    let x3 = p384_fp_mul_mod(&x2, qx);
    let two_x = u384_add_mod(qx, qx, &p);
    let three_x = u384_add_mod(&two_x, qx, &p);
    let x3_minus_3x = u384_sub_mod(&x3, &three_x, &p);
    let rhs = u384_add_mod(&x3_minus_3x, &b_coeff, &p);
    let eq = u384_eq(&y2, &rhs);
    proof {
        let pv = spec_p384_p();
        let pi = pv as int;
        let xv = spec_u384_val(qx) as int;
        let x2v = spec_u384_val(&x2) as int;
        let x3v = spec_u384_val(&x3) as int;
        let tx_v = spec_u384_val(&two_x) as int;
        let thx_v = spec_u384_val(&three_x) as int;
        let sub_v = spec_u384_val(&x3_minus_3x) as int;
        let bv = spec_p384_b() as int;
        let rhs_v = spec_u384_val(&rhs) as int;

        let q_x2 = (xv * xv) / pi;
        assert(xv * xv == q_x2 * pi + x2v) by (nonlinear_arith)
            requires
                pi > 0,
                q_x2 == (xv * xv) / pi,
                x2v == (xv * xv) % pi,
        ;
        let q_x3 = (x2v * xv) / pi;
        assert(x2v * xv == q_x3 * pi + x3v) by (nonlinear_arith)
            requires
                pi > 0,
                q_x3 == (x2v * xv) / pi,
                x3v == (x2v * xv) % pi,
        ;
        assert((xv * xv) * xv == q_x2 * xv * pi + x2v * xv) by (nonlinear_arith)
            requires
                xv * xv == q_x2 * pi + x2v,
        ;
        let q_2x = (2 * xv) / pi;
        assert(2 * xv == q_2x * pi + tx_v) by (nonlinear_arith)
            requires
                pi > 0,
                q_2x == (2 * xv) / pi,
                tx_v == (2 * xv) % pi,
        ;
        let q_3x = (tx_v + xv) / pi;
        assert(tx_v + xv == q_3x * pi + thx_v) by (nonlinear_arith)
            requires
                pi > 0,
                q_3x == (tx_v + xv) / pi,
                thx_v == (tx_v + xv) % pi,
        ;
        let q_sub = (sub_v + thx_v) / pi;
        assert(sub_v + thx_v == q_sub * pi + x3v) by (nonlinear_arith)
            requires
                pi > 0,
                q_sub == (sub_v + thx_v) / pi,
                (sub_v + thx_v) % pi == x3v,
                0 <= x3v < pi,
        ;
        let q_rhs = (sub_v + bv) / pi;
        assert(sub_v + bv == q_rhs * pi + rhs_v) by (nonlinear_arith)
            requires
                pi > 0,
                q_rhs == (sub_v + bv) / pi,
                rhs_v == (sub_v + bv) % pi,
        ;
        let pm3: int = pi - 3;
        assert((pm3 as nat) == ((pv - 3) as nat));
        let full_poly: int = xv * xv * xv + pm3 * xv + bv;
        let kw: int = q_x2 * xv + q_x3 + xv - q_2x - q_3x - q_sub + q_rhs;
        assert(full_poly - rhs_v == kw * pi) by (nonlinear_arith)
            requires
                pm3 == pi - 3,
                full_poly == xv * xv * xv + pm3 * xv + bv,
                (xv * xv) * xv == q_x2 * xv * pi + x2v * xv,
                x2v * xv == q_x3 * pi + x3v,
                2 * xv == q_2x * pi + tx_v,
                tx_v + xv == q_3x * pi + thx_v,
                sub_v + thx_v == q_sub * pi + x3v,
                sub_v + bv == q_rhs * pi + rhs_v,
                kw == q_x2 * xv + q_x3 + xv - q_2x - q_3x - q_sub + q_rhs,
        ;
        lemma_mod_congruent_eq(rhs_v, full_poly, kw, pi);
        lemma_mod_small_int(rhs_v, pi);
    }
    eq
}

pub(crate) proof fn lemma_p384_mont_domain_mul_eval(
    x: nat,
    y: nat,
    am: nat,
    bm: nat,
    out: nat,
    r: nat,
    rinv: nat,
    k: nat,
    m: nat,
)
    requires
        m > 0,
        out < m,
        am == (x * r) % m,
        bm == (y * r) % m,
        r * rinv == k * m + 1,
        (out * r) % m == (am * bm) % m,
    ensures
        out == (((x * y) % m) * r) % m,
{
    let xy_mod: nat = (x * y) % m;
    let target: nat = (xy_mod * r) % m;
    let mi = m as int;
    let xi = x as int;
    let yi = y as int;
    let ami = am as int;
    let bmi = bm as int;
    let ri = r as int;
    let xyi = xy_mod as int;
    let ti = target as int;
    assert(0 <= ti < mi) by (nonlinear_arith)
        requires
            mi > 0,
            ti == (xyi * ri) % mi,
    ;
    let qx = (xi * ri) / mi;
    let qy = (yi * ri) / mi;
    let qxy = (xi * yi) / mi;
    let qt = (xyi * ri) / mi;
    assert(xi * ri == qx * mi + ami) by (nonlinear_arith)
        requires
            mi > 0,
            qx == (xi * ri) / mi,
            ami == (xi * ri) % mi,
    ;
    assert(yi * ri == qy * mi + bmi) by (nonlinear_arith)
        requires
            mi > 0,
            qy == (yi * ri) / mi,
            bmi == (yi * ri) % mi,
    ;
    assert(xi * yi == qxy * mi + xyi) by (nonlinear_arith)
        requires
            mi > 0,
            qxy == (xi * yi) / mi,
            xyi == (xi * yi) % mi,
    ;
    assert(xyi * ri == qt * mi + ti) by (nonlinear_arith)
        requires
            mi > 0,
            qt == (xyi * ri) / mi,
            ti == (xyi * ri) % mi,
    ;
    let yr = yi * ri;
    let xyr = (xi * yi) * ri;
    let xyr2 = xyr * ri;
    assert((xi * ri) * yr == xyr2) by (nonlinear_arith)
        requires
            yr == yi * ri,
            xyr == (xi * yi) * ri,
            xyr2 == xyr * ri,
    ;
    assert(xyr == qxy * ri * mi + xyi * ri) by (nonlinear_arith)
        requires
            xyr == (xi * yi) * ri,
            xi * yi == qxy * mi + xyi,
    ;
    assert(xyr2 == qxy * ri * ri * mi + (xyi * ri) * ri) by (nonlinear_arith)
        requires
            xyr2 == xyr * ri,
            xyr == qxy * ri * mi + xyi * ri,
    ;
    assert((xyi * ri) * ri == qt * ri * mi + ti * ri) by (nonlinear_arith)
        requires
            xyi * ri == qt * mi + ti,
    ;
    assert((xi * ri) * yr == qx * yr * mi + ami * yr) by (nonlinear_arith)
        requires
            xi * ri == qx * mi + ami,
    ;
    assert(ami * yr == ami * qy * mi + ami * bmi) by (nonlinear_arith)
        requires
            yr == qy * mi + bmi,
    ;
    let kw = qx * yr + ami * qy - qxy * ri * ri - qt * ri;
    assert(kw * mi == qx * yr * mi + ami * qy * mi - qxy * ri * ri * mi - qt * ri * mi)
        by (nonlinear_arith)
        requires
            kw == qx * yr + ami * qy - qxy * ri * ri - qt * ri,
    ;
    assert(ti * ri - ami * bmi == kw * mi);
    lemma_mod_congruent_eq(ami * bmi, ti * ri, kw, mi);
    lemma_cancel_r_mod(out, target, r, rinv, k, m);
}

/// Extract bit `bit_pos` (`0 <= bit_pos < 384`) from a 12-limb little-endian `U384`.
pub open spec fn spec_u384_bit(x: Seq<u32>, bit_pos: nat) -> nat {
    (((x[(bit_pos / 32) as int] >> ((bit_pos % 32) as u32)) & 1u32) as nat)
}

/// Value of the top `count` bits (`383` down to `384 - count`) of a 12-limb `U384`.
#[verifier::opaque]
pub open spec fn spec_u384_top_bits(x: Seq<u32>, count: nat) -> nat
    decreases count,
{
    if count == 0 || count > 384 {
        0
    } else {
        let bit_pos: nat = (384 - count) as nat;
        2 * spec_u384_top_bits(x, (count - 1) as nat) + spec_u384_bit(x, bit_pos)
    }
}

#[verifier::opaque]
pub open spec fn spec_u384_high_words(x: Seq<u32>, w_idx: nat) -> nat
    decreases 12 - w_idx,
{
    if w_idx >= 12 {
        0
    } else {
        spec_u384_high_words(x, w_idx + 1) * 0x1_0000_0000 + (x[w_idx as int] as nat)
    }
}

#[verifier::opaque]
pub open spec fn spec_p384_pow2(j: nat) -> nat
    decreases j,
{
    if j == 0 {
        1
    } else {
        2 * spec_p384_pow2((j - 1) as nat)
    }
}

/// Extract bit `bit_pos` of a mathematical natural number `(v / 2^bit_pos) % 2`.
pub open spec fn spec_p384_nat_bit(v: nat, bit_pos: nat) -> nat {
    (v / spec_p384_pow2(bit_pos)) % 2
}

pub open spec fn spec_u384_w_prefix(w: u32, j: nat) -> nat {
    if j == 0 {
        0
    } else {
        (w >> ((32 - j) as u32)) as nat
    }
}

pub(crate) proof fn lemma_p384_pow2_pos(j: nat)
    ensures
        spec_p384_pow2(j) >= 1,
    decreases j,
{
    reveal(spec_p384_pow2);
    if j > 0 {
        lemma_p384_pow2_pos((j - 1) as nat);
    }
}

proof fn lemma_u384_top_bits_word_partial(x: Seq<u32>, w_idx: nat, j: nat)
    requires
        x.len() == 12,
        w_idx < 12,
        j <= 32,
    ensures
        spec_u384_top_bits(x, ((11 - w_idx) * 32 + j) as nat)
            == spec_u384_top_bits(x, ((11 - w_idx) * 32) as nat) * spec_p384_pow2(j)
                + spec_u384_w_prefix(x[w_idx as int], j),
    decreases j,
{
    reveal(spec_u384_top_bits);
    reveal(spec_p384_pow2);
    let base: nat = ((11 - w_idx) * 32) as nat;
    let h: nat = spec_u384_top_bits(x, base);
    let w: u32 = x[w_idx as int];
    if j == 0 {
        assert(spec_p384_pow2(0) == 1);
        assert(h * 1 == h);
        assert((((11 - w_idx) * 32 + j) as nat) == base);
    } else {
        let jm1: nat = (j - 1) as nat;
        lemma_u384_top_bits_word_partial(x, w_idx, jm1);
        let cnt: nat = base + j;
        assert(cnt == (((11 - w_idx) * 32 + j) as nat));
        assert(0 < cnt && cnt <= 384);
        assert(((cnt - 1) as nat) == (((11 - w_idx) * 32 + jm1) as nat));
        let bit_pos: nat = (384 - cnt) as nat;
        assert(bit_pos == w_idx * 32 + (32 - j));
        assert(bit_pos / 32 == w_idx);
        assert(bit_pos % 32 == 32 - j);
        let sh_cur: u32 = (32 - j) as u32;
        let bit_u32: u32 = (w >> sh_cur) & 1u32;
        assert(spec_u384_bit(x, bit_pos) == (bit_u32 as nat));
        assert(
            spec_u384_top_bits(x, cnt)
                == 2 * spec_u384_top_bits(x, ((11 - w_idx) * 32 + jm1) as nat) + (bit_u32 as nat)
        );
        if jm1 == 0 {
            assert(sh_cur == 31u32);
            assert(((w >> 31u32) & 1u32) == (w >> 31u32)) by (bit_vector);
        } else {
            let sh_prev: u32 = (32 - jm1) as u32;
            assert(sh_prev == add(sh_cur, 1u32));
            assert(sh_cur < 31u32);
            let prev_u32: u32 = w >> sh_prev;
            let cur_u32: u32 = w >> sh_cur;
            assert((cur_u32 as u64) == add(mul(prev_u32 as u64, 2u64), bit_u32 as u64))
                by (bit_vector)
                requires
                    sh_cur < 31u32,
                    sh_prev == add(sh_cur, 1u32),
                    prev_u32 == (w >> sh_prev),
                    cur_u32 == (w >> sh_cur),
                    bit_u32 == ((w >> sh_cur) & 1u32),
            ;
        }
        let p_jm1 = spec_p384_pow2(jm1);
        let p_j = spec_p384_pow2(j);
        assert(p_j == 2 * p_jm1);
        let wp_jm1 = spec_u384_w_prefix(w, jm1);
        let wp_j = spec_u384_w_prefix(w, j);
        assert(wp_j == 2 * wp_jm1 + (bit_u32 as nat));
        assert(2 * (h * p_jm1 + wp_jm1) + (bit_u32 as nat) == h * p_j + wp_j)
            by (nonlinear_arith)
            requires
                p_j == 2 * p_jm1,
                wp_j == 2 * wp_jm1 + (bit_u32 as nat),
        ;
    }
}

proof fn lemma_u384_top_bits_high_words(x: Seq<u32>, w_idx: nat)
    requires
        x.len() == 12,
        w_idx <= 12,
    ensures
        spec_u384_top_bits(x, ((12 - w_idx) * 32) as nat) == spec_u384_high_words(x, w_idx),
    decreases 12 - w_idx,
{
    reveal(spec_u384_high_words);
    if w_idx == 12 {
        reveal(spec_u384_top_bits);
    } else {
        lemma_u384_top_bits_high_words(x, w_idx + 1);
        lemma_u384_top_bits_word_partial(x, w_idx, 32);
        reveal(spec_p384_pow2);
        assert(spec_p384_pow2(32) == 0x1_0000_0000) by (compute_only);
        let w = x[w_idx as int];
        assert((w >> 0u32) == w) by (bit_vector);
        assert((11 - w_idx) * 32 + 32 == (12 - w_idx) * 32);
        assert(12 - (w_idx + 1) == 11 - w_idx);
    }
}

pub proof fn lemma_top_bits_384_eq_val(b: &U384)
    ensures
        spec_u384_top_bits(b@, 384) == spec_u384_val(b),
{
    lemma_u384_top_bits_high_words(b@, 0);
    lemma_u384_expand_12(b@);
    reveal_with_fuel(spec_u384_high_words, 13);
    let h12 = spec_u384_high_words(b@, 12);
    let h11 = spec_u384_high_words(b@, 11);
    let h10 = spec_u384_high_words(b@, 10);
    let h9 = spec_u384_high_words(b@, 9);
    let h8 = spec_u384_high_words(b@, 8);
    let h7 = spec_u384_high_words(b@, 7);
    let h6 = spec_u384_high_words(b@, 6);
    let h5 = spec_u384_high_words(b@, 5);
    let h4 = spec_u384_high_words(b@, 4);
    let h3 = spec_u384_high_words(b@, 3);
    let h2 = spec_u384_high_words(b@, 2);
    let h1 = spec_u384_high_words(b@, 1);
    let h0 = spec_u384_high_words(b@, 0);
    assert(h12 == 0);
    assert(h11 == (b@[11] as nat));
    assert(h10 == h11 * 0x1_0000_0000 + (b@[10] as nat));
    assert(h9 == h10 * 0x1_0000_0000 + (b@[9] as nat));
    assert(h8 == h9 * 0x1_0000_0000 + (b@[8] as nat));
    assert(h7 == h8 * 0x1_0000_0000 + (b@[7] as nat));
    assert(h6 == h7 * 0x1_0000_0000 + (b@[6] as nat));
    assert(h5 == h6 * 0x1_0000_0000 + (b@[5] as nat));
    assert(h4 == h5 * 0x1_0000_0000 + (b@[4] as nat));
    assert(h3 == h4 * 0x1_0000_0000 + (b@[3] as nat));
    assert(h2 == h3 * 0x1_0000_0000 + (b@[2] as nat));
    assert(h1 == h2 * 0x1_0000_0000 + (b@[1] as nat));
    assert(h0 == h1 * 0x1_0000_0000 + (b@[0] as nat));
}

proof fn lemma_u384_top_bits_div_pow2(u: &U384, k: nat)
    requires
        k <= 384,
    ensures
        spec_u384_top_bits(u@, (384 - k) as nat) == spec_u384_val(u) / spec_p384_pow2(k),
    decreases k,
{
    reveal(spec_p384_pow2);
    if k == 0 {
        lemma_top_bits_384_eq_val(u);
        assert(spec_p384_pow2(0) == 1nat);
    } else {
        let km1 = (k - 1) as nat;
        lemma_u384_top_bits_div_pow2(u, km1);
        lemma_p384_pow2_pos(km1);
        reveal(spec_u384_top_bits);
        let cnt = (384 - km1) as nat;
        assert(0 < cnt && cnt <= 384);
        assert(((cnt - 1) as nat) == ((384 - k) as nat));
        assert(((384 - cnt) as nat) == km1);
        let ew = u@[(km1 / 32) as int];
        let sh = (km1 % 32) as u32;
        let bit_u32 = (ew >> sh) & 1u32;
        assert(bit_u32 <= 1u32) by (bit_vector)
            requires
                bit_u32 == ((ew >> sh) & 1u32),
        ;
        let bit_k = spec_u384_bit(u@, km1);
        assert(bit_k <= 1);
        let q = spec_u384_top_bits(u@, (384 - k) as nat);
        let pk1 = spec_p384_pow2(km1);
        assert(spec_u384_val(u) / pk1 == 2 * q + bit_k);
        assert((2 * q + bit_k) / 2 == q);
        vstd::arithmetic::div_mod::lemma_div_denominator(
            spec_u384_val(u) as int,
            pk1 as int,
            2,
        );
        assert(pk1 * 2 == 2 * pk1);
        assert(spec_p384_pow2(k) == 2 * pk1);
    }
}

pub(crate) proof fn lemma_u384_bit_eq_nat_bit(u: &U384, bit_pos: nat)
    requires
        bit_pos < 384,
    ensures
        spec_u384_bit(u@, bit_pos) == spec_p384_nat_bit(spec_u384_val(u), bit_pos),
{
    lemma_u384_top_bits_div_pow2(u, bit_pos);
    reveal(spec_u384_top_bits);
    let cnt = (384 - bit_pos) as nat;
    assert(0 < cnt && cnt <= 384);
    assert(((384 - cnt) as nat) == bit_pos);
    let ew = u@[(bit_pos / 32) as int];
    let sh = (bit_pos % 32) as u32;
    let bit_u32 = (ew >> sh) & 1u32;
    assert(bit_u32 <= 1u32) by (bit_vector)
        requires
            bit_u32 == ((ew >> sh) & 1u32),
    ;
    let b = spec_u384_bit(u@, bit_pos);
    assert(b <= 1);
    let q = spec_u384_top_bits(u@, (cnt - 1) as nat);
    assert(spec_u384_val(u) / spec_p384_pow2(bit_pos) == 2 * q + b);
    assert((2 * q + b) % 2 == b);
}

/// Binary modular exponentiation `base^exp mod m`.
#[verifier::opaque]
pub open spec fn spec_p384_pow_mod(base: nat, exp: nat, m: nat) -> nat
    decreases exp,
{
    if m == 0 {
        0
    } else if exp == 0 {
        1nat % m
    } else {
        let half = spec_p384_pow_mod(base, exp / 2, m);
        let sq = (half * half) % m;
        if exp % 2 == 1 {
            (sq * (base % m)) % m
        } else {
            sq
        }
    }
}

pub(crate) proof fn lemma_p384_pow_mod_bound(base: nat, exp: nat, m: nat)
    requires
        m > 0,
    ensures
        spec_p384_pow_mod(base, exp, m) < m,
    decreases exp,
{
    reveal(spec_p384_pow_mod);
    if exp == 0 {
        vstd::arithmetic::div_mod::lemma_mod_bound(1, m as int);
    } else {
        lemma_p384_pow_mod_bound(base, exp / 2, m);
        let half = spec_p384_pow_mod(base, exp / 2, m);
        let sq = (half * half) % m;
        vstd::arithmetic::div_mod::lemma_mod_bound((half * half) as int, m as int);
        if exp % 2 == 1 {
            vstd::arithmetic::div_mod::lemma_mod_bound((sq * (base % m)) as int, m as int);
        }
    }
}

pub proof fn lemma_p384_pow_mod_congr(a: nat, b: nat, exp: nat, m: nat)
    requires
        m > 0,
        a % m == b % m,
    ensures
        spec_p384_pow_mod(a, exp, m) == spec_p384_pow_mod(b, exp, m),
    decreases exp,
{
    reveal(spec_p384_pow_mod);
    if exp > 0 {
        lemma_p384_pow_mod_congr(a, b, exp / 2, m);
    }
}

#[inline]
pub fn p384_fn_mont_mul(a: &U384, b: &U384) -> (out: U384)
    ensures
        spec_u384_val(b) < spec_p384_n() ==> (
            spec_u384_val(&out) < spec_p384_n()
            && (spec_u384_val(&out) * pow_384()) % spec_p384_n()
                == (spec_u384_val(a) * spec_u384_val(b)) % spec_p384_n()
        ),
{
    let n = p384_n();
    proof {
        lemma_p384_constants_facts();
    }
    u384_mont_mul(a, b, &n, 0xe88f_dc45u32)
}

pub fn p384_fn_mul_mod(a: &U384, b: &U384) -> (out: U384)
    ensures
        spec_u384_val(&out) < spec_p384_n(),
        spec_u384_val(&out) == (spec_u384_val(a) * spec_u384_val(b)) % spec_p384_n(),
{
    let n = p384_n();
    let r2 = p384_r2_mod_n();
    proof {
        lemma_p384_constants_facts();
        lemma_u384_val_bound(a);
        lemma_u384_val_bound(b);
    }
    let a_red = u384_reduce_once(a, &n);
    let b_red = u384_reduce_once(b, &n);
    let a_m = p384_fn_mont_mul(&a_red, &r2);
    let out = p384_fn_mont_mul(&a_m, &b_red);
    proof {
        let (rinv, k) = lemma_pow32_invertible_mod_odd(spec_p384_n(), 12);
        lemma_mont_to_eval(
            spec_u384_val(a),
            spec_u384_val(&a_red),
            spec_u384_val(&r2),
            spec_u384_val(&a_m),
            pow_384(),
            rinv,
            k,
            spec_p384_n(),
        );
        lemma_mont_mixed_eval(
            spec_u384_val(a),
            spec_u384_val(b),
            spec_u384_val(&a_m),
            spec_u384_val(&b_red),
            spec_u384_val(&out),
            pow_384(),
            rinv,
            k,
            spec_p384_n(),
        );
    }
    out
}

pub fn p384_fn_pow_mod(base: &U384, exp: &U384) -> (out: U384)
    ensures
        spec_u384_val(&out) < spec_p384_n(),
        spec_u384_val(&out)
            == spec_p384_pow_mod(spec_u384_val(base), spec_u384_val(exp), spec_p384_n()),
{
    let n = p384_n();
    let r2 = p384_r2_mod_n();
    let one = u384_one();
    proof {
        lemma_p384_constants_facts();
        lemma_u384_val_bound(base);
    }
    let base_red = u384_reduce_once(base, &n);
    let base_m = p384_fn_mont_mul(&base_red, &r2);
    let mut res_m = p384_fn_mont_mul(&one, &r2);
    proof {
        reveal(spec_u384_top_bits);
        reveal(spec_p384_pow_mod);
        let nv = spec_p384_n();
        let (rinv, k) = lemma_pow32_invertible_mod_odd(nv, 12);
        lemma_mont_to_eval(
            spec_u384_val(base),
            spec_u384_val(&base_red),
            spec_u384_val(&r2),
            spec_u384_val(&base_m),
            pow_384(),
            rinv,
            k,
            nv,
        );
        lemma_mod_small_int(1, nv as int);
        lemma_mont_to_eval(
            1,
            spec_u384_val(&one),
            spec_u384_val(&r2),
            spec_u384_val(&res_m),
            pow_384(),
            rinv,
            k,
            nv,
        );
    }
    let mut i: usize = 0;
    while i < 384
        invariant
            0 <= i <= 384,
            spec_u384_val(&one) == 1,
            spec_u384_val(&base_m) < spec_p384_n(),
            spec_u384_val(&res_m) < spec_p384_n(),
            spec_u384_val(&base_m) == (spec_u384_val(base) * pow_384()) % spec_p384_n(),
            spec_u384_val(&res_m)
                == (spec_p384_pow_mod(
                    spec_u384_val(base),
                    spec_u384_top_bits(exp@, i as nat),
                    spec_p384_n(),
                ) * pow_384()) % spec_p384_n(),
        decreases 384 - i,
    {
        let bit_pos = 383 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        let ghost prev_m = spec_u384_val(&res_m);
        res_m = p384_fn_mont_mul(&res_m, &res_m);
        let ghost sq_m = spec_u384_val(&res_m);
        let ew = exp[word_idx];
        let bit_u32 = (ew >> bit_shift) & 1;
        assert(bit_u32 <= 1u32) by (bit_vector)
            requires
                bit_u32 == ((ew >> bit_shift) & 1u32),
        ;
        if bit_u32 != 0 {
            res_m = p384_fn_mont_mul(&res_m, &base_m);
        }
        proof {
            reveal(spec_u384_top_bits);
            reveal(spec_p384_pow_mod);
            lemma_p384_constants_facts();
            let nv = spec_p384_n();
            let bv = spec_u384_val(base);
            let r = pow_384();
            let (rinv, k) = lemma_pow32_invertible_mod_odd(nv, 12);
            let cnt: nat = (i + 1) as nat;
            assert(0 < cnt && cnt <= 384);
            assert(((cnt - 1) as nat) == (i as nat));
            assert(((384 - cnt) as nat) == (bit_pos as nat));
            let top_i = spec_u384_top_bits(exp@, i as nat);
            let b_n = bit_u32 as nat;
            assert(b_n == spec_u384_bit(exp@, bit_pos as nat));
            let top_next = spec_u384_top_bits(exp@, cnt);
            assert(top_next == 2 * top_i + b_n);
            assert(top_next / 2 == top_i && top_next % 2 == b_n);
            let half = spec_p384_pow_mod(bv, top_i, nv);
            let sq = (half * half) % nv;
            lemma_p384_mont_domain_mul_eval(half, half, prev_m, prev_m, sq_m, r, rinv, k, nv);
            if top_next == 0 {
                assert(top_i == 0 && b_n == 0);
                lemma_mod_small_int(1, nv as int);
                assert(half == 1);
                assert(1nat * 1nat == 1nat);
                assert(sq == 1);
                assert(spec_p384_pow_mod(bv, top_next, nv) == 1);
            } else if bit_u32 != 0 {
                assert(b_n == 1);
                lemma_p384_mont_domain_mul_eval(
                    sq,
                    bv,
                    sq_m,
                    spec_u384_val(&base_m),
                    spec_u384_val(&res_m),
                    r,
                    rinv,
                    k,
                    nv,
                );
                vstd::arithmetic::div_mod::lemma_mul_mod_noop(sq as int, bv as int, nv as int);
                lemma_p384_pow_mod_bound(bv, top_i, nv);
                vstd::arithmetic::div_mod::lemma_mod_bound((half * half) as int, nv as int);
                lemma_mod_small_int(sq as int, nv as int);
                assert((sq * (bv % nv)) % nv == (sq * bv) % nv);
                assert(spec_p384_pow_mod(bv, top_next, nv) == (sq * bv) % nv);
            } else {
                assert(b_n == 0);
                assert(spec_p384_pow_mod(bv, top_next, nv) == sq);
            }
        }
        i += 1;
    }
    let out = p384_fn_mont_mul(&res_m, &one);
    proof {
        lemma_p384_constants_facts();
        lemma_top_bits_384_eq_val(exp);
        let nv = spec_p384_n();
        let target = spec_p384_pow_mod(spec_u384_val(base), spec_u384_val(exp), nv);
        lemma_p384_pow_mod_bound(spec_u384_val(base), spec_u384_val(exp), nv);
        let (rinv, k) = lemma_pow32_invertible_mod_odd(nv, 12);
        assert(spec_u384_val(&res_m) * 1 == spec_u384_val(&res_m));
        lemma_mod_small_int(spec_u384_val(&res_m) as int, nv as int);
        lemma_cancel_r_mod(spec_u384_val(&out), target, pow_384(), rinv, k, nv);
    }
    out
}

pub fn p384_fp_pow_mod_mont(base_m: &U384, exp: &U384) -> (out: U384)
    ensures
        spec_u384_val(base_m) < spec_p384_p() ==> (
            spec_u384_val(&out) < spec_p384_p()
            && spec_p384_unmont(spec_u384_val(&out))
                == spec_p384_pow_mod(
                    spec_p384_unmont(spec_u384_val(base_m)),
                    spec_u384_val(exp),
                    spec_p384_p(),
                )
            && spec_u384_val(&out)
                == (spec_p384_pow_mod(
                    spec_p384_unmont(spec_u384_val(base_m)),
                    spec_u384_val(exp),
                    spec_p384_p(),
                ) * pow_384()) % spec_p384_p()
        ),
{
    let r2 = p384_r2_mod_p();
    let one = u384_one();
    proof {
        lemma_p384_constants_facts();
    }
    let mut res_m = p384_fp_mont_mul(&one, &r2);
    let ghost v0: nat = spec_p384_unmont(spec_u384_val(base_m));
    proof {
        if spec_u384_val(base_m) < spec_p384_p() {
            reveal(spec_u384_top_bits);
            reveal(spec_p384_pow_mod);
            let pv = spec_p384_p();
            let r = pow_384();
            let rinv = spec_p384_rinv_mod_p();
            let k = (r * rinv) / pv;
            lemma_mod_small_int(spec_u384_val(base_m) as int, pv as int);
            lemma_p384_mont_unmont_roundtrip(spec_u384_val(base_m));
            lemma_mod_small_int(1, pv as int);
            lemma_mont_to_eval(
                1,
                spec_u384_val(&one),
                spec_u384_val(&r2),
                spec_u384_val(&res_m),
                r,
                rinv,
                k,
                pv,
            );
        }
    }
    let mut i: usize = 0;
    while i < 384
        invariant
            0 <= i <= 384,
            v0 == spec_p384_unmont(spec_u384_val(base_m)),
            spec_u384_val(base_m) < spec_p384_p() ==> (
                spec_u384_val(&res_m) < spec_p384_p()
                && (v0 * pow_384()) % spec_p384_p() == spec_u384_val(base_m)
                && spec_u384_val(&res_m)
                    == (spec_p384_pow_mod(
                        v0,
                        spec_u384_top_bits(exp@, i as nat),
                        spec_p384_p(),
                    ) * pow_384()) % spec_p384_p()
            ),
        decreases 384 - i,
    {
        let bit_pos = 383 - i;
        let word_idx = bit_pos / 32;
        let bit_shift = (bit_pos % 32) as u32;
        let ghost prev_m = spec_u384_val(&res_m);
        res_m = p384_fp_mont_mul(&res_m, &res_m);
        let ghost sq_m = spec_u384_val(&res_m);
        let ew = exp[word_idx];
        let bit_u32 = (ew >> bit_shift) & 1;
        assert(bit_u32 <= 1u32) by (bit_vector)
            requires
                bit_u32 == ((ew >> bit_shift) & 1u32),
        ;
        if bit_u32 != 0 {
            res_m = p384_fp_mont_mul(&res_m, base_m);
        }
        proof {
            if spec_u384_val(base_m) < spec_p384_p() {
                reveal(spec_u384_top_bits);
                reveal(spec_p384_pow_mod);
                lemma_p384_constants_facts();
                let pv = spec_p384_p();
                let r = pow_384();
                let rinv = spec_p384_rinv_mod_p();
                let k = (r * rinv) / pv;
                let cnt: nat = (i + 1) as nat;
                assert(0 < cnt && cnt <= 384);
                assert(((cnt - 1) as nat) == (i as nat));
                assert(((384 - cnt) as nat) == (bit_pos as nat));
                let top_i = spec_u384_top_bits(exp@, i as nat);
                let b_n = bit_u32 as nat;
                assert(b_n == spec_u384_bit(exp@, bit_pos as nat));
                let top_next = spec_u384_top_bits(exp@, cnt);
                assert(top_next == 2 * top_i + b_n);
                assert(top_next / 2 == top_i && top_next % 2 == b_n);
                let half = spec_p384_pow_mod(v0, top_i, pv);
                let sq = (half * half) % pv;
                lemma_p384_mont_domain_mul_eval(half, half, prev_m, prev_m, sq_m, r, rinv, k, pv);
                if top_next == 0 {
                    assert(top_i == 0 && b_n == 0);
                    lemma_mod_small_int(1, pv as int);
                    assert(half == 1);
                    assert(1nat * 1nat == 1nat);
                    assert(sq == 1);
                    assert(spec_p384_pow_mod(v0, top_next, pv) == 1);
                } else if bit_u32 != 0 {
                    assert(b_n == 1);
                    lemma_p384_mont_domain_mul_eval(
                        sq,
                        v0,
                        sq_m,
                        spec_u384_val(base_m),
                        spec_u384_val(&res_m),
                        r,
                        rinv,
                        k,
                        pv,
                    );
                    lemma_p384_unmont_bound(spec_u384_val(base_m));
                    lemma_mod_small_int(v0 as int, pv as int);
                    assert(v0 % pv == v0);
                    assert(spec_p384_pow_mod(v0, top_next, pv) == (sq * v0) % pv);
                } else {
                    assert(b_n == 0);
                    assert(spec_p384_pow_mod(v0, top_next, pv) == sq);
                }
            }
        }
        i += 1;
    }
    proof {
        if spec_u384_val(base_m) < spec_p384_p() {
            lemma_p384_constants_facts();
            lemma_top_bits_384_eq_val(exp);
            let pv = spec_p384_p();
            let target = spec_p384_pow_mod(v0, spec_u384_val(exp), pv);
            lemma_p384_pow_mod_bound(v0, spec_u384_val(exp), pv);
            lemma_mod_small_int(target as int, pv as int);
            lemma_p384_unmont_roundtrip(target);
        }
    }
    res_m
}

pub proof fn lemma_p384_fp_pow_mod_mont_eval(base_m: &U384, exp: &U384, out: &U384, v: nat)
    requires
        spec_u384_val(base_m) == (v * pow_384()) % spec_p384_p(),
        spec_u384_val(out)
            == (spec_p384_pow_mod(
                spec_p384_unmont(spec_u384_val(base_m)),
                spec_u384_val(exp),
                spec_p384_p(),
            ) * pow_384()) % spec_p384_p(),
    ensures
        spec_u384_val(out)
            == (spec_p384_pow_mod(v, spec_u384_val(exp), spec_p384_p()) * pow_384())
                % spec_p384_p(),
{
    lemma_p384_constants_facts();
    let pv = spec_p384_p();
    lemma_p384_unmont_roundtrip(v);
    vstd::arithmetic::div_mod::lemma_mod_bound(v as int, pv as int);
    lemma_mod_small_int((v % pv) as int, pv as int);
    lemma_p384_pow_mod_congr(v % pv, v, spec_u384_val(exp), pv);
}


} // verus!
