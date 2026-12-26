//! NIST P-384 scalar multiplication refinement and ECDSA SHA-384 verification.

use vstd::prelude::*;

use super::verify_arith::*;
use super::verify_curve::*;
#[cfg(verus_only)]
use super::verify_group::*;

verus! {

#[cfg(verus_only)]
use crate::math::{lemma_be_bytes_frame, lemma_mod_small_int, lemma_ring_mul_assoc3, spec_be_bytes_prefix};


// ---------------------------------------------------------------------------
// Textbook Repeated-Addition Scalar Multiplication & Shamir Loop Refinement
// ---------------------------------------------------------------------------

/// Textbook repeated-addition scalar multiplication `[k] * P` on NIST P-384.
pub open spec fn spec_p384_scalar_mul(k: nat, pt: P384Affine) -> P384Affine
    decreases k,
{
    if k == 0 {
        P384Affine::Infinity
    } else {
        spec_p384_add_affine(pt, spec_p384_scalar_mul((k - 1) as nat, pt))
    }
}

/// Scalar multiplication preserves affine curve well-formedness.
pub proof fn lemma_p384_scalar_mul_wf(k: nat, pt: P384Affine)
    ensures
        spec_p384_affine_wf(pt) ==> spec_p384_affine_wf(spec_p384_scalar_mul(k, pt)),
    decreases k,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    if spec_p384_affine_wf(pt) && k > 0 {
        let km1 = (k - 1) as nat;
        lemma_p384_scalar_mul_wf(km1, pt);
        lemma_p384_add_affine_wf(pt, spec_p384_scalar_mul(km1, pt));
    }
}

/// Scalar addition homomorphism: `[a + b] * P == [a] * P + [b] * P` for well-formed `P`.
pub proof fn lemma_p384_scalar_mul_add(a: nat, b: nat, pt: P384Affine)
    ensures
        spec_p384_affine_wf(pt)
            ==> spec_p384_scalar_mul(a + b, pt)
                == spec_p384_add_affine(spec_p384_scalar_mul(a, pt), spec_p384_scalar_mul(b, pt)),
    decreases a,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    if spec_p384_affine_wf(pt) {
        if a == 0 {
            assert(a + b == b);
            assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
            lemma_p384_add_identity(spec_p384_scalar_mul(b, pt));
        } else {
            let am1 = (a - 1) as nat;
            assert(((a + b - 1) as nat) == am1 + b);
            lemma_p384_scalar_mul_add(am1, b, pt);
            lemma_p384_scalar_mul_wf(am1, pt);
            lemma_p384_scalar_mul_wf(b, pt);
            lemma_p384_add_assoc(pt, spec_p384_scalar_mul(am1, pt), spec_p384_scalar_mul(b, pt));
        }
    }
}

/// Top `steps` MSB bits of a 384-bit scalar `u` (`0 <= steps <= 384`), equal to `u / 2^(384 - steps)`.
pub open spec fn spec_p384_msb_prefix(u: nat, steps: nat) -> nat {
    if steps <= 384 {
        u / spec_p384_pow2((384 - steps) as nat)
    } else {
        0
    }
}

proof fn lemma_p384_pow2_384_eq_pow_384()
    ensures
        spec_p384_pow2(0) == 1,
        spec_p384_pow2(384) == pow_384(),
{
    reveal(spec_p384_pow2);
    assert(spec_p384_pow2(0) == 1 && spec_p384_pow2(384) == pow_384()) by (compute_only);
}

/// Base, full-width, and single-step MSB-first bit-decomposition properties of `spec_p384_msb_prefix`.
pub proof fn lemma_p384_msb_prefix_props(u: nat, steps: nat)
    ensures
        u < pow_384() ==> spec_p384_msb_prefix(u, 0) == 0,
        spec_p384_msb_prefix(u, 384) == u,
        (1 <= steps && steps <= 384)
            ==> (spec_p384_nat_bit(u, (384 - steps) as nat) <= 1
                && spec_p384_msb_prefix(u, steps)
                    == 2 * spec_p384_msb_prefix(u, (steps - 1) as nat)
                        + spec_p384_nat_bit(u, (384 - steps) as nat)),
{
    lemma_p384_pow2_384_eq_pow_384();
    if u < pow_384() {
        vstd::arithmetic::div_mod::lemma_basic_div(u as int, pow_384() as int);
    }
    assert(u / 1 == u);
    if 1 <= steps && steps <= 384 {
        let bit_pos: nat = (384 - steps) as nat;
        let sm1: nat = (steps - 1) as nat;
        assert(((384 - sm1) as nat) == bit_pos + 1);
        lemma_p384_pow2_pos(bit_pos);
        let pk: nat = spec_p384_pow2(bit_pos);
        reveal(spec_p384_pow2);
        assert(spec_p384_pow2(bit_pos + 1) == 2 * pk);
        assert(2 * pk == pk * 2);
        vstd::arithmetic::div_mod::lemma_div_denominator(u as int, pk as int, 2);
        let q: nat = u / pk;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q as int, 2);
        vstd::arithmetic::div_mod::lemma_mod_bound(q as int, 2);
    }
}

proof fn lemma_p384_inf_jac_to_affine()
    ensures
        spec_p384_jac_to_affine(P384JacSpec { x: 1, y: 1, z: 0 }) == P384Affine::Infinity,
{
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    lemma_mod_small_int(0, spec_p384_p() as int);
}

proof fn lemma_p384_jac_z1_to_affine(x: nat, y: nat)
    requires
        spec_on_p384_affine(x, y),
    ensures
        spec_on_p384_jacobian_vals(x, y, 1),
        spec_p384_jac_to_affine(P384JacSpec { x, y, z: 1 }) == (P384Affine::Finite { x, y }),
{
    lemma_p384_constants_facts();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_on_p384_affine_to_jacobian(x, y);
    let pt = P384JacSpec { x, y, z: 1 };
    lemma_p384_jac_to_affine_wf(pt);
    lemma_mod_small_int(1, pi);
    lemma_mod_small_int(x as int, pi);
    lemma_mod_small_int(y as int, pi);
    let (ax, ay) = match spec_p384_jac_to_affine(pt) {
        P384Affine::Finite { x: ax, y: ay } => (ax, ay),
        P384Affine::Infinity => { return; }
    };
    assert((ax as int) * 1 * 1 == (ax as int));
    assert((ay as int) * 1 * 1 * 1 == (ay as int));
    lemma_mod_small_int(ax as int, pi);
    lemma_mod_small_int(ay as int, pi);
    assert(ax == x && ay == y);
}

proof fn lemma_p384_add_four_swap(a: P384Affine, b: P384Affine, c: P384Affine, d: P384Affine)
    requires
        spec_p384_affine_wf(a),
        spec_p384_affine_wf(b),
        spec_p384_affine_wf(c),
        spec_p384_affine_wf(d),
    ensures
        spec_p384_add_affine(spec_p384_add_affine(a, b), spec_p384_add_affine(c, d))
            == spec_p384_add_affine(spec_p384_add_affine(a, c), spec_p384_add_affine(b, d)),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_add_affine_wf(a, b);
    lemma_p384_add_affine_wf(c, d);
    lemma_p384_add_affine_wf(b, c);
    lemma_p384_add_affine_wf(b, d);
    lemma_p384_add_affine_wf(c, b);
    lemma_p384_add_affine_wf(a, c);
    lemma_p384_add_assoc(a, b, spec_p384_add_affine(c, d));
    lemma_p384_add_assoc(b, c, d);
    lemma_p384_add_comm(b, c);
    lemma_p384_add_assoc(c, b, d);
    lemma_p384_add_assoc(a, c, spec_p384_add_affine(b, d));
}

proof fn lemma_p384_scalar_mul_2m_plus_bit(m: nat, bit: nat, pt: P384Affine)
    requires
        spec_p384_affine_wf(pt),
        bit == 0 || bit == 1,
    ensures
        spec_p384_affine_wf(spec_p384_scalar_mul(m, pt)),
        spec_p384_affine_wf(spec_p384_scalar_mul(bit, pt)),
        spec_p384_scalar_mul(2 * m + bit, pt)
            == spec_p384_add_affine(
                spec_p384_add_affine(spec_p384_scalar_mul(m, pt), spec_p384_scalar_mul(m, pt)),
                spec_p384_scalar_mul(bit, pt),
            ),
        bit == 0 ==> spec_p384_scalar_mul(bit, pt) == P384Affine::Infinity,
        bit == 1 ==> spec_p384_scalar_mul(bit, pt) == pt,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_scalar_mul_wf(m, pt);
    lemma_p384_scalar_mul_wf(2 * m, pt);
    lemma_p384_scalar_mul_wf(bit, pt);
    assert(2 * m == m + m);
    lemma_p384_scalar_mul_add(m, m, pt);
    lemma_p384_scalar_mul_add(2 * m, bit, pt);
    if bit == 0 {
        assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
    } else {
        assert(((1nat - 1) as nat) == 0);
        assert(spec_p384_scalar_mul(0, pt) == P384Affine::Infinity);
        assert(spec_p384_scalar_mul(1, pt) == spec_p384_add_affine(pt, P384Affine::Infinity));
        lemma_p384_add_identity(pt);
    }
}

/// Shamir loop refinement theorem: after `steps` MSB-first iterations (`0 <= steps <= 384`),
/// projecting the Jacobian accumulator to affine coordinates yields
/// `[msb_prefix(u1, steps)] * G + [msb_prefix(u2, steps)] * Q`.
pub proof fn lemma_p384_shamir_loop_affine(
    gx: nat,
    gy: nat,
    u1: nat,
    qx: nat,
    qy: nat,
    u2: nat,
    steps: nat,
)
    requires
        spec_on_p384_affine(gx, gy),
        spec_on_p384_affine(qx, qy),
        u1 < pow_384(),
        u2 < pow_384(),
        steps <= 384,
    ensures
        spec_p384_jac_to_affine(
            spec_p384_shamir_loop(
                P384JacSpec { x: gx, y: gy, z: 1 },
                u1,
                P384JacSpec { x: qx, y: qy, z: 1 },
                u2,
                steps,
            ),
        )
            == spec_p384_add_affine(
                spec_p384_scalar_mul(
                    spec_p384_msb_prefix(u1, steps),
                    P384Affine::Finite { x: gx, y: gy },
                ),
                spec_p384_scalar_mul(
                    spec_p384_msb_prefix(u2, steps),
                    P384Affine::Finite { x: qx, y: qy },
                ),
            ),
    decreases steps,
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    let g_std = P384JacSpec { x: gx, y: gy, z: 1 };
    let q_std = P384JacSpec { x: qx, y: qy, z: 1 };
    let g_aff = P384Affine::Finite { x: gx, y: gy };
    let q_aff = P384Affine::Finite { x: qx, y: qy };
    reveal(spec_p384_shamir_loop);
    if steps == 0 {
        lemma_p384_inf_jac_to_affine();
        lemma_p384_msb_prefix_props(u1, 0);
        lemma_p384_msb_prefix_props(u2, 0);
        assert(spec_p384_scalar_mul(0, g_aff) == P384Affine::Infinity);
        assert(spec_p384_scalar_mul(0, q_aff) == P384Affine::Infinity);
        lemma_p384_add_identity(P384Affine::Infinity);
    } else {
        let sm1: nat = (steps - 1) as nat;
        let bit_pos: nat = (384 - steps) as nat;
        lemma_p384_shamir_loop_affine(gx, gy, u1, qx, qy, u2, sm1);
        lemma_p384_jac_z1_to_affine(gx, gy);
        lemma_p384_jac_z1_to_affine(qx, qy);
        lemma_p384_shamir_loop_on_curve(g_std, u1, q_std, u2, sm1);
        let prev = spec_p384_shamir_loop(g_std, u1, q_std, u2, sm1);
        lemma_p384_jac_double_on_curve(prev);
        lemma_p384_jac_double_affine(prev);
        let d = spec_p384_jac_double(prev);
        lemma_p384_jac_to_affine_wf(d);
        let d_aff = spec_p384_jac_to_affine(d);

        let b1 = spec_p384_nat_bit(u1, bit_pos);
        let b2 = spec_p384_nat_bit(u2, bit_pos);
        lemma_p384_msb_prefix_props(u1, steps);
        lemma_p384_msb_prefix_props(u2, steps);
        let a1 = spec_p384_msb_prefix(u1, sm1);
        let a2 = spec_p384_msb_prefix(u2, sm1);
        lemma_p384_scalar_mul_2m_plus_bit(a1, b1, g_aff);
        lemma_p384_scalar_mul_2m_plus_bit(a2, b2, q_aff);
        let p1 = spec_p384_scalar_mul(a1, g_aff);
        let p2 = spec_p384_scalar_mul(a2, q_aff);
        let bg = spec_p384_scalar_mul(b1, g_aff);
        let bq = spec_p384_scalar_mul(b2, q_aff);

        lemma_p384_add_four_swap(p1, p2, p1, p2);
        lemma_p384_add_affine_wf(p1, p1);
        lemma_p384_add_affine_wf(p2, p2);
        lemma_p384_add_affine_wf(d_aff, bg);

        let after_g = if b1 != 0 {
            spec_p384_jac_add(d, g_std)
        } else {
            d
        };
        if b1 != 0 {
            lemma_p384_jac_add_on_curve(d, g_std);
            lemma_p384_jac_add_affine(d, g_std);
        } else {
            lemma_p384_add_identity(d_aff);
        }
        assert(spec_p384_jac_to_affine(after_g) == spec_p384_add_affine(d_aff, bg));

        if b2 != 0 {
            lemma_p384_jac_add_affine(after_g, q_std);
        } else {
            lemma_p384_add_identity(spec_p384_add_affine(d_aff, bg));
        }

        lemma_p384_add_assoc(d_aff, bg, bq);
        lemma_p384_add_four_swap(
            spec_p384_add_affine(p1, p1),
            spec_p384_add_affine(p2, p2),
            bg,
            bq,
        );
    }
}

/// Equivalence between `spec_p384_shamir_x` (Jacobian Shamir + Fermat inversion) and textbook
/// affine dual scalar multiplication `[u1] * G + [u2] * Q`.
pub proof fn lemma_p384_shamir_x_eq_affine(
    gx: nat,
    gy: nat,
    u1: nat,
    qx: nat,
    qy: nat,
    u2: nat,
)
    requires
        spec_on_p384_affine(gx, gy),
        spec_on_p384_affine(qx, qy),
        u1 < pow_384(),
        u2 < pow_384(),
    ensures
        spec_p384_shamir_x(gx, gy, u1, qx, qy, u2)
            == (match spec_p384_add_affine(
                spec_p384_scalar_mul(u1, P384Affine::Finite { x: gx, y: gy }),
                spec_p384_scalar_mul(u2, P384Affine::Finite { x: qx, y: qy }),
            ) {
                P384Affine::Infinity => None,
                P384Affine::Finite { x, .. } => Some(x),
            }),
{
    hide(spec_p384_add_affine);
    hide(spec_p384_p);
    hide(spec_p384_b);
    lemma_p384_p_gt_3();
    let p = spec_p384_p();
    let pi = p as int;
    lemma_mod_small_int(gx as int, pi);
    lemma_mod_small_int(gy as int, pi);
    lemma_mod_small_int(qx as int, pi);
    lemma_mod_small_int(qy as int, pi);
    reveal(spec_p384_shamir_x);
    let g_std = P384JacSpec { x: gx, y: gy, z: 1 };
    let q_std = P384JacSpec { x: qx, y: qy, z: 1 };
    lemma_p384_jac_z1_to_affine(gx, gy);
    lemma_p384_jac_z1_to_affine(qx, qy);
    lemma_p384_shamir_loop_on_curve(g_std, u1, q_std, u2, 384);
    let acc = spec_p384_shamir_loop(g_std, u1, q_std, u2, 384);
    lemma_mod_small_int(acc.x as int, pi);
    lemma_mod_small_int(acc.z as int, pi);
    lemma_p384_shamir_loop_affine(gx, gy, u1, qx, qy, u2, 384);
    lemma_p384_msb_prefix_props(u1, 384);
    lemma_p384_msb_prefix_props(u2, 384);
    if acc.z != 0 {
        lemma_p384_pow_mod_congr(acc.z, acc.z % p, (p - 2) as nat, p);
        lemma_p384_pow_mod_eq_shared(acc.z, (p - 2) as nat, p);
        let z_inv = spec_p384_pow_mod(acc.z, (p - 2) as nat, p);
        assert(spec_p384_fp_inv(acc.z % p) == z_inv);
        lemma_p384_mod_idem_nat(z_inv * z_inv, p);
        lemma_p384_mod_mul_nat(acc.x, acc.x, (z_inv * z_inv) % p, z_inv * z_inv, p);
        lemma_ring_mul_assoc3(acc.x as int, z_inv as int, z_inv as int);
        assert(acc.x * z_inv * z_inv == acc.x * (z_inv * z_inv));
    }
}

/// Textbook FIPS 186-5 / SEC1 §4.1.4 ECDSA P-384 verification specification over raw
/// uncompressed public key `0x04 || Q_x || Q_y` (97 bytes), `SHA-384` digest (48 bytes),
/// and big-endian signature integers `(r, s)` (48 bytes each).
pub open spec fn spec_ecdsa_p384_verify(
    pub_uncompressed: Seq<u8>,
    msg_hash: Seq<u8>,
    r_bytes: Seq<u8>,
    s_bytes: Seq<u8>,
) -> bool {
    if pub_uncompressed.len() != 97
        || msg_hash.len() != 48
        || r_bytes.len() != 48
        || s_bytes.len() != 48
        || pub_uncompressed[0] != 0x04
    {
        false
    } else {
        let n = spec_p384_n();
        let r = spec_be_bytes_prefix(r_bytes, 48);
        let s = spec_be_bytes_prefix(s_bytes, 48);
        let qx = spec_be_bytes_prefix(pub_uncompressed.subrange(1, 49), 48);
        let qy = spec_be_bytes_prefix(pub_uncompressed.subrange(49, 97), 48);
        if !(1 <= r && r < n && 1 <= s && s < n && spec_on_p384_affine(qx, qy)) {
            false
        } else {
            let z = spec_be_bytes_prefix(msg_hash, 48) % n;
            let w = spec_p384_fn_inv(s);
            let u1 = (z * w) % n;
            let u2 = (r * w) % n;
            let c = spec_p384_add_affine(
                spec_p384_scalar_mul(u1, spec_p384_g()),
                spec_p384_scalar_mul(u2, P384Affine::Finite { x: qx, y: qy }),
            );
            match c {
                P384Affine::Infinity => false,
                P384Affine::Finite { x, .. } => (x % n) == r,
            }
        }
    }
}

/// Verify a raw ECDSA P-384 signature `(r_bytes, s_bytes)` over `msg_hash` (`SHA-384` digest)
/// against an uncompressed 97-byte SEC1 public key `0x04 || Q_x || Q_y`, including
/// FIPS 186-5 / SEC1 §4.1.4 Weierstrass curve-membership validation of `Q`.
/// @ct_contract(id = P384EcdsaVerifyRaw, ret = bool)
pub fn p384_ecdsa_verify_raw(
    pub_uncompressed: &[u8; 97],
    msg_hash: &[u8; 48],
    r_bytes: &[u8; 48],
    s_bytes: &[u8; 48],
) -> (ok: bool)
    ensures
        ok <==> spec_ecdsa_p384_verify(pub_uncompressed@, msg_hash@, r_bytes@, s_bytes@),
        ok ==> (
            pub_uncompressed@[0] == 0x04
            && 1 <= spec_be48_val(r_bytes) < spec_p384_n()
            && 1 <= spec_be48_val(s_bytes) < spec_p384_n()
            && spec_on_p384_affine(
                spec_be_bytes_prefix(pub_uncompressed@.subrange(1, 49), 48),
                spec_be_bytes_prefix(pub_uncompressed@.subrange(49, 97), 48),
            )
        ),
{
    if pub_uncompressed[0] != 0x04 {
        proof {}
        return false;
    }
    let mut qx_bytes = [0u8; 48];
    let mut qy_bytes = [0u8; 48];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|k: int| 0 <= k < i ==> #[trigger] qx_bytes@[k] == pub_uncompressed@[1 + k],
            forall|k: int| 0 <= k < i ==> #[trigger] qy_bytes@[k] == pub_uncompressed@[49 + k],
        decreases 48 - i,
    {
        qx_bytes[i] = pub_uncompressed[1 + i];
        qy_bytes[i] = pub_uncompressed[49 + i];
        i += 1;
    }

    let n = p384_n();
    let nm2 = p384_n_minus_2();
    let r = u384_from_be_bytes(r_bytes);
    let s = u384_from_be_bytes(s_bytes);
    if u384_is_zero(&r) || u384_is_zero(&s) {
        proof {}
        return false;
    }
    let (_, r_borrow) = u384_sub_raw(&r, &n);
    let (_, s_borrow) = u384_sub_raw(&s, &n);
    if r_borrow == 0 || s_borrow == 0 {
        proof {}
        return false;
    }

    let qx = u384_from_be_bytes(&qx_bytes);
    let qy = u384_from_be_bytes(&qy_bytes);
    proof {
        lemma_be_bytes_frame(qx_bytes@, pub_uncompressed@.subrange(1, 49), 48);
        lemma_be_bytes_frame(qy_bytes@, pub_uncompressed@.subrange(49, 97), 48);
    }
    if !p384_is_on_curve_affine(&qx, &qy) {
        proof {}
        return false;
    }

    let msg_u = u384_from_be_bytes(msg_hash);
    proof {
        lemma_p384_constants_facts();
        lemma_u384_val_bound(&msg_u);
    }
    let z = u384_reduce_once(&msg_u, &n);
    let w = p384_fn_pow_mod(&s, &nm2);
    let u1 = p384_fn_mul_mod(&z, &w);
    let u2 = p384_fn_mul_mod(&r, &w);

    let gx = p384_gx();
    let gy = p384_gy();
    proof {
        lemma_p384_basepoint_on_curve();
        assert(spec_on_p384_affine(spec_u384_val(&gx), spec_u384_val(&gy)));
        lemma_mod_small_int(spec_u384_val(&s) as int, spec_p384_n() as int);
        assert(spec_u384_val(&w) == spec_p384_fn_inv(spec_u384_val(&s)));
        assert((P384Affine::Finite { x: spec_u384_val(&gx), y: spec_u384_val(&gy) }) == spec_p384_g());
    }
    let vx = match p384_shamir_mul_x(&gx, &gy, &u1, &qx, &qy, &u2) {
        Some(x) => x,
        None => {
            proof {}
            return false;
        }
    };
    proof {
        lemma_p384_constants_facts();
        lemma_u384_val_bound(&vx);
    }
    let v = u384_reduce_once(&vx, &n);
    let eq = u384_eq(&v, &r);
    proof {}
    eq
}

/// Canonical ASN.1 DER ECDSA P-384 signature verification predicate over `msg_hash` (`48`B SHA-384).
pub open spec fn spec_ecdsa_p384_verify_der(
    pub_key: Seq<u8>,
    msg_hash: Seq<u8>,
    sig_der: Seq<u8>,
) -> bool {
    if sig_der.len() < 8 || sig_der.len() > 104 || sig_der[0] != 0x30u8 {
        false
    } else if 2 + (sig_der[1] as int) != sig_der.len() {
        false
    } else {
        match spec_decode_der_int48(sig_der, 2) {
            None => false,
            Some((r_bytes, pos1)) => match spec_decode_der_int48(sig_der, pos1) {
                None => false,
                Some((s_bytes, pos2)) =>
                    pos2 == sig_der.len()
                    && spec_ecdsa_p384_verify(pub_key, msg_hash, r_bytes, s_bytes),
            },
        }
    }
}

/// Verify an ASN.1 DER-encoded ECDSA P-384 signature `sig_der` over `msg_hash` (`SHA-384` digest).
#[inline(never)]
pub fn p384_ecdsa_verify_der(
    pub_uncompressed: &[u8; 97],
    msg_hash: &[u8; 48],
    sig_der: &[u8],
) -> (ok: bool)
    ensures
        ok <==> spec_ecdsa_p384_verify_der(pub_uncompressed@, msg_hash@, sig_der@),
        ok ==> exists|r_bytes: Seq<u8>, s_bytes: Seq<u8>|
            r_bytes.len() == 48
            && s_bytes.len() == 48
            && #[trigger] spec_ecdsa_p384_verify(pub_uncompressed@, msg_hash@, r_bytes, s_bytes),
{
    if sig_der.len() < 8 || sig_der.len() > 104 {
        return false;
    }
    if sig_der[0] != 0x30 {
        return false;
    }
    let seq_len = sig_der[1] as usize;
    if 2 + seq_len != sig_der.len() {
        return false;
    }
    let (r_bytes, pos1) = match decode_der_integer_48(sig_der, 2) {
        Some(p) => p,
        None => return false,
    };
    let (s_bytes, pos2) = match decode_der_integer_48(sig_der, pos1) {
        Some(p) => p,
        None => return false,
    };
    if pos2 != sig_der.len() {
        return false;
    }
    let ok = p384_ecdsa_verify_raw(pub_uncompressed, msg_hash, &r_bytes, &s_bytes);
    proof {
        if ok {
            assert(r_bytes@.len() == 48 && s_bytes@.len() == 48);
            assert(spec_ecdsa_p384_verify(pub_uncompressed@, msg_hash@, r_bytes@, s_bytes@));
        }
    }
    ok
}


} // verus!
