pub mod arith;
pub mod curve;
pub mod g_order;
pub mod sign;
pub mod sign_spec;
pub mod verify_arith;
pub mod verify_curve;
pub mod verify_ecdsa;
pub mod verify_group;

#[cfg(test)]
mod tests;

pub use arith::{
    U384x64, p384_fn_mul_mod, p384_fn_pow_mod, p384_fp_inv_mont64, p384_fp_mul_mod,
    p384_n_minus_2_64, p384_n64, p384_one64, p384_p64, p384_zero64, u384x64_add_mod, u384x64_cmov,
    u384x64_eq_ct, u384x64_from_be_bytes, u384x64_is_zero_ct, u384x64_reduce_once, u384x64_sub_mod,
    u384x64_to_be_bytes, zeroize_u32x12, zeroize_u384x64,
};
pub use curve::{
    P384Point64, p384_point_add_mixed_mont64, p384_point_base_scalar_mul_affine,
    p384_point_double_mont64, p384_point64_cmov, zeroize_p384_point64,
};
pub use sign::{
    build_p384_csr_der, build_self_signed_p384_cert_der, ct_is_zero_48, encode_der_integer_48,
    encode_der_integer_48_ct, p384_ecdsa_sign_der, p384_ecdsa_sign_raw, p384_keygen_from_seed,
    p384_public_key_uncompressed, zeroize_u8_48, zeroize_u8_145,
};
pub use verify_arith::*;
pub use verify_curve::*;
pub use verify_ecdsa::*;
pub use verify_group::*;

#[cfg(verus_only)]
pub use g_order::{
    lemma_p384_ecdsa_verify_scalar_recovery, lemma_p384_g_mul_mod_n, lemma_p384_g_order_n,
    lemma_p384_g_scalar_nonzero_not_inf, lemma_p384_g_wf, lemma_p384_scalar_mul_mul,
};
#[cfg(verus_only)]
pub use sign_spec::{
    lemma_der_int48_encode_decode_roundtrip, lemma_der_int48_skip_props,
    lemma_ecdsa_p384_sign_der_verify_completeness, lemma_ecdsa_p384_sign_verify_completeness,
    lemma_p384_nonce_k_in_range, spec_clamp_nonzero, spec_der_int48_skip, spec_der_int48_skip_from,
    spec_ecdsa_p384_signed_k, spec_encode_der_ecdsa_sig48, spec_encode_der_int48, spec_nonce_k0,
    spec_nonce_k1, spec_nonce_k2, spec_nonce_step_input, spec_nonce_t, spec_nonce_v0,
    spec_nonce_v1, spec_nonce_v2, spec_p384_affine_coords, spec_p384_nonce_k,
};

#[cfg(verus_only)]
use arith::spec_u384x64_val;

use vstd::prelude::*;

verus! {

/// Constant-time check that a 48-byte big-endian P-384 scalar `d` satisfies `1 <= d < n`.
pub fn p384_scalar_is_valid(d: &[u8; 48]) -> (ok: bool)
    ensures
        ok <==> (1 <= spec_be48_val(d) && spec_be48_val(d) < spec_p384_n()),
{
    let mut x = u384x64_from_be_bytes(d);
    let n = p384_n64();
    let is_zero = u384x64_is_zero_ct(&x);
    let mut red = u384x64_reduce_once(&x, &n);
    let lt_n = u384x64_eq_ct(&x, &red);
    let nz: u64 = 1u64 - is_zero;
    let ok_u64 = crate::aead::ct_barrier_u64(nz & lt_n);
    proof {
        assert(spec_u384x64_val(&x) == spec_be48_val(d));
        assert(spec_u384x64_val(&n) == spec_p384_n());
        assert(spec_p384_n() > 0) by (compute_only);
        assert(arith::pow_384() < 2 * spec_p384_n()) by (compute_only);
        arith::lemma_u384x64_val_bound(&x);
        assert((is_zero == 0u64) <==> spec_u384x64_val(&x) >= 1);
        if spec_u384x64_val(&x) < spec_u384x64_val(&n) {
            vstd::arithmetic::div_mod::lemma_small_mod(spec_u384x64_val(&x), spec_u384x64_val(&n));
            assert(spec_u384x64_val(&red) == spec_u384x64_val(&x));
            assert(lt_n == 1u64);
        } else {
            assert(spec_u384x64_val(&red) < spec_u384x64_val(&n));
            assert(spec_u384x64_val(&red) != spec_u384x64_val(&x));
            assert(lt_n == 0u64);
        }
        assert((nz & lt_n) == if is_zero == 0u64 && lt_n == 1u64 { 1u64 } else { 0u64 })
            by (bit_vector)
            requires is_zero <= 1u64, nz == 1u64 - is_zero, lt_n <= 1u64;
    }
    zeroize_u384x64(&mut x);
    zeroize_u384x64(&mut red);
    ok_u64 != 0u64
}

} // verus!
