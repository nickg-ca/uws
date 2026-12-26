//! Constant-time, Verus-verified ECDSA P-384 key generation, public keys and deterministic signing.
//!
//! All secrets (private scalar, nonce, nonce inverse, HMAC chaining values and message buffers)
//! are wiped with `#[inline(never)]` zeroizers that survive in the `x86_64-unknown-uefi` release
//! build. The nonce is a single-round RFC 6979 derivation with HMAC-SHA384 (384 output bits).
use vstd::prelude::*;

use crate::aead::{ct_barrier_u8, ct_barrier_u64};
use crate::hmac_sha384::hmac_sha384;
use crate::p384::arith::{
    ct_nonzero_u64, p384_fn_mul_mod, p384_fn_pow_mod, p384_n_minus_2_64, p384_n64, p384_one64,
    p384_zero64, u384x64_add_mod, u384x64_add_raw, u384x64_cmov, u384x64_from_be_bytes,
    u384x64_is_zero_ct, u384x64_reduce_once, u384x64_sub_raw, u384x64_to_be_bytes, zeroize_u384x64,
};
use crate::p384::curve::p384_point_base_scalar_mul_affine;

verus! {

#[cfg(verus_only)]
use crate::hmac_sha384::spec_hmac_sha384;
#[cfg(verus_only)]
use crate::math::{lemma_be_bytes_frame, spec_be_bytes_prefix};
#[cfg(verus_only)]
use crate::p384::arith::{
    lemma_p384_constants64_facts, lemma_u384x64_val_bound, pow_384, spec_u384x64_val, U384x64,
};
#[cfg(verus_only)]
use crate::p384::g_order::lemma_p384_g_scalar_nonzero_not_inf;
#[cfg(verus_only)]
use crate::p384::sign_spec::{
    lemma_der_int48_skip_props, spec_clamp_nonzero, spec_der_int48_skip,
    spec_der_int48_skip_from, spec_ecdsa_p384_signed_k, spec_encode_der_ecdsa_sig48,
    spec_encode_der_int48, spec_nonce_k0, spec_nonce_k1, spec_nonce_k2, spec_nonce_step_input,
    spec_nonce_t, spec_nonce_v0, spec_nonce_v1, spec_nonce_v2, spec_p384_affine_coords,
    spec_p384_nonce_k,
};
#[cfg(verus_only)]
use crate::p384::{
    lemma_p384_fn_inv_mul, spec_be48_val, spec_on_p384_affine, spec_p384_affine_wf,
    spec_p384_fn_inv, spec_p384_g, spec_p384_n, spec_p384_p, spec_p384_scalar_mul, P384Affine,
};

// ---------------------------------------------------------------------------
// Zeroizers (DCE-resistant: `#[inline(never)]` + `ct_barrier` write and OR-readback)
// ---------------------------------------------------------------------------

/// Constant-time zeroization of a 48-byte secret buffer.
#[inline(never)]
pub fn zeroize_u8_48(buf: &mut [u8; 48])
    ensures
        forall|k: int| 0 <= k < 48 ==> final(buf)@[k] == 0u8,
{
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u8,
        decreases 48 - i,
    {
        buf[i] = ct_barrier_u8(0u8);
        i += 1;
    }
    let mut sink: u8 = 0;
    let mut j: usize = 0;
    while j < 48
        invariant
            0 <= j <= 48,
            forall|k: int| 0 <= k < 48 ==> buf@[k] == 0u8,
        decreases 48 - j,
    {
        sink = sink | buf[j];
        j += 1;
    }
    let _ = ct_barrier_u8(sink);
}

/// Constant-time zeroization of a 145-byte secret buffer (`V || sep || x || h`).
#[inline(never)]
pub fn zeroize_u8_145(buf: &mut [u8; 145])
    ensures
        forall|k: int| 0 <= k < 145 ==> final(buf)@[k] == 0u8,
{
    let mut i: usize = 0;
    while i < 145
        invariant
            0 <= i <= 145,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u8,
        decreases 145 - i,
    {
        buf[i] = ct_barrier_u8(0u8);
        i += 1;
    }
    let mut sink: u8 = 0;
    let mut j: usize = 0;
    while j < 145
        invariant
            0 <= j <= 145,
            forall|k: int| 0 <= k < 145 ==> buf@[k] == 0u8,
        decreases 145 - j,
    {
        sink = sink | buf[j];
        j += 1;
    }
    let _ = ct_barrier_u8(sink);
}

// ---------------------------------------------------------------------------
// Small proof helpers
// ---------------------------------------------------------------------------

proof fn lemma_p384_n_bounds()
    ensures
        pow_384() < 2 * spec_p384_n(),
        spec_p384_p() < 2 * spec_p384_n(),
        pow_384() < 2 * ((spec_p384_n() - 1) as nat),
        spec_p384_n() > 3,
{
    assert(pow_384() < 2 * spec_p384_n() && spec_p384_p() < 2 * spec_p384_n()
        && pow_384() < 2 * ((spec_p384_n() - 1) as nat) && spec_p384_n() > 3) by (compute_only);
}

/// `s = k^-1 (z + r d) mod m` satisfies `k s == z + r d (mod m)`.
proof fn lemma_ecdsa_sign_congruence(
    m: nat,
    k: nat,
    k_inv: nat,
    z: nat,
    r: nat,
    d: nat,
    rd: nat,
    zrd: nat,
    s: nat,
)
    requires
        m > 1,
        z < m,
        (k * k_inv) % m == 1,
        rd == (r * d) % m,
        zrd == (z + rd) % m,
        s == (k_inv * zrd) % m,
    ensures
        zrd == (z + r * d) % m,
        (k * s) % m == (z + r * d) % m,
{
    let mi = m as int;
    vstd::arithmetic::div_mod::lemma_small_mod(z, m);
    vstd::arithmetic::div_mod::lemma_small_mod(rd, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z as int, rd as int, mi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z as int, (r * d) as int, mi);
    assert(zrd == (z + r * d) % m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(k as int, (k_inv * zrd) as int, mi);
    assert(k * (k_inv * zrd) == (k * k_inv) * zrd) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left((k * k_inv) as int, zrd as int, mi);
    vstd::arithmetic::div_mod::lemma_small_mod(zrd, m);
    assert(1nat * zrd == zrd);
}

// ---------------------------------------------------------------------------
// Key generation and public key
// ---------------------------------------------------------------------------

/// Derive a private scalar `d = (seed mod (n - 1)) + 1` in `[1, n)` from 48 uniform random bytes.
/// (Statistical distance from uniform is `< 2^-190`; the seed must come from a CSPRNG.)
#[inline(never)]
/// @ct_contract(id = P384KeygenFromSeed, secret(seed))
pub fn p384_keygen_from_seed(seed: &[u8; 48]) -> (priv_scalar: [u8; 48])
    ensures
        1 <= spec_be_bytes_prefix(priv_scalar@, 48) < spec_p384_n(),
        spec_be_bytes_prefix(priv_scalar@, 48)
            == spec_be_bytes_prefix(seed@, 48) % ((spec_p384_n() - 1) as nat) + 1,
{
    let n = p384_n64();
    let one = p384_one64();
    proof {
        lemma_p384_constants64_facts();
        lemma_p384_n_bounds();
    }
    let (nm1, _borrow) = u384x64_sub_raw(&n, &one);
    proof {
        lemma_u384x64_val_bound(&nm1);
        assert(spec_u384x64_val(&nm1) == (spec_p384_n() - 1) as nat);
    }
    let mut s = u384x64_from_be_bytes(seed);
    proof {
        lemma_u384x64_val_bound(&s);
    }
    let mut r = u384x64_reduce_once(&s, &nm1);
    zeroize_u384x64(&mut s);
    let (mut d, _carry) = u384x64_add_raw(&r, &one);
    proof {
        let nm1v = (spec_p384_n() - 1) as nat;
        assert(spec_u384x64_val(&r) < nm1v);
        lemma_u384x64_val_bound(&d);
        assert(spec_u384x64_val(&d) == spec_u384x64_val(&r) + 1);
    }
    zeroize_u384x64(&mut r);
    let out = u384x64_to_be_bytes(&d);
    zeroize_u384x64(&mut d);
    out
}

/// Uncompressed 97-byte SEC1 public key `0x04 || X || Y` for `priv_scalar` (`(0, 0)` coordinates
/// for the point at infinity, i.e. a scalar `0 mod n`).
#[inline(never)]
/// @ct_contract(id = P384PublicKey, secret(priv_scalar), exit_pub(sret))
pub fn p384_public_key_uncompressed(priv_scalar: &[u8; 48]) -> (pub_key: [u8; 97])
    ensures
        pub_key@[0] == 0x04,
        (
            spec_be_bytes_prefix(pub_key@.subrange(1, 49), 48),
            spec_be_bytes_prefix(pub_key@.subrange(49, 97), 48),
        ) == spec_p384_affine_coords(
            spec_p384_scalar_mul(spec_be_bytes_prefix(priv_scalar@, 48), spec_p384_g()),
        ),
{
    let mut d = u384x64_from_be_bytes(priv_scalar);
    let (ax0, ay0, inf) = p384_point_base_scalar_mul_affine(&d);
    zeroize_u384x64(&mut d);
    let zero = p384_zero64();
    let ax = u384x64_cmov(&ax0, &zero, inf);
    let ay = u384x64_cmov(&ay0, &zero, inf);
    let xb = u384x64_to_be_bytes(&ax);
    let yb = u384x64_to_be_bytes(&ay);
    let mut out = [0u8; 97];
    out[0] = 0x04;
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            out@[0] == 0x04,
            forall|idx: int| 0 <= idx < i ==> out@[1 + idx] == xb@[idx] && out@[49 + idx] == yb@[idx],
        decreases 48 - i,
    {
        out[1 + i] = xb[i];
        out[49 + i] = yb[i];
        i += 1;
    }
    proof {
        lemma_be_bytes_frame(out@.subrange(1, 49), xb@, 48);
        lemma_be_bytes_frame(out@.subrange(49, 97), yb@, 48);
        let pt = spec_p384_scalar_mul(spec_be_bytes_prefix(priv_scalar@, 48), spec_p384_g());
        if inf == 1 {
            assert(pt == P384Affine::Infinity);
            assert(spec_u384x64_val(&ax) == 0 && spec_u384x64_val(&ay) == 0);
        } else {
            assert(pt == (P384Affine::Finite {
                x: spec_u384x64_val(&ax0),
                y: spec_u384x64_val(&ay0),
            }));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Deterministic signing
// ---------------------------------------------------------------------------

/// Build the 145-byte HMAC input `V || sep || x || h`.
#[inline(never)]
pub fn p384_nonce_step_input(v: &[u8; 48], sep: u8, x: &[u8; 48], h: &[u8; 48]) -> (out: [u8; 145])
    ensures
        out@ == spec_nonce_step_input(v@, sep, x@, h@),
{
    let mut out = [0u8; 145];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|k: int| 0 <= k < i ==> out@[k] == v@[k],
        decreases 48 - i,
    {
        out[i] = v[i];
        i += 1;
    }
    out[48] = sep;
    let mut j: usize = 0;
    while j < 48
        invariant
            0 <= j <= 48,
            forall|k: int| 0 <= k < 48 ==> out@[k] == v@[k],
            out@[48] == sep,
            forall|k: int| 0 <= k < j ==> out@[49 + k] == x@[k],
        decreases 48 - j,
    {
        out[49 + j] = x[j];
        j += 1;
    }
    let mut m: usize = 0;
    while m < 48
        invariant
            0 <= m <= 48,
            forall|k: int| 0 <= k < 48 ==> out@[k] == v@[k],
            out@[48] == sep,
            forall|k: int| 0 <= k < 48 ==> out@[49 + k] == x@[k],
            forall|k: int| 0 <= k < m ==> out@[97 + k] == h@[k],
        decreases 48 - m,
    {
        out[97 + m] = h[m];
        m += 1;
    }
    proof {
        assert(out@ =~= spec_nonce_step_input(v@, sep, x@, h@));
    }
    out
}

/// Deterministic ECDSA P-384 signing over `msg_hash` (`SHA-384` digest): raw `r (48) || s (48)`.
///
/// # Caller contract
/// `priv_scalar` MUST be a valid P-384 private scalar in `[1, n)` (e.g., generated by
/// [`p384_keygen_from_seed`]). To preserve the M1 constant-time contract, this function
/// performs no secret-dependent early return on `priv_scalar`; out-of-range scalars are
/// reduced mod `n` branchlessly.
#[inline(never)]
#[allow(unused_variables)]
/// @ct_contract(id = P384EcdsaSignRaw, secret(priv_scalar, msg_hash), exit_pub(sret))
pub fn p384_ecdsa_sign_raw(priv_scalar: &[u8; 48], msg_hash: &[u8; 48]) -> (sig: [u8; 96])
    ensures
        exists|h2o: Seq<u8>|
            h2o.len() == 48
            && spec_be_bytes_prefix(h2o, 48) == spec_be_bytes_prefix(msg_hash@, 48) % spec_p384_n()
            && #[trigger] spec_ecdsa_p384_signed_k(
                priv_scalar@,
                msg_hash@,
                sig@,
                spec_p384_nonce_k(priv_scalar@, h2o),
            ),
{
    let n = p384_n64();
    let nm2 = p384_n_minus_2_64();
    proof {
        lemma_p384_constants64_facts();
        lemma_p384_n_bounds();
    }
    let mut d_be = u384x64_from_be_bytes(priv_scalar);
    proof {
        lemma_u384x64_val_bound(&d_be);
    }
    let mut d = u384x64_reduce_once(&d_be, &n);
    let ghost d_val: nat = spec_u384x64_val(&d);
    zeroize_u384x64(&mut d_be);
    let z_be = u384x64_from_be_bytes(msg_hash);
    proof {
        lemma_u384x64_val_bound(&z_be);
    }
    let z = u384x64_reduce_once(&z_be, &n);
    let ghost z_val: nat = spec_u384x64_val(&z);
    let z_bytes = u384x64_to_be_bytes(&z);
    proof {
        assert(spec_be_bytes_prefix(z_bytes@, 48) == z_val);
    }

    // RFC 6979 section 3.2 with HMAC-SHA384: K1, V1, K2, V2, T.
    let v0 = [0x01u8; 48];
    let k0 = [0x00u8; 48];
    proof {
        assert(v0@ =~= spec_nonce_v0());
        assert(k0@ =~= spec_nonce_k0());
    }
    let mut in1 = p384_nonce_step_input(&v0, 0x00, priv_scalar, &z_bytes);
    let mut k1 = hmac_sha384(&k0, &in1);
    let ghost k1_g = k1@;
    zeroize_u8_145(&mut in1);
    let mut v1 = hmac_sha384(&k1, &v0);
    let ghost v1_g = v1@;
    let mut in2 = p384_nonce_step_input(&v1, 0x01, priv_scalar, &z_bytes);
    let mut k2 = hmac_sha384(&k1, &in2);
    let ghost k2_g = k2@;
    zeroize_u8_145(&mut in2);
    zeroize_u8_48(&mut k1);
    let mut v2 = hmac_sha384(&k2, &v1);
    let ghost v2_g = v2@;
    zeroize_u8_48(&mut v1);
    let mut t = hmac_sha384(&k2, &v2);
    zeroize_u8_48(&mut k2);
    zeroize_u8_48(&mut v2);
    proof {
        assert(k1_g == spec_nonce_k1(priv_scalar@, z_bytes@));
        assert(v1_g == spec_nonce_v1(priv_scalar@, z_bytes@));
        assert(k2_g == spec_nonce_k2(priv_scalar@, z_bytes@));
        assert(v2_g == spec_nonce_v2(priv_scalar@, z_bytes@));
        assert(t@ == spec_nonce_t(priv_scalar@, z_bytes@));
    }
    let ghost t_g = t@;
    let mut k_be = u384x64_from_be_bytes(&t);
    zeroize_u8_48(&mut t);
    proof {
        lemma_u384x64_val_bound(&k_be);
    }
    let mut k_raw = u384x64_reduce_once(&k_be, &n);
    zeroize_u384x64(&mut k_be);
    let k_zero = u384x64_is_zero_ct(&k_raw);
    let one = p384_one64();
    let mut k = u384x64_cmov(&k_raw, &one, k_zero);
    let ghost k_val: nat = spec_u384x64_val(&k);
    zeroize_u384x64(&mut k_raw);
    proof {
        assert(k_val == spec_p384_nonce_k(priv_scalar@, z_bytes@));
        crate::p384::sign_spec::lemma_p384_nonce_k_in_range(priv_scalar@, z_bytes@);
        lemma_p384_g_scalar_nonzero_not_inf(k_val);
    }

    let (rx, mut ry, inf) = p384_point_base_scalar_mul_affine(&k);
    zeroize_u384x64(&mut ry);
    proof {
        assert(inf == 0);
        lemma_u384x64_val_bound(&rx);
    }
    let r = u384x64_reduce_once(&rx, &n);
    let ghost r_val: nat = spec_u384x64_val(&r);

    let mut k_inv = p384_fn_pow_mod(&k, &nm2);
    let ghost k_inv_val: nat = spec_u384x64_val(&k_inv);
    zeroize_u384x64(&mut k);
    let mut rd = p384_fn_mul_mod(&r, &d);
    let ghost rd_val: nat = spec_u384x64_val(&rd);
    zeroize_u384x64(&mut d);
    let mut z_plus_rd = u384x64_add_mod(&z, &rd, &n);
    let ghost zrd_val: nat = spec_u384x64_val(&z_plus_rd);
    zeroize_u384x64(&mut rd);
    let s = p384_fn_mul_mod(&k_inv, &z_plus_rd);
    let ghost s_val: nat = spec_u384x64_val(&s);
    zeroize_u384x64(&mut k_inv);
    zeroize_u384x64(&mut z_plus_rd);

    let rb = u384x64_to_be_bytes(&r);
    let sb = u384x64_to_be_bytes(&s);
    let mut sig = [0u8; 96];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|idx: int| 0 <= idx < i ==> sig@[idx] == rb@[idx] && sig@[48 + idx] == sb@[idx],
        decreases 48 - i,
    {
        sig[i] = rb[i];
        sig[48 + i] = sb[i];
        i += 1;
    }
    proof {
        let nv = spec_p384_n();
        lemma_be_bytes_frame(sig@.subrange(0, 48), rb@, 48);
        lemma_be_bytes_frame(sig@.subrange(48, 96), sb@, 48);
        assert(spec_be_bytes_prefix(sig@.subrange(0, 48), 48) == r_val);
        assert(spec_be_bytes_prefix(sig@.subrange(48, 96), 48) == s_val);
        vstd::arithmetic::div_mod::lemma_small_mod(k_val, nv);
        assert(k_inv_val == spec_p384_fn_inv(k_val));
        lemma_p384_fn_inv_mul(k_val);
        lemma_ecdsa_sign_congruence(
            nv,
            k_val,
            k_inv_val,
            z_val,
            r_val,
            d_val,
            rd_val,
            zrd_val,
            s_val,
        );
        assert(spec_ecdsa_p384_signed_k(priv_scalar@, msg_hash@, sig@, k_val));
        assert(spec_be_bytes_prefix(z_bytes@, 48) == spec_be_bytes_prefix(msg_hash@, 48) % nv);
    }
    sig
}

/// Encode a 48-byte big-endian unsigned integer as an ASN.1 DER `INTEGER` into `out[off..]`.
pub fn encode_der_integer_48(val: &[u8; 48], out: &mut [u8], off: usize) -> (written: usize)
    requires
        off + 51 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        3 <= written <= 51,
        written == spec_encode_der_int48(val@).len(),
        forall|j: int| 0 <= j < off ==> final(out)@[j] == old(out)@[j],
        final(out)@.subrange(off as int, (off + written) as int) == spec_encode_der_int48(val@),
{
    let mut skip: usize = 0;
    while skip < 47 && val[skip] == 0
        invariant
            0 <= skip <= 47,
            forall|j: int| 0 <= j < skip ==> val@[j] == 0u8,
            spec_der_int48_skip(val@) == spec_der_int48_skip_from(val@, skip as nat),
        decreases 47 - skip,
    {
        skip += 1;
    }
    let rem_len = 48 - skip;
    let needs_pad = (val[skip] & 0x80) != 0;
    let body_len = if needs_pad { rem_len + 1 } else { rem_len };

    out[off] = 0x02;
    out[off + 1] = body_len as u8;
    let mut pos = off + 2;
    if needs_pad {
        out[pos] = 0x00;
        pos += 1;
    }
    let _out_len = out.len();
    let mut i: usize = 0;
    while i < rem_len
        invariant
            0 <= i <= rem_len,
            skip + rem_len == 48,
            1 <= rem_len <= 48,
            pos <= off + 3,
            off + 51 <= _out_len,
            pos + rem_len <= _out_len,
            _out_len == out@.len(),
            out@.len() == old(out)@.len(),
            (skip as nat) == spec_der_int48_skip(val@),
            needs_pad == ((val@[skip as int] & 0x80u8) != 0u8),
            (body_len as int) == (if needs_pad { rem_len + 1 } else { rem_len as int }),
            (pos as int) == (if needs_pad { off + 3 } else { off + 2 }),
            forall|j: int| 0 <= j < off ==> #[trigger] out@[j] == old(out)@[j],
            out@[off as int] == 0x02u8,
            out@[(off + 1) as int] == (body_len as u8),
            needs_pad ==> out@[(off + 2) as int] == 0x00u8,
            forall|idx: int|
                pos <= idx < pos + i
                    ==> #[trigger] out@[idx] == val@[(skip as int) + (idx - (pos as int))],
        decreases rem_len - i,
    {
        out[pos + i] = val[skip + i];
        i += 1;
    }
    proof {
        let written_nat = 2 + body_len;
        assert(out@.subrange(off as int, (off + written_nat) as int) =~= spec_encode_der_int48(val@));
    }
    2 + body_len
}

/// Constant-time left byte-shift step on a 48-byte buffer (with trailing zero sentinel)
/// by `step` (`0` or `step` bytes).
fn ct_shl_step_48(buf: &mut [u8; 49], step: usize, do_shift: u8)
    requires
        1 <= step <= 32,
        do_shift <= 1,
    ensures
        do_shift == 0 ==> final(buf)@ == old(buf)@,
        do_shift == 1 ==> (forall|j: int|
            0 <= j < 48 ==> final(buf)@[j] == (if j + step < 48 { old(buf)@[j + step] } else { 0u8 })),
        final(buf)@[48] == old(buf)@[48],
{
    let ghost orig = buf@;
    let mask = ct_barrier_u8(0u8.wrapping_sub(do_shift));
    let mut j: usize = 0;
    while j < 48
        invariant
            0 <= j <= 48,
            1 <= step <= 32,
            do_shift <= 1,
            do_shift == 0 ==> mask == 0u8,
            do_shift == 1 ==> mask == 0xffu8,
            buf@[48] == orig[48],
            forall|k: int|
                0 <= k < j ==> buf@[k] == (if do_shift == 1 {
                    if k + step < 48 { orig[k + step] } else { 0u8 }
                } else {
                    orig[k]
                }),
            forall|k: int| j <= k < 48 ==> #[trigger] buf@[k] == orig[k],
        decreases 48 - j,
    {
        let cur = buf[j];
        let src = if j + step < 48 { buf[j + step] } else { 0u8 };
        let res = cur ^ (mask & (cur ^ src));
        assert(
            (do_shift == 0u8 ==> res == cur)
                && (do_shift == 1u8 ==> res == src)
        ) by (bit_vector)
            requires
                do_shift <= 1u8,
                do_shift == 0u8 ==> mask == 0u8,
                do_shift == 1u8 ==> mask == 0xffu8,
                res == (cur ^ (mask & (cur ^ src)));
        buf[j] = res;
        j += 1;
    }
    proof {
        if do_shift == 0 {
            assert(buf@ =~= orig);
        }
    }
}

/// Constant-time right byte-shift step on a 102-byte buffer by `step` (`0` or `step` bytes).
fn ct_shr_step_102(buf: &mut [u8; 102], step: usize, do_shift: u8)
    requires
        1 <= step <= 32,
        do_shift <= 1,
    ensures
        do_shift == 0 ==> final(buf)@ == old(buf)@,
        do_shift == 1 ==> (forall|j: int|
            0 <= j < 102 ==> final(buf)@[j] == (if j >= step { old(buf)@[j - step] } else { 0u8 })),
{
    let ghost orig = buf@;
    let mask = ct_barrier_u8(0u8.wrapping_sub(do_shift));
    let mut next = [0u8; 102];
    let mut i: usize = 0;
    while i < 102
        invariant
            0 <= i <= 102,
            1 <= step <= 32,
            do_shift <= 1,
            do_shift == 0 ==> mask == 0u8,
            do_shift == 1 ==> mask == 0xffu8,
            buf@ == orig,
            forall|m: int|
                0 <= m < i as int ==> next@[m] == (if do_shift == 1 {
                    if m >= step { orig[m - step] } else { 0u8 }
                } else {
                    orig[m]
                }),
        decreases 102 - i,
    {
        let cur = buf[i];
        let src = if i >= step { buf[i - step] } else { 0u8 };
        let res = cur ^ (mask & (cur ^ src));
        assert(
            (do_shift == 0u8 ==> res == cur)
                && (do_shift == 1u8 ==> res == src)
        ) by (bit_vector)
            requires
                do_shift <= 1u8,
                do_shift == 0u8 ==> mask == 0u8,
                do_shift == 1u8 ==> mask == 0xffu8,
                res == (cur ^ (mask & (cur ^ src)));
        next[i] = res;
        i += 1;
    }
    *buf = next;
    proof {
        if do_shift == 0 {
            assert(buf@ =~= orig);
        }
    }
}

/// Constant-time ASN.1 DER `INTEGER` encoder for a 48-byte big-endian unsigned scalar.
/// @ct_contract(id = P384EncodeDerInt48, sret_size = 64, m2_secret(val), exit_override_u64(sret, 0x38), exit_pub(sret, 0..51))
pub fn encode_der_integer_48_ct(val: &[u8; 48]) -> (out: ([u8; 51], usize))
    ensures
        3 <= out.1 <= 51,
        out.1 == spec_encode_der_int48(val@).len(),
        out.0@.subrange(0, out.1 as int) == spec_encode_der_int48(val@),
{
    let mut skip_u64: u64 = 0;
    let mut first_nz: u8 = 0;
    let mut found: u8 = 0;
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            found <= 1,
            skip_u64 <= 47,
            found == 0 ==> (i < 48 && skip_u64 == 0 && first_nz == 0
                && (forall|k: int| 0 <= k < i ==> val@[k] == 0u8)),
            found == 1 ==> ((skip_u64 as int) < i
                && val@[skip_u64 as int] == first_nz
                && (forall|k: int| 0 <= k < skip_u64 ==> val@[k] == 0u8)
                && (skip_u64 < 47 ==> val@[skip_u64 as int] != 0u8)),
        decreases 48 - i,
    {
        let b = val[i];
        let nz = ct_nonzero_u64(b as u64) as u8;
        let is_last: u8 = if i == 47 { 1 } else { 0 };
        let trigger: u8 = (1u8 - found) & (nz | is_last);
        assert(
            trigger <= 1u8
                && ((trigger == 1u8) <==> (found == 0u8 && (nz == 1u8 || is_last == 1u8)))
                && ((found | trigger) <= 1u8)
                && (((found | trigger) == 1u8) <==> (found == 1u8 || trigger == 1u8))
        ) by (bit_vector)
            requires
                found <= 1u8,
                nz <= 1u8,
                is_last <= 1u8,
                trigger == (sub(1u8, found) & (nz | is_last));
        let tmask8 = ct_barrier_u8(0u8.wrapping_sub(trigger));
        let tmask64 = ct_barrier_u64(0u64.wrapping_sub(trigger as u64));
        let i64 = i as u64;
        let next_skip = (skip_u64 & !tmask64) | (i64 & tmask64);
        let next_fnz = (first_nz & !tmask8) | (b & tmask8);
        assert(
            (trigger == 0u8 ==> (next_skip == skip_u64 && next_fnz == first_nz))
                && (trigger == 1u8 ==> (next_skip == i64 && next_fnz == b))
        ) by (bit_vector)
            requires
                trigger <= 1u8,
                trigger == 0u8 ==> (tmask8 == 0u8 && tmask64 == 0u64),
                trigger == 1u8 ==> (tmask8 == 0xffu8 && tmask64 == 0xffff_ffff_ffff_ffffu64),
                next_skip == ((skip_u64 & !tmask64) | (i64 & tmask64)),
                next_fnz == ((first_nz & !tmask8) | (b & tmask8));
        skip_u64 = next_skip;
        first_nz = next_fnz;
        found = found | trigger;
        i += 1;
    }

    let skip = skip_u64 as usize;
    proof {
        lemma_der_int48_skip_props(val@, 0);
    }

    let mut shifted = [0u8; 49];
    let mut c_idx: usize = 0;
    while c_idx < 48
        invariant
            0 <= c_idx <= 48,
            forall|m: int| 0 <= m < c_idx ==> shifted@[m] == val@[m],
            shifted@[48] == 0u8,
        decreases 48 - c_idx,
    {
        shifted[c_idx] = val[c_idx];
        c_idx += 1;
    }
    let b5 = ((skip_u64 >> 5) & 1u64) as u8;
    let b4 = ((skip_u64 >> 4) & 1u64) as u8;
    let b3 = ((skip_u64 >> 3) & 1u64) as u8;
    let b2 = ((skip_u64 >> 2) & 1u64) as u8;
    let b1 = ((skip_u64 >> 1) & 1u64) as u8;
    let b0 = (skip_u64 & 1u64) as u8;
    assert(
        b5 <= 1u8 && b4 <= 1u8 && b3 <= 1u8 && b2 <= 1u8 && b1 <= 1u8 && b0 <= 1u8
            && skip_u64 == ((b5 as u64) * 32u64 + (b4 as u64) * 16u64 + (b3 as u64) * 8u64
                + (b2 as u64) * 4u64 + (b1 as u64) * 2u64 + (b0 as u64))
    ) by (bit_vector)
        requires
            skip_u64 <= 47u64,
            b5 == ((skip_u64 >> 5) & 1u64) as u8,
            b4 == ((skip_u64 >> 4) & 1u64) as u8,
            b3 == ((skip_u64 >> 3) & 1u64) as u8,
            b2 == ((skip_u64 >> 2) & 1u64) as u8,
            b1 == ((skip_u64 >> 1) & 1u64) as u8,
            b0 == (skip_u64 & 1u64) as u8;

    ct_shl_step_48(&mut shifted, 32, b5);
    ct_shl_step_48(&mut shifted, 16, b4);
    ct_shl_step_48(&mut shifted, 8, b3);
    ct_shl_step_48(&mut shifted, 4, b2);
    ct_shl_step_48(&mut shifted, 2, b1);
    ct_shl_step_48(&mut shifted, 1, b0);

    let rem_len = 48 - skip;
    let needs_pad_u8 = (first_nz >> 7) & 1u8;
    assert(
        needs_pad_u8 <= 1u8
            && ((needs_pad_u8 == 1u8) <==> ((first_nz & 0x80u8) != 0u8))
    ) by (bit_vector)
        requires needs_pad_u8 == ((first_nz >> 7) & 1u8);
    let pad_mask = ct_barrier_u8(0u8.wrapping_sub(needs_pad_u8));
    let body_len = rem_len + (needs_pad_u8 as usize);

    let mut enc = [0u8; 51];
    enc[0] = 0x02;
    enc[1] = body_len as u8;
    let s0 = shifted[0];
    let e2 = s0 & !pad_mask;
    assert(
        (needs_pad_u8 == 0u8 ==> e2 == s0)
            && (needs_pad_u8 == 1u8 ==> e2 == 0u8)
    ) by (bit_vector)
        requires
            needs_pad_u8 <= 1u8,
            needs_pad_u8 == 0u8 ==> pad_mask == 0u8,
            needs_pad_u8 == 1u8 ==> pad_mask == 0xffu8,
            e2 == (s0 & !pad_mask);
    enc[2] = e2;

    let mut j: usize = 0;
    while j < 48
        invariant
            0 <= j <= 48,
            skip <= 47,
            rem_len == 48 - skip,
            needs_pad_u8 <= 1u8,
            needs_pad_u8 == 0u8 ==> pad_mask == 0u8,
            needs_pad_u8 == 1u8 ==> pad_mask == 0xffu8,
            body_len == rem_len + (needs_pad_u8 as usize),
            forall|k: int| 0 <= k < 48 ==> shifted@[k] == (if k + skip < 48 { val@[k + skip] } else { 0u8 }),
            enc@[0] == 0x02u8,
            enc@[1] == (body_len as u8),
            enc@[2] == (if needs_pad_u8 == 1u8 { 0u8 } else { val@[skip as int] }),
            forall|k: int| 0 <= k < j ==> #[trigger] enc@[3 + k] == (if needs_pad_u8 == 1u8 {
                if k + skip < 48 { val@[k + skip] } else { 0u8 }
            } else {
                if k + 1 + skip < 48 { val@[k + 1 + skip] } else { 0u8 }
            }),
        decreases 48 - j,
    {
        let cur = shifted[j];
        let next = if j + 1 < 48 { shifted[j + 1] } else { 0u8 };
        let res = next ^ (pad_mask & (next ^ cur));
        assert(
            (needs_pad_u8 == 0u8 ==> res == next)
                && (needs_pad_u8 == 1u8 ==> res == cur)
        ) by (bit_vector)
            requires
                needs_pad_u8 <= 1u8,
                needs_pad_u8 == 0u8 ==> pad_mask == 0u8,
                needs_pad_u8 == 1u8 ==> pad_mask == 0xffu8,
                res == (next ^ (pad_mask & (next ^ cur)));
        enc[3 + j] = res;
        j += 1;
    }

    let total = 2 + body_len;
    proof {
        let exp = spec_encode_der_int48(val@);
        assert(exp.len() == total);
        assert forall|k: int| 0 <= k < total implies #[trigger] enc@[k] == exp[k] by {
            if k == 0 {
                assert(enc@[0] == 0x02u8 && exp[0] == 0x02u8);
            } else if k == 1 {
                assert(enc@[1] == (body_len as u8) && exp[1] == (body_len as u8));
            } else if k == 2 {
                if needs_pad_u8 == 1u8 {
                    assert(enc@[2] == 0x00u8 && exp[2] == 0x00u8);
                } else {
                    assert(enc@[2] == val@[skip as int] && exp[2] == val@[skip as int]);
                }
            } else {
                let idx = k - 3;
                assert(0 <= idx && idx < 48);
                if needs_pad_u8 == 1u8 {
                    assert(enc@[3 + idx] == val@[idx + skip]);
                    assert(exp[k] == val@[skip + idx]);
                } else {
                    assert(enc@[3 + idx] == val@[idx + 1 + skip]);
                    assert(exp[k] == val@[skip + 1 + idx]);
                }
            }
        };
        assert(enc@.subrange(0, total as int) =~= exp);
    }
    (enc, total)
}

/// Sign `msg_hash` with ECDSA P-384 and write the ASN.1 DER signature into `out_der`
/// in constant time. Returns the DER byte length (`8 <= len <= 104`).
///
/// # Caller contract
/// `priv_scalar` MUST be a valid P-384 private scalar in `[1, n)` (e.g., generated by
/// [`p384_keygen_from_seed`]). Preserves the M1 constant-time contract (no secret-dependent
/// branch on `priv_scalar`).
#[verifier::rlimit(30)]
#[inline(never)]
/// @ct_contract(id = P384EcdsaSignDer, secret(priv_scalar, msg_hash), dae_len(out_der = 104), ret = u64, exit_pub(out_der))
pub fn p384_ecdsa_sign_der(
    priv_scalar: &[u8; 48],
    msg_hash: &[u8; 48],
    out_der: &mut [u8; 104],
) -> (der_len: usize)
    ensures
        8 <= der_len <= 104,
        exists|sig: Seq<u8>, h2o: Seq<u8>|
            sig.len() == 96
            && h2o.len() == 48
            && spec_be_bytes_prefix(h2o, 48) == spec_be_bytes_prefix(msg_hash@, 48) % spec_p384_n()
            && #[trigger] spec_ecdsa_p384_signed_k(
                priv_scalar@,
                msg_hash@,
                sig,
                spec_p384_nonce_k(priv_scalar@, h2o),
            )
            && spec_encode_der_ecdsa_sig48(sig)
                == final(out_der)@.subrange(0, der_len as int),
{
    let raw = p384_ecdsa_sign_raw(priv_scalar, msg_hash);
    let mut r_bytes = [0u8; 48];
    let mut s_bytes = [0u8; 48];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|k: int| 0 <= k < i ==> r_bytes@[k] == raw@[k] && s_bytes@[k] == raw@[48 + k],
        decreases 48 - i,
    {
        r_bytes[i] = raw[i];
        s_bytes[i] = raw[48 + i];
        i += 1;
    }

    let (r_enc_arr, r_len) = encode_der_integer_48_ct(&r_bytes);
    let (s_enc_arr, s_len) = encode_der_integer_48_ct(&s_bytes);

    let mut s_buf = [0u8; 102];
    let mut si: usize = 0;
    while si < 51
        invariant
            0 <= si <= 51,
            forall|k: int| 0 <= k < si ==> s_buf@[k] == s_enc_arr@[k],
            forall|k: int| si <= k < 102 ==> s_buf@[k] == 0u8,
        decreases 51 - si,
    {
        s_buf[si] = s_enc_arr[si];
        si += 1;
    }

    let rl64 = r_len as u64;
    let b5 = ((rl64 >> 5) & 1u64) as u8;
    let b4 = ((rl64 >> 4) & 1u64) as u8;
    let b3 = ((rl64 >> 3) & 1u64) as u8;
    let b2 = ((rl64 >> 2) & 1u64) as u8;
    let b1 = ((rl64 >> 1) & 1u64) as u8;
    let b0 = (rl64 & 1u64) as u8;
    assert(
        b5 <= 1u8 && b4 <= 1u8 && b3 <= 1u8 && b2 <= 1u8 && b1 <= 1u8 && b0 <= 1u8
            && rl64 == ((b5 as u64) * 32u64 + (b4 as u64) * 16u64 + (b3 as u64) * 8u64
                + (b2 as u64) * 4u64 + (b1 as u64) * 2u64 + (b0 as u64))
    ) by (bit_vector)
        requires
            3u64 <= rl64 && rl64 <= 51u64,
            b5 == ((rl64 >> 5) & 1u64) as u8,
            b4 == ((rl64 >> 4) & 1u64) as u8,
            b3 == ((rl64 >> 3) & 1u64) as u8,
            b2 == ((rl64 >> 2) & 1u64) as u8,
            b1 == ((rl64 >> 1) & 1u64) as u8,
            b0 == (rl64 & 1u64) as u8;

    ct_shr_step_102(&mut s_buf, 32, b5);
    ct_shr_step_102(&mut s_buf, 16, b4);
    ct_shr_step_102(&mut s_buf, 8, b3);
    ct_shr_step_102(&mut s_buf, 4, b2);
    ct_shr_step_102(&mut s_buf, 2, b1);
    ct_shr_step_102(&mut s_buf, 1, b0);

    let seq_body_len = r_len + s_len;
    let mut tmp = [0u8; 104];
    tmp[0] = 0x30;
    tmp[1] = seq_body_len as u8;

    let mut j: usize = 0;
    while j < 102
        invariant
            0 <= j <= 102,
            3 <= r_len <= 51,
            3 <= s_len <= 51,
            rl64 == r_len as u64,
            seq_body_len == r_len + s_len,
            forall|k: int| 0 <= k < 102 ==> s_buf@[k] == (if k >= r_len && k - r_len < 51 { s_enc_arr@[k - r_len] } else { 0u8 }),
            tmp@[0] == 0x30u8,
            tmp@[1] == (seq_body_len as u8),
            forall|k: int| 0 <= k < j ==> #[trigger] tmp@[2 + k] == (if k < r_len { r_enc_arr@[k] } else { s_buf@[k] }),
        decreases 102 - j,
    {
        let j64 = j as u64;
        let lt: u8 = (j64.wrapping_sub(rl64) >> 63) as u8;
        assert(
            lt <= 1u8 && ((lt == 1u8) <==> (j64 < rl64))
        ) by (bit_vector)
            requires
                j64 < 102u64,
                3u64 <= rl64 && rl64 <= 51u64,
                lt == ((j64.wrapping_sub(rl64) >> 63u64) as u8);
        let is_s: u8 = 1u8 - lt;
        let mask = ct_barrier_u8(0u8.wrapping_sub(is_s));
        let rb = if j < 51 { r_enc_arr[j] } else { 0u8 };
        let sb = s_buf[j];
        let res = rb ^ (mask & (rb ^ sb));
        assert(
            (is_s == 0u8 ==> res == rb)
                && (is_s == 1u8 ==> res == sb)
        ) by (bit_vector)
            requires
                is_s <= 1u8,
                is_s == 0u8 ==> mask == 0u8,
                is_s == 1u8 ==> mask == 0xffu8,
                res == (rb ^ (mask & (rb ^ sb)));
        tmp[2 + j] = res;
        j += 1;
    }

    let total = 2 + seq_body_len;
    *out_der = tmp;
    proof {
        assert(r_bytes@ =~= raw@.subrange(0, 48));
        assert(s_bytes@ =~= raw@.subrange(48, 96));
        let r_enc = spec_encode_der_int48(r_bytes@);
        let s_enc = spec_encode_der_int48(s_bytes@);
        let exp = spec_encode_der_ecdsa_sig48(raw@);
        assert(exp.len() == total);
        assert forall|k: int| 0 <= k < total implies #[trigger] out_der@[k] == exp[k] by {
            assert(out_der@[k] == tmp@[k]);
            if k == 0 {
                assert(tmp@[0] == 0x30u8 && exp[0] == 0x30u8);
            } else if k == 1 {
                assert(tmp@[1] == (seq_body_len as u8) && exp[1] == (seq_body_len as u8));
            } else {
                let m = k - 2;
                assert(0 <= m && m < 102);
                if m < r_len {
                    assert(tmp@[2 + m] == r_enc_arr@[m]);
                    assert(r_enc_arr@[m] == r_enc_arr@.subrange(0, r_len as int)[m]);
                } else {
                    let sm = m - r_len;
                    assert(tmp@[2 + m] == s_buf@[m]);
                    assert(s_buf@[m] == s_enc_arr@[sm]);
                    assert(s_enc_arr@[sm] == s_enc_arr@.subrange(0, s_len as int)[sm]);
                }
            }
        };
        assert(out_der@.subrange(0, total as int) =~= exp);
    }
    total
}

/// Build a compact self-signed X.509v3 DER certificate for `priv_scalar` (`CN=uws.test`,
/// `subjectAltName = dNSName:uws.test`) using `ecdsa-with-SHA384`.
#[inline(never)]
/// @ct_contract(id = P384BuildSelfSignedCert, secret(priv_scalar), dae_len(out_cert = 512), entry_pub(out_cert), exit_pub(out_cert), ret = usize(3..=512))
pub fn build_self_signed_p384_cert_der(
    priv_scalar: &[u8; 48],
    out_cert: &mut [u8; 512],
) -> (cert_len: usize)
    ensures
        3 <= cert_len <= 512,
{
    let pub_key = p384_public_key_uncompressed(priv_scalar);

    // Pre-encoded TBSCertificate template (242 bytes total: 3-byte SEQUENCE header + 239 = 0xef body):
    //   [0] EXPLICIT Version v3 (5): a0 03 02 01 02
    //   INTEGER serialNumber (3): 02 01 01
    //   SEQUENCE signature (ecdsa-with-SHA384 = 1.2.840.10045.4.3.3, 12):
    //     30 0a 06 08 2a 86 48 ce 3d 04 03 03
    //   SEQUENCE issuer (CN=uws.test, 21): 30 13 31 11 30 0f 06 03 55 04 03 0c 08 75 77 73 2e 74 65 73 74
    //   SEQUENCE validity (2025-01-01 .. 2035-01-01, 32):
    //     30 1e 17 0d 32 35 30 31 30 31 30 30 30 30 30 30 5a
    //           17 0d 33 35 30 31 30 31 30 30 30 30 30 30 5a
    //   SEQUENCE subject (CN=uws.test, 21): 30 13 31 11 30 0f 06 03 55 04 03 0c 08 75 77 73 2e 74 65 73 74
    //   SEQUENCE subjectPublicKeyInfo header (P-384, 23):
    //     30 76 30 10 06 07 2a 86 48 ce 3d 02 01 06 05 2b 81 04 00 22 03 62 00 <97B pubkey>
    //   [3] EXPLICIT Extensions (SubjectAltName dNSName="uws.test", 25):
    //     a3 17 30 15 30 13 06 03 55 1d 11 04 0c 30 0a 82 08 75 77 73 2e 74 65 73 74
    let tbs_prefix: [u8; 120] = [
        0x30, 0x81, 0xef,
        0xa0, 0x03, 0x02, 0x01, 0x02,
        0x02, 0x01, 0x01,
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
        0x30, 0x13, 0x31, 0x11, 0x30, 0x0f, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0c, 0x08,
        0x75, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74,
        0x30, 0x1e,
        0x17, 0x0d, 0x32, 0x35, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5a,
        0x17, 0x0d, 0x33, 0x35, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5a,
        0x30, 0x13, 0x31, 0x11, 0x30, 0x0f, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0c, 0x08,
        0x75, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74,
        0x30, 0x76, 0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
        0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22, 0x03, 0x62, 0x00,
    ];
    let tbs_san_ext: [u8; 25] = [
        0xa3, 0x17, 0x30, 0x15, 0x30, 0x13, 0x06, 0x03, 0x55, 0x1d, 0x11, 0x04, 0x0c, 0x30, 0x0a,
        0x82, 0x08, 0x75, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74,
    ];

    let mut tbs = [0u8; 242];
    let mut i: usize = 0;
    while i < 120
        invariant
            0 <= i <= 120,
        decreases 120 - i,
    {
        tbs[i] = tbs_prefix[i];
        i += 1;
    }
    let mut j: usize = 0;
    while j < 97
        invariant
            0 <= j <= 97,
        decreases 97 - j,
    {
        tbs[120 + j] = pub_key[j];
        j += 1;
    }
    let mut e: usize = 0;
    while e < 25
        invariant
            0 <= e <= 25,
        decreases 25 - e,
    {
        tbs[217 + e] = tbs_san_ext[e];
        e += 1;
    }

    let tbs_hash = crate::sha384::sha384(&tbs);
    let mut sig_der = [0u8; 104];
    let sig_len = p384_ecdsa_sign_der(priv_scalar, &tbs_hash, &mut sig_der);
    if sig_len > 104 {
        return 261;
    }

    let alg_id: [u8; 12] = [0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
    let inner_len = 242 + 12 + 3 + sig_len;

    out_cert[0] = 0x30;
    out_cert[1] = 0x82;
    out_cert[2] = ((inner_len >> 8) & 0xff) as u8;
    out_cert[3] = (inner_len & 0xff) as u8;
    let mut pos: usize = 4;

    let mut k: usize = 0;
    while k < 242
        invariant
            0 <= k <= 242,
            pos == 4,
        decreases 242 - k,
    {
        out_cert[pos + k] = tbs[k];
        k += 1;
    }
    pos = pos + 242;

    let mut a: usize = 0;
    while a < 12
        invariant
            0 <= a <= 12,
            pos == 246,
        decreases 12 - a,
    {
        out_cert[pos + a] = alg_id[a];
        a += 1;
    }
    pos = pos + 12;

    out_cert[pos] = 0x03;
    out_cert[pos + 1] = (sig_len + 1) as u8;
    out_cert[pos + 2] = 0x00;
    pos = pos + 3;

    let mut s: usize = 0;
    while s < sig_len
        invariant
            0 <= s <= sig_len,
            8 <= sig_len <= 104,
            pos == 261,
        decreases sig_len - s,
    {
        out_cert[pos + s] = sig_der[s];
        s += 1;
    }
    pos + sig_len
}

/// Constant-time 48-byte all-zero check (used for P-384 private scalar validation).
#[inline(never)]
pub fn ct_is_zero_48(a: &[u8; 48]) -> (zero: bool)
    ensures
        zero <==> (forall|k: int| 0 <= k < 48 ==> a@[k] == 0u8),
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            (acc == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == 0u8),
        decreases 48 - i,
    {
        let prev = acc;
        let ai = a[i];
        assert(((prev | ai) == 0u8) <==> (prev == 0u8 && ai == 0u8)) by (bit_vector);
        acc = ct_barrier_u8(prev | ai);
        i += 1;
    }
    acc == 0
}

#[inline(never)]
/// @ct_contract(id = P384ZeroBuf288, no_rdata, exit_pub(buf))
fn zero_buf_288(buf: &mut [u8; 288])
    ensures
        final(buf)@.len() == 288,
        forall|k: int| 0 <= k < 288 ==> final(buf)@[k] == 0u8,
{
    let mut i: usize = 0;
    while i < 288
        invariant
            0 <= i <= 288,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u8,
        decreases 288 - i,
    {
        buf[i] = 0;
        i += 1;
    }
}

/// Build a PKCS#10 (`RFC 2986`) DER `CertificationRequest` (CSR) signed with `priv_scalar`
/// (`ecdsa-with-SHA384`) for `domain` (`CN = domain` and `subjectAltName = dNSName:domain`).
/// Returns the DER byte length written to `out_csr` (`<= 512`).
#[verifier::rlimit(30)]
#[inline(never)]
pub fn build_p384_csr_der(
    priv_scalar: &[u8; 48],
    domain: &[u8],
    out_csr: &mut [u8; 512],
) -> (csr_len: usize)
    requires
        1 <= domain@.len() <= 56,
    ensures
        csr_len <= 512,
{
    let dlen = domain.len();
    let pub_key = p384_public_key_uncompressed(priv_scalar);

    // CertificationRequestInfo inner length:
    //   version (3) + subject (13 + dlen) + subjectPKInfo (120) + attributes (32 + dlen)
    //   = 168 + 2 * dlen (in 170..=280 for 1 <= dlen <= 56).
    let cri_body_len = 168 + 2 * dlen;
    let mut cri = [0u8; 288];
    zero_buf_288(&mut cri);
    let cri_hdr_len: usize = if cri_body_len < 256 {
        cri[0] = 0x30;
        cri[1] = 0x81;
        cri[2] = cri_body_len as u8;
        3
    } else {
        cri[0] = 0x30;
        cri[1] = 0x82;
        cri[2] = ((cri_body_len >> 8) & 0xff) as u8;
        cri[3] = (cri_body_len & 0xff) as u8;
        4
    };
    let cri_total_len = cri_hdr_len + cri_body_len;

    let mut pos = cri_hdr_len;
    // version INTEGER 0
    cri[pos] = 0x02;
    cri[pos + 1] = 0x01;
    cri[pos + 2] = 0x00;
    pos = pos + 3;

    // subject: SEQUENCE (11+dlen) -> SET (9+dlen) -> SEQUENCE (7+dlen) -> OID 2.5.4.3 + UTF8String(domain)
    cri[pos] = 0x30;
    cri[pos + 1] = (11 + dlen) as u8;
    cri[pos + 2] = 0x31;
    cri[pos + 3] = (9 + dlen) as u8;
    cri[pos + 4] = 0x30;
    cri[pos + 5] = (7 + dlen) as u8;
    cri[pos + 6] = 0x06;
    cri[pos + 7] = 0x03;
    cri[pos + 8] = 0x55;
    cri[pos + 9] = 0x04;
    cri[pos + 10] = 0x03;
    cri[pos + 11] = 0x0c;
    cri[pos + 12] = dlen as u8;
    pos = pos + 13;
    let mut i: usize = 0;
    while i < dlen
        invariant
            0 <= i <= dlen,
            dlen == domain@.len(),
            1 <= dlen <= 56,
            pos == cri_hdr_len + 16,
            3 <= cri_hdr_len <= 4,
        decreases dlen - i,
    {
        cri[pos + i] = domain[i];
        i += 1;
    }
    pos = pos + dlen;

    // subjectPKInfo (120 bytes = 23-byte P-384 header + 97-byte uncompressed P-384 key)
    let spki_hdr: [u8; 23] = [
        0x30, 0x76, 0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05,
        0x2b, 0x81, 0x04, 0x00, 0x22, 0x03, 0x62, 0x00,
    ];
    let mut j: usize = 0;
    while j < 23
        invariant
            0 <= j <= 23,
            pos == cri_hdr_len + 16 + dlen,
            1 <= dlen <= 56,
            3 <= cri_hdr_len <= 4,
        decreases 23 - j,
    {
        cri[pos + j] = spki_hdr[j];
        j += 1;
    }
    pos = pos + 23;
    let mut k: usize = 0;
    while k < 97
        invariant
            0 <= k <= 97,
            pos == cri_hdr_len + 39 + dlen,
            1 <= dlen <= 56,
            3 <= cri_hdr_len <= 4,
        decreases 97 - k,
    {
        cri[pos + k] = pub_key[k];
        k += 1;
    }
    pos = pos + 97;

    // attributes [0] IMPLICIT (32 + dlen bytes): extensionRequest (1.2.840.113549.1.9.14) -> SAN dNSName
    cri[pos] = 0xa0;
    cri[pos + 1] = (30 + dlen) as u8;
    cri[pos + 2] = 0x30;
    cri[pos + 3] = (28 + dlen) as u8;
    // OID 1.2.840.113549.1.9.14 (11 bytes)
    let oid_ext_req: [u8; 11] = [
        0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x0e,
    ];
    let mut m: usize = 0;
    while m < 11
        invariant
            0 <= m <= 11,
            pos == cri_hdr_len + 136 + dlen,
            1 <= dlen <= 56,
            3 <= cri_hdr_len <= 4,
        decreases 11 - m,
    {
        cri[pos + 4 + m] = oid_ext_req[m];
        m += 1;
    }
    pos = pos + 15;
    cri[pos] = 0x31; // SET
    cri[pos + 1] = (15 + dlen) as u8;
    cri[pos + 2] = 0x30; // Extensions SEQUENCE
    cri[pos + 3] = (13 + dlen) as u8;
    cri[pos + 4] = 0x30; // Extension SEQUENCE
    cri[pos + 5] = (11 + dlen) as u8;
    // OID 2.5.29.17 subjectAltName (5 bytes: 06 03 55 1d 11)
    cri[pos + 6] = 0x06;
    cri[pos + 7] = 0x03;
    cri[pos + 8] = 0x55;
    cri[pos + 9] = 0x1d;
    cri[pos + 10] = 0x11;
    // extnValue OCTET STRING -> GeneralNames SEQUENCE -> dNSName [2]
    cri[pos + 11] = 0x04;
    cri[pos + 12] = (4 + dlen) as u8;
    cri[pos + 13] = 0x30;
    cri[pos + 14] = (2 + dlen) as u8;
    cri[pos + 15] = 0x82;
    cri[pos + 16] = dlen as u8;
    pos = pos + 17;
    let mut n: usize = 0;
    while n < dlen
        invariant
            0 <= n <= dlen,
            dlen == domain@.len(),
            pos == cri_hdr_len + 168 + dlen,
            1 <= dlen <= 56,
            3 <= cri_hdr_len <= 4,
        decreases dlen - n,
    {
        cri[pos + n] = domain[n];
        n += 1;
    }

    let cri_hash = crate::sha384::sha384(&cri[..cri_total_len]);
    let mut sig_der = [0u8; 104];
    let sig_len = p384_ecdsa_sign_der(priv_scalar, &cri_hash, &mut sig_der);
    if sig_len > 104 {
        return 0;
    }

    // ecdsa-with-SHA384 (1.2.840.10045.4.3.3)
    let alg_id: [u8; 12] = [0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
    let outer_body_len = cri_total_len + 12 + 3 + sig_len;

    let mut out_pos: usize = if outer_body_len < 256 {
        out_csr[0] = 0x30;
        out_csr[1] = 0x81;
        out_csr[2] = outer_body_len as u8;
        3
    } else {
        out_csr[0] = 0x30;
        out_csr[1] = 0x82;
        out_csr[2] = ((outer_body_len >> 8) & 0xff) as u8;
        out_csr[3] = (outer_body_len & 0xff) as u8;
        4
    };

    let mut c: usize = 0;
    while c < cri_total_len
        invariant
            0 <= c <= cri_total_len,
            cri_total_len == cri_hdr_len + 168 + 2 * dlen,
            3 <= cri_hdr_len <= 4,
            1 <= dlen <= 56,
            3 <= out_pos <= 4,
        decreases cri_total_len - c,
    {
        out_csr[out_pos + c] = cri[c];
        c += 1;
    }
    out_pos = out_pos + cri_total_len;

    let mut a: usize = 0;
    while a < 12
        invariant
            0 <= a <= 12,
            out_pos <= 288,
        decreases 12 - a,
    {
        out_csr[out_pos + a] = alg_id[a];
        a += 1;
    }
    out_pos = out_pos + 12;

    out_csr[out_pos] = 0x03;
    out_csr[out_pos + 1] = (sig_len + 1) as u8;
    out_csr[out_pos + 2] = 0x00;
    out_pos = out_pos + 3;

    // Copy all 104 bytes of `sig_der` unconditionally (`out_pos <= 303`, `303 + 104 = 407 <= 512`).
    let mut s: usize = 0;
    while s < 104
        invariant
            0 <= s <= 104,
            8 <= sig_len <= 104,
            out_pos <= 303,
        decreases 104 - s,
    {
        out_csr[out_pos + s] = sig_der[s];
        s += 1;
    }
    out_pos + sig_len
}

} // verus!
