//! Specifications and completeness proofs for deterministic ECDSA P-384 signing.
//!
//! Pure proof module: the nonce derivation (single-round RFC 6979 with HMAC-SHA384), the
//! signing relation, canonical DER encoding of `(r, s)` and the `sign -> verify` completeness
//! lemmas against the unmodified `x509::spec_ecdsa_p384_verify*`.
use vstd::prelude::*;

verus! {

#[cfg(verus_only)]
use crate::hmac_sha384::spec_hmac_sha384;
#[cfg(verus_only)]
use crate::math::spec_be_bytes_prefix;
#[cfg(verus_only)]
use crate::p384::g_order::{
    lemma_p384_ecdsa_verify_scalar_recovery, lemma_p384_g_mul_mod_n,
    lemma_p384_g_scalar_nonzero_not_inf, lemma_p384_scalar_mul_mul,
};
#[cfg(verus_only)]
use crate::p384::{
    lemma_p384_scalar_mul_add, lemma_p384_scalar_mul_wf, spec_decode_der_int48,
    spec_ecdsa_p384_verify, spec_ecdsa_p384_verify_der, spec_on_p384_affine, spec_p384_add_affine,
    spec_p384_affine_wf, spec_p384_g, spec_p384_n, spec_p384_scalar_mul, P384Affine,
};

// ---------------------------------------------------------------------------
// Nonce derivation (RFC 6979 section 3.2 with HMAC-SHA384, `qlen == hlen == 384`)
// ---------------------------------------------------------------------------

/// `K = HMAC_{K_prev}(V || sep || x || h2o)` input block.
pub open spec fn spec_nonce_step_input(v: Seq<u8>, sep: u8, x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    v + seq![sep] + x + h2o
}

/// RFC 6979 `V0 = 0x01 * 48`.
pub open spec fn spec_nonce_v0() -> Seq<u8> {
    Seq::new(48, |_i: int| 0x01u8)
}

/// RFC 6979 `K0 = 0x00 * 48`.
pub open spec fn spec_nonce_k0() -> Seq<u8> {
    Seq::new(48, |_i: int| 0x00u8)
}

pub open spec fn spec_nonce_k1(x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha384(spec_nonce_k0(), spec_nonce_step_input(spec_nonce_v0(), 0x00u8, x, h2o))
}

pub open spec fn spec_nonce_v1(x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha384(spec_nonce_k1(x, h2o), spec_nonce_v0())
}

pub open spec fn spec_nonce_k2(x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha384(
        spec_nonce_k1(x, h2o),
        spec_nonce_step_input(spec_nonce_v1(x, h2o), 0x01u8, x, h2o),
    )
}

pub open spec fn spec_nonce_v2(x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha384(spec_nonce_k2(x, h2o), spec_nonce_v1(x, h2o))
}

/// First RFC 6979 candidate `T = HMAC_{K2}(V2)` (48 bytes).
pub open spec fn spec_nonce_t(x: Seq<u8>, h2o: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha384(spec_nonce_k2(x, h2o), spec_nonce_v2(x, h2o))
}

/// Clamp a modular scalar in `[0, n)` to `[1, n)` by mapping `0` to `1`.
pub open spec fn spec_clamp_nonzero(x: nat) -> nat {
    if x == 0 { 1nat } else { x }
}

/// Deterministic nonce `k = clamp_nonzero(bits2int(T) mod n)` where `h2o = int2octets(z mod n)`.
/// Equals the RFC 6979 first candidate whenever it lies in `[1, n)` (all but `~2^-190`).
pub open spec fn spec_p384_nonce_k(x: Seq<u8>, h2o: Seq<u8>) -> nat {
    spec_clamp_nonzero(spec_be_bytes_prefix(spec_nonce_t(x, h2o), 48) % spec_p384_n())
}

pub proof fn lemma_p384_nonce_k_in_range(x: Seq<u8>, h2o: Seq<u8>)
    ensures
        1 <= spec_p384_nonce_k(x, h2o) < spec_p384_n(),
{
    crate::p384::arith::lemma_p384_constants64_facts();
    let n = spec_p384_n();
    let t = spec_be_bytes_prefix(spec_nonce_t(x, h2o), 48);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(t as int, n as int);
}

// ---------------------------------------------------------------------------
// Signing relation
// ---------------------------------------------------------------------------

/// `(r || s)` (`48` B each) is the ECDSA signature of `msg_hash` under `priv_scalar` with
/// nonce `k_val` (`1 <= k < n`): `r == ([k]G).x mod n` and `k * s == z + r * d (mod n)`.
pub open spec fn spec_ecdsa_p384_signed_k(
    priv_scalar: Seq<u8>,
    msg_hash: Seq<u8>,
    sig: Seq<u8>,
    k_val: nat,
) -> bool {
    sig.len() == 96
        && priv_scalar.len() == 48
        && msg_hash.len() == 48
        && spec_be_bytes_prefix(sig.subrange(0, 48), 48) < spec_p384_n()
        && spec_be_bytes_prefix(sig.subrange(48, 96), 48) < spec_p384_n()
        && ({
            let r_pt = spec_p384_scalar_mul(k_val, spec_p384_g());
            let r_val = spec_be_bytes_prefix(sig.subrange(0, 48), 48);
            let s_val = spec_be_bytes_prefix(sig.subrange(48, 96), 48);
            let z_val = spec_be_bytes_prefix(msg_hash, 48) % spec_p384_n();
            let d_val = spec_be_bytes_prefix(priv_scalar, 48) % spec_p384_n();
            1 <= k_val < spec_p384_n()
                && r_val == (match r_pt {
                    P384Affine::Finite { x, .. } => x % spec_p384_n(),
                    P384Affine::Infinity => 0,
                })
                && (k_val * s_val) % spec_p384_n() == (z_val + r_val * d_val) % spec_p384_n()
        })
}

/// Coordinates of an affine point (`(0, 0)` for infinity).
pub open spec fn spec_p384_affine_coords(pt: P384Affine) -> (nat, nat) {
    match pt {
        P384Affine::Finite { x, y } => (x, y),
        P384Affine::Infinity => (0nat, 0nat),
    }
}

/// Raw `sign -> verify` completeness: a non-zero `(r, s)` produced for private key
/// `1 <= d < n` verifies under the public key `Q = [d]G`.
pub proof fn lemma_ecdsa_p384_sign_verify_completeness(
    priv_scalar: Seq<u8>,
    msg_hash: Seq<u8>,
    sig: Seq<u8>,
    k_val: nat,
    pub_key: Seq<u8>,
)
    requires
        priv_scalar.len() == 48,
        msg_hash.len() == 48,
        sig.len() == 96,
        pub_key.len() == 97,
        1 <= spec_be_bytes_prefix(priv_scalar, 48) < spec_p384_n(),
        spec_ecdsa_p384_signed_k(priv_scalar, msg_hash, sig, k_val),
        spec_be_bytes_prefix(sig.subrange(0, 48), 48) != 0,
        spec_be_bytes_prefix(sig.subrange(48, 96), 48) != 0,
        pub_key[0] == 0x04,
        (
            spec_be_bytes_prefix(pub_key.subrange(1, 49), 48),
            spec_be_bytes_prefix(pub_key.subrange(49, 97), 48),
        ) == spec_p384_affine_coords(
            spec_p384_scalar_mul(spec_be_bytes_prefix(priv_scalar, 48), spec_p384_g()),
        ),
    ensures
        spec_ecdsa_p384_verify(pub_key, msg_hash, sig.subrange(0, 48), sig.subrange(48, 96)),
{
    crate::p384::arith::lemma_p384_constants64_facts();
    crate::p384::g_order::lemma_p384_g_wf();
    let n = spec_p384_n();
    let g = spec_p384_g();
    let d = spec_be_bytes_prefix(priv_scalar, 48);
    let r = spec_be_bytes_prefix(sig.subrange(0, 48), 48);
    let s = spec_be_bytes_prefix(sig.subrange(48, 96), 48);
    let qx = spec_be_bytes_prefix(pub_key.subrange(1, 49), 48);
    let qy = spec_be_bytes_prefix(pub_key.subrange(49, 97), 48);
    assert(d % n == d) by {
        vstd::arithmetic::div_mod::lemma_small_mod(d, n);
    }
    let q_pt = spec_p384_scalar_mul(d, g);
    lemma_p384_scalar_mul_wf(d, g);
    lemma_p384_g_scalar_nonzero_not_inf(d);
    assert(q_pt == (P384Affine::Finite { x: qx, y: qy }));
    assert(spec_on_p384_affine(qx, qy));

    let z = spec_be_bytes_prefix(msg_hash, 48) % n;
    lemma_p384_ecdsa_verify_scalar_recovery(k_val, z, r, d, s);
    let w = super::verify_group::spec_p384_fn_inv(s);
    let u1 = (z * w) % n;
    let u2 = (r * w) % n;
    assert((u1 + u2 * d) % n == k_val);

    lemma_p384_scalar_mul_mul(u2, d, g);
    lemma_p384_scalar_mul_add(u1, u2 * d, g);
    lemma_p384_g_mul_mod_n(u1 + u2 * d);
    let c = spec_p384_add_affine(spec_p384_scalar_mul(u1, g), spec_p384_scalar_mul(u2, q_pt));
    assert(c == spec_p384_scalar_mul(k_val, g));
    lemma_p384_g_scalar_nonzero_not_inf(k_val);
    assert(c != P384Affine::Infinity);
}

// ---------------------------------------------------------------------------
// Canonical DER encoding of `(r, s)`
// ---------------------------------------------------------------------------

/// Number of leading zero bytes skipped (`0..=47`) when encoding a 48-byte unsigned DER `INTEGER`.
pub open spec fn spec_der_int48_skip_from(val: Seq<u8>, idx: nat) -> nat
    decreases 48 - idx,
{
    if idx >= 47 || val[idx as int] != 0u8 {
        idx
    } else {
        spec_der_int48_skip_from(val, idx + 1)
    }
}

pub open spec fn spec_der_int48_skip(val: Seq<u8>) -> nat {
    spec_der_int48_skip_from(val, 0)
}

/// Canonical ASN.1 DER `INTEGER` encoding of a 48-byte big-endian unsigned integer `val`.
pub open spec fn spec_encode_der_int48(val: Seq<u8>) -> Seq<u8> {
    let skip = spec_der_int48_skip(val);
    let rem = val.subrange(skip as int, 48);
    let needs_pad = (val[skip as int] & 0x80u8) != 0u8;
    if needs_pad {
        seq![0x02u8, (rem.len() + 1) as u8, 0x00u8] + rem
    } else {
        seq![0x02u8, rem.len() as u8] + rem
    }
}

/// Canonical DER `SEQUENCE { r INTEGER, s INTEGER }` encoding of a 96-byte raw `(r || s)` signature.
pub open spec fn spec_encode_der_ecdsa_sig48(sig: Seq<u8>) -> Seq<u8> {
    let r_enc = spec_encode_der_int48(sig.subrange(0, 48));
    let s_enc = spec_encode_der_int48(sig.subrange(48, 96));
    let body_len = r_enc.len() + s_enc.len();
    seq![0x30u8, body_len as u8] + r_enc + s_enc
}

pub proof fn lemma_der_int48_skip_props(val: Seq<u8>, idx: nat)
    requires
        val.len() == 48,
        idx <= 47,
        forall|j: int| 0 <= j < idx ==> val[j] == 0u8,
    ensures
        idx <= spec_der_int48_skip_from(val, idx) <= 47,
        forall|j: int| 0 <= j < spec_der_int48_skip_from(val, idx) ==> val[j] == 0u8,
        spec_der_int48_skip_from(val, idx) < 47
            ==> val[spec_der_int48_skip_from(val, idx) as int] != 0u8,
    decreases 48 - idx,
{
    if idx < 47 && val[idx as int] == 0u8 {
        lemma_der_int48_skip_props(val, idx + 1);
    }
}

proof fn lemma_be_bytes_all_zero_prefix(val: Seq<u8>, n: nat)
    requires
        n <= val.len(),
        forall|j: int| 0 <= j < n ==> val[j] == 0u8,
    ensures
        spec_be_bytes_prefix(val, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_be_bytes_all_zero_prefix(val, (n - 1) as nat);
    }
}

/// Exact roundtrip of DER positive `INTEGER` encoding/decoding for any non-zero 48-byte scalar.
pub proof fn lemma_der_int48_encode_decode_roundtrip(val: Seq<u8>, buf: Seq<u8>, pos: nat)
    requires
        val.len() == 48,
        spec_be_bytes_prefix(val, 48) != 0,
        pos + spec_encode_der_int48(val).len() <= buf.len(),
        buf.subrange(pos as int, (pos + spec_encode_der_int48(val).len()) as int)
            == spec_encode_der_int48(val),
    ensures
        spec_decode_der_int48(buf, pos as int)
            == Some((val, (pos + spec_encode_der_int48(val).len()) as int)),
{
    lemma_der_int48_skip_props(val, 0);
    let skip = spec_der_int48_skip(val);
    if val[skip as int] == 0u8 {
        assert(skip == 47);
        assert forall|j: int| 0 <= j < 48 implies val[j] == 0u8 by {};
        lemma_be_bytes_all_zero_prefix(val, 48);
        assert(false);
    }
    assert(val[skip as int] != 0u8);

    let rem = val.subrange(skip as int, 48);
    let rem_len = (48 - skip) as nat;
    assert(rem.len() == rem_len && 1 <= rem_len <= 48);
    let enc = spec_encode_der_int48(val);
    let needs_pad = (val[skip as int] & 0x80u8) != 0u8;
    assert((0x00u8 & 0x80u8) == 0u8) by (bit_vector);

    if needs_pad {
        assert(enc.len() == 3 + rem_len);
        assert(buf[pos as int] == enc[0] && enc[0] == 0x02u8);
        assert(buf[(pos + 1) as int] == enc[1] && (enc[1] as nat) == rem_len + 1);
        assert(buf[(pos + 2) as int] == enc[2] && enc[2] == 0x00u8);
        assert(buf[(pos + 3) as int] == enc[3] && enc[3] == val[skip as int]);
        assert forall|k: int|
            0 <= k < rem_len implies #[trigger] rem[k] == buf[(pos + 3) as int + k] by {
            assert(buf[(pos + 3) as int + k]
                == buf.subrange(pos as int, (pos + enc.len()) as int)[3 + k]);
            assert(enc[3 + k] == rem[k]);
        };
        assert(buf.subrange((pos + 3) as int, (pos + 3 + rem_len) as int) =~= rem);
        assert((Seq::new(skip, |_j: int| 0u8) + rem) =~= val);
    } else {
        assert(enc.len() == 2 + rem_len);
        assert(buf[pos as int] == enc[0] && enc[0] == 0x02u8);
        assert(buf[(pos + 1) as int] == enc[1] && (enc[1] as nat) == rem_len);
        assert(buf[(pos + 2) as int] == enc[2] && enc[2] == val[skip as int]);
        assert forall|k: int|
            0 <= k < rem_len implies #[trigger] rem[k] == buf[(pos + 2) as int + k] by {
            assert(buf[(pos + 2) as int + k]
                == buf.subrange(pos as int, (pos + enc.len()) as int)[2 + k]);
            assert(enc[2 + k] == rem[k]);
        };
        assert(buf.subrange((pos + 2) as int, (pos + 2 + rem_len) as int) =~= rem);
        assert((Seq::new(skip, |_j: int| 0u8) + rem) =~= val);
    }
}

/// End-to-end DER `sign_der -> verify_der` completeness for non-zero `(r, s)`.
pub proof fn lemma_ecdsa_p384_sign_der_verify_completeness(
    priv_scalar: Seq<u8>,
    msg_hash: Seq<u8>,
    sig: Seq<u8>,
    k_val: nat,
    sig_der: Seq<u8>,
    pub_key: Seq<u8>,
)
    requires
        priv_scalar.len() == 48,
        msg_hash.len() == 48,
        sig.len() == 96,
        pub_key.len() == 97,
        1 <= spec_be_bytes_prefix(priv_scalar, 48) < spec_p384_n(),
        spec_ecdsa_p384_signed_k(priv_scalar, msg_hash, sig, k_val),
        spec_be_bytes_prefix(sig.subrange(0, 48), 48) != 0,
        spec_be_bytes_prefix(sig.subrange(48, 96), 48) != 0,
        sig_der == spec_encode_der_ecdsa_sig48(sig),
        pub_key[0] == 0x04,
        (
            spec_be_bytes_prefix(pub_key.subrange(1, 49), 48),
            spec_be_bytes_prefix(pub_key.subrange(49, 97), 48),
        ) == spec_p384_affine_coords(
            spec_p384_scalar_mul(spec_be_bytes_prefix(priv_scalar, 48), spec_p384_g()),
        ),
    ensures
        spec_ecdsa_p384_verify_der(pub_key, msg_hash, sig_der),
{
    let r_bytes = sig.subrange(0, 48);
    let s_bytes = sig.subrange(48, 96);
    lemma_der_int48_skip_props(r_bytes, 0);
    lemma_der_int48_skip_props(s_bytes, 0);
    let r_enc = spec_encode_der_int48(r_bytes);
    let s_enc = spec_encode_der_int48(s_bytes);
    assert(3 <= r_enc.len() <= 51);
    assert(3 <= s_enc.len() <= 51);
    let body_len = r_enc.len() + s_enc.len();
    assert(6 <= body_len <= 102);
    assert(sig_der.len() == 2 + body_len);
    assert(sig_der[0] == 0x30u8);
    assert((sig_der[1] as nat) == body_len);

    assert(sig_der.subrange(2, (2 + r_enc.len()) as int) =~= r_enc);
    lemma_der_int48_encode_decode_roundtrip(r_bytes, sig_der, 2);

    assert(sig_der.subrange((2 + r_enc.len()) as int, (2 + r_enc.len() + s_enc.len()) as int)
        =~= s_enc);
    lemma_der_int48_encode_decode_roundtrip(s_bytes, sig_der, 2 + r_enc.len());

    lemma_ecdsa_p384_sign_verify_completeness(priv_scalar, msg_hash, sig, k_val, pub_key);
}

} // verus!
