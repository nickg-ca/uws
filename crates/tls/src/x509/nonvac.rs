//! Non-vacuity witness lemmas for X.509v3 parsing and TLS 1.3 certificate chain verification.

use vstd::prelude::*;

#[cfg(verus_only)]
use super::chain::*;
#[cfg(verus_only)]
use super::der::*;
#[cfg(verus_only)]
use crate::p384::verify_arith::*;

verus! {

#[cfg(verus_only)]
use crate::math::{spec_be_bytes_prefix};

// ============================================================================
// Non-vacuity witness lemmas
// ============================================================================
// These pure proof-only lemmas witness satisfiability of the X.509 / TLS 1.3
// certificate-chain specifications on concrete non-empty inputs:
//
// - `lemma_nonvac_san_matches_hostname`: 100% concrete witness for exact and
//   single-label wildcard `dNSName` matching under `spec_san_matches_hostname`.
// - `lemma_nonvac_x509_cert_parsed_sound`: 100% concrete witness (zero
//   parameters, zero assumptions) of a 353-byte X.509v3 P-384 leaf certificate
//   with `ecdsa-with-SHA384` outer/inner AlgorithmIdentifier, `GTS Root R4`
//   issuer DER (73 bytes), the real NIST P-384 generator basepoint pubkey,
//   `UTCTime` validity `2025-01-01T00:00:00Z..=2027-01-01T00:00:00Z`,
//   `BasicConstraints(cA=false)`, `KeyUsage(digitalSignature)`,
//   `ExtendedKeyUsage(id-kp-serverAuth)`, and
//   `SubjectAltName(dNSName="example.com")`.
// - `lemma_nonvac_tls13_cert_chain_and_cv_sound_policy`: concrete TLS 1.3
//   `Certificate` handshake framing (`cert_hs_body`), leaf DER, parsed leaf
//   record, `sni_host = "example.com"`, and `now_unix = 1_750_000_000` (mid-2025),
//   proving `spec_tls13_chain_witness_valid`,
//   `spec_tls13_cert_chain_and_cv_sound`, and
//   `spec_tls13_cert_chain_and_cv_sound_policy` for both
//   `allow_p256_leaf = false` and `allow_p256_leaf = true`.
//   Explicitly asserts that the leaf P-384 pubkey lies on-curve
//   (`spec_on_p384_affine`) and that the leaf issuer DER matches the pinned
//   `GTS Root R4` subject DER (`spec_gts_root_r4_subject_der()`).
//   ONLY the two cryptographic signature-verification predicates
//   (`spec_tls13_server_cv_valid_policy` and `spec_x509_is_signed_by_pinned_root`)
//   are parameterized, because constructing valid ECDSA P-384 / SHA-384
//   signatures and a pinned-root private key inside SMT is intractable.

#[verifier::opaque]
pub open spec fn spec_nonvac_p384_pubkey_bytes() -> [u8; 97] {
    // Uncompressed NIST P-384 basepoint G = (G_x, G_y): 0x04 || G_x || G_y.
    [
        0x04,
        // G_x (big-endian, matching spec_p384_gx_limbs())
        0xaa, 0x87, 0xca, 0x22, 0xbe, 0x8b, 0x05, 0x37,
        0x8e, 0xb1, 0xc7, 0x1e, 0xf3, 0x20, 0xad, 0x74,
        0x6e, 0x1d, 0x3b, 0x62, 0x8b, 0xa7, 0x9b, 0x98,
        0x59, 0xf7, 0x41, 0xe0, 0x82, 0x54, 0x2a, 0x38,
        0x55, 0x02, 0xf2, 0x5d, 0xbf, 0x55, 0x29, 0x6c,
        0x3a, 0x54, 0x5e, 0x38, 0x72, 0x76, 0x0a, 0xb7,
        // G_y (big-endian, matching spec_p384_gy_limbs())
        0x36, 0x17, 0xde, 0x4a, 0x96, 0x26, 0x2c, 0x6f,
        0x5d, 0x9e, 0x98, 0xbf, 0x92, 0x92, 0xdc, 0x29,
        0xf8, 0xf4, 0x1d, 0xbd, 0x28, 0x9a, 0x14, 0x7c,
        0xe9, 0xda, 0x31, 0x13, 0xb5, 0xf0, 0xb8, 0xc0,
        0x0a, 0x60, 0xb1, 0xce, 0x1d, 0x7e, 0x81, 0x9d,
        0x7a, 0x43, 0x1d, 0x7c, 0x90, 0xea, 0x0e, 0x5f,
    ]
}

proof fn lemma_nonvac_p384_pubkey_on_curve()
    ensures
        spec_on_p384_affine(
            spec_be_bytes_prefix(spec_nonvac_p384_pubkey_bytes()@.subrange(1, 49), 48),
            spec_be_bytes_prefix(spec_nonvac_p384_pubkey_bytes()@.subrange(49, 97), 48),
        ),
{
    reveal(spec_nonvac_p384_pubkey_bytes);
    lemma_p384_basepoint_on_curve();
    assert(
        spec_be_bytes_prefix(spec_nonvac_p384_pubkey_bytes()@.subrange(1, 49), 48)
            == spec_u384_val(&spec_p384_gx_limbs())
    ) by (compute_only);
    assert(
        spec_be_bytes_prefix(spec_nonvac_p384_pubkey_bytes()@.subrange(49, 97), 48)
            == spec_u384_val(&spec_p384_gy_limbs())
    ) by (compute_only);
}

pub open spec fn spec_nonvac_sni_host() -> Seq<u8> {
    seq![0x65u8, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d]
}

pub open spec fn spec_nonvac_now_unix() -> u64 {
    1_750_000_000u64
}

#[verifier::opaque]
pub open spec fn spec_nonvac_leaf_spki() -> Seq<u8> {
    seq![
        0x30u8, 0x76, 0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05,
        0x2b, 0x81, 0x04, 0x00, 0x22, 0x03, 0x62, 0x00,
    ] + spec_nonvac_p384_pubkey_bytes()@
}

#[verifier::opaque]
pub open spec fn spec_nonvac_leaf_exts() -> Seq<u8> {
    seq![
        0xa3u8, 0x47, 0x30, 0x45,
        // BasicConstraints: cA = FALSE
        0x30, 0x09, 0x06, 0x03, 0x55, 0x1d, 0x13, 0x04, 0x02, 0x30, 0x00,
        // KeyUsage: digitalSignature
        0x30, 0x0b, 0x06, 0x03, 0x55, 0x1d, 0x0f, 0x04, 0x04, 0x03, 0x02, 0x07, 0x80,
        // ExtendedKeyUsage: id-kp-serverAuth
        0x30, 0x13, 0x06, 0x03, 0x55, 0x1d, 0x25, 0x04, 0x0c, 0x30, 0x0a, 0x06, 0x08, 0x2b, 0x06,
        0x01, 0x05, 0x05, 0x07, 0x03, 0x01,
        // SubjectAltName: dNSName = "example.com"
        0x30, 0x16, 0x06, 0x03, 0x55, 0x1d, 0x11, 0x04, 0x0f, 0x30, 0x0d, 0x82, 0x0b,
        0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d,
    ]
}

#[verifier::opaque]
pub open spec fn spec_nonvac_leaf_tbs() -> Seq<u8> {
    seq![
        0x30u8, 0x82, 0x01, 0x42,
        // version: v3 (2)
        0xa0, 0x03, 0x02, 0x01, 0x02,
        // serialNumber: 1
        0x02, 0x01, 0x01,
        // signature: ecdsa-with-SHA384
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
    ] + spec_gts_root_r4_subject_der() + seq![
        // validity: 2025-01-01T00:00:00Z .. 2027-01-01T00:00:00Z
        0x30u8, 0x1e,
        0x17, 0x0d, 0x32, 0x35, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5a,
        0x17, 0x0d, 0x32, 0x37, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5a,
        // subject: SEQUENCE { NULL }
        0x30, 0x02, 0x05, 0x00,
    ] + spec_nonvac_leaf_spki() + spec_nonvac_leaf_exts()
}

#[verifier::opaque]
pub open spec fn spec_nonvac_leaf_der() -> Seq<u8> {
    let sig_val = seq![0x03u8, 0x09, 0x00, 0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01];
    seq![0x30u8, 0x82, 0x01, 0x5d] + spec_nonvac_leaf_tbs() + spec_sig_alg_ecdsa_sha384_tlv()
        + sig_val
}

pub open spec fn spec_nonvac_leaf_cert() -> X509CertParsed {
    X509CertParsed {
        tbs_start: 4,
        tbs_end: 330,
        sig_alg: X509_SIG_ECDSA_SHA384,
        sig_start: 345,
        sig_end: 353,
        issuer_start: 28,
        issuer_end: 101,
        subject_start: 133,
        subject_end: 137,
        not_before: 1_735_689_600u64,
        not_after: 1_798_761_600u64,
        pub_key: X509PubKey {
            alg: X509_KEY_EC_P384,
            p256: spec_zeros_65(),
            p384: spec_nonvac_p384_pubkey_bytes(),
            rsa_mod_len: 0,
            rsa_mod: spec_zeros_512(),
            _pad: [0, 0, 0, 0, 0],
        },
        is_ca: false,
        has_path_len: false,
        path_len: 0,
        has_key_usage: true,
        ku_digital_sig: true,
        ku_key_cert_sign: false,
        has_eku: true,
        eku_server_auth: true,
        has_san: true,
        san_start: 317,
        san_end: 330,
        _pad: [0, 0, 0, 0, 0, 0],
    }
}

#[verifier::opaque]
pub open spec fn spec_nonvac_cert_hs_body() -> Seq<u8> {
    seq![0x00u8, 0x00, 0x01, 0x66, 0x00, 0x01, 0x61] + spec_nonvac_leaf_der() + seq![0x00u8, 0x00]
}

#[verifier::rlimit(20)]
proof fn lemma_nonvac_cert_hs_body_framing()
    requires
        spec_nonvac_leaf_der().len() == 353,
    ensures
        spec_nonvac_cert_hs_body().len() == 362,
        spec_nonvac_cert_hs_body()[0] == 0x00u8,
        spec_nonvac_cert_hs_body()[1] == 0x00u8,
        spec_nonvac_cert_hs_body()[2] == 0x01u8,
        spec_nonvac_cert_hs_body()[3] == 0x66u8,
        spec_is_subslice_within(
            spec_nonvac_cert_hs_body(),
            4,
            362,
            spec_nonvac_leaf_der(),
            7,
            360,
        ),
{
    reveal(spec_nonvac_cert_hs_body);
    let body = spec_nonvac_cert_hs_body();
    let der = spec_nonvac_leaf_der();
    assert(body.len() == 362);
    assert(der =~= body.subrange(7, 360));
}

/// Non-vacuity witness for `spec_san_matches_hostname`: proves both exact
/// (`"example.com"`) and single-label wildcard (`"*.example.com"` matching
/// `"api.example.com"`) `dNSName` entries are satisfiable.
#[verifier::rlimit(20)]
pub proof fn lemma_nonvac_san_matches_hostname()
    ensures
        spec_san_matches_hostname(
            seq![0x82u8, 0x0b] + spec_nonvac_sni_host(),
            spec_nonvac_sni_host(),
        ),
        spec_san_matches_hostname(
            seq![
                0x82u8, 0x0d, 0x2a, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63,
                0x6f, 0x6d,
            ],
            seq![
                0x61u8, 0x70, 0x69, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63,
                0x6f, 0x6d,
            ],
        ),
{
    reveal(spec_der_read_tl);
    reveal(spec_san_matches_hostname_from);

    let host = spec_nonvac_sni_host();
    let exact_san = seq![0x82u8, 0x0b] + host;
    assert(exact_san.len() == 13);
    assert(exact_san.subrange(2, 13) =~= host);
    assert(spec_der_read_tl(exact_san, 0) == Some((0x82u8, 2, 13)));
    assert(spec_dns_name_matches(host, host));
    assert(spec_san_matches_hostname_from(exact_san, 13, host, true));
    assert(spec_san_matches_hostname(exact_san, host));

    let wc_pat = seq![
        0x2au8, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d,
    ];
    let wc_host = seq![
        0x61u8, 0x70, 0x69, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d,
    ];
    let wc_san = seq![0x82u8, 0x0d] + wc_pat;
    assert(wc_san.len() == 15);
    assert(wc_san =~= seq![
        0x82u8, 0x0d, 0x2a, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d,
    ]);
    assert(wc_san.subrange(2, 15) =~= wc_pat);
    assert(spec_der_read_tl(wc_san, 0) == Some((0x82u8, 2, 15)));
    assert(wc_pat[9] == 0x2eu8);
    assert(wc_pat.subrange(1, 13) =~= wc_host.subrange(3, 15));
    assert(spec_dns_name_matches(wc_pat, wc_host));
    assert(spec_san_matches_hostname_from(wc_san, 15, wc_host, true));
    assert(spec_san_matches_hostname(wc_san, wc_host));
}

#[verifier::rlimit(40)]
proof fn lemma_nonvac_leaf_spki_sound()
    ensures
        spec_nonvac_leaf_der().len() == 353,
        spec_der_read_tl(spec_nonvac_leaf_der(), 137) == Some((0x30u8, 139, 257)),
        spec_x509_parse_spki(spec_nonvac_leaf_der().subrange(137, 257))
            == Some((X509_KEY_EC_P384, spec_nonvac_p384_pubkey_bytes()@)),
{
    reveal(spec_der_read_tl);
    reveal(spec_spki_alg_ec_p256);
    reveal(spec_spki_alg_ec_p384);
    reveal(spec_x509_parse_spki);
    reveal(spec_sig_alg_ecdsa_sha384_tlv);
    reveal(spec_gts_root_r4_subject_der);
    reveal(spec_nonvac_p384_pubkey_bytes);
    reveal(spec_nonvac_leaf_spki);
    reveal(spec_nonvac_leaf_exts);
    reveal(spec_nonvac_leaf_tbs);
    reveal(spec_nonvac_leaf_der);

    let der = spec_nonvac_leaf_der();
    let spki = spec_nonvac_leaf_spki();
    let p384 = spec_nonvac_p384_pubkey_bytes();

    assert(spec_gts_root_r4_subject_der().len() == 73);
    assert(spec_nonvac_leaf_spki().len() == 120);
    assert(spec_nonvac_leaf_exts().len() == 73);
    assert(spec_nonvac_leaf_tbs().len() == 326);
    assert(der.len() == 353);
    assert(der.subrange(137, 257) =~= spki);
    assert(spec_der_read_tl(der, 137) == Some((0x30u8, 139, 257)));
    assert(spec_der_read_tl(spki, 0) == Some((0x30u8, 2, 120)));
    assert(spec_der_read_tl(spki, 2) == Some((0x30u8, 4, 20)));
    assert(spec_der_read_tl(spki, 20) == Some((0x03u8, 22, 120)));
    assert(spki[22] == 0x00u8);
    assert(spki[23] == 0x04u8);
    assert(spki.subrange(4, 20) =~= spec_spki_alg_ec_p384());
    assert(spki.subrange(4, 20).len() == 16);
    assert(spec_spki_alg_ec_p256().len() == 19);
    assert(spki.subrange(23, 120) =~= p384@);
    assert(spec_x509_parse_spki(spki) == Some((X509_KEY_EC_P384, p384@)));
}

#[verifier::rlimit(20)]
proof fn lemma_nonvac_der_exts_slice()
    ensures
        spec_nonvac_leaf_der().len() == 353,
        forall|i: int|
            257 <= i < 330 ==> spec_nonvac_leaf_der()[i] == spec_nonvac_leaf_exts()[i - 257],
{
    reveal(spec_nonvac_leaf_der);
    reveal(spec_nonvac_leaf_tbs);
    reveal(spec_nonvac_leaf_spki);
    reveal(spec_nonvac_leaf_exts);
    reveal(spec_nonvac_p384_pubkey_bytes);
    reveal(spec_sig_alg_ecdsa_sha384_tlv);
    reveal(spec_gts_root_r4_subject_der);
    assert(spec_gts_root_r4_subject_der().len() == 73);
    assert(spec_nonvac_leaf_spki().len() == 120);
    assert(spec_nonvac_leaf_exts().len() == 73);
    assert(spec_nonvac_leaf_tbs().len() == 326);
    assert(spec_nonvac_leaf_der().len() == 353);
}

#[verifier::rlimit(60)]
proof fn lemma_nonvac_leaf_exts_sound()
    ensures
        spec_nonvac_leaf_der().len() == 353,
        spec_nonvac_leaf_der().subrange(317, 330)
            == seq![0x82u8, 0x0b] + spec_nonvac_sni_host(),
        spec_tbs_tail_and_extensions_sound(
            spec_nonvac_leaf_der(),
            2u8,
            257,
            330,
            spec_nonvac_leaf_cert(),
        ),
        spec_san_ext_valid(spec_nonvac_leaf_der(), 257, 330, 317, 330),
{
    reveal(spec_der_read_tl);
    reveal(spec_oid_bc_tlv);
    reveal(spec_oid_ku_tlv);
    reveal(spec_oid_san_tlv);
    reveal(spec_oid_eku_tlv);
    reveal(spec_oid_kp_server_auth_tlv);
    reveal(spec_oid_any_eku_tlv);
    reveal(spec_parse_basic_constraints_val);
    reveal(spec_parse_key_usage_val);
    reveal(spec_parse_san_val);
    reveal(spec_eku_ext_val_sound);
    reveal(spec_raw_ext_valid_at);
    reveal(spec_tbs_tail_and_extensions_sound);
    reveal(spec_san_ext_valid);
    reveal(spec_nonvac_leaf_exts);

    lemma_nonvac_der_exts_slice();
    let exts_bytes = spec_nonvac_leaf_exts();
    let sni = spec_nonvac_sni_host();
    let der = spec_nonvac_leaf_der();
    let c = spec_nonvac_leaf_cert();

    assert(exts_bytes.len() == 73);
    assert(der.subrange(317, 330) =~= seq![0x82u8, 0x0b] + sni);

    assert(spec_der_read_tl(der, 257) == Some((0xa3u8, 259, 330)));
    assert(spec_der_read_tl(der, 259) == Some((0x30u8, 261, 330)));
    assert(spec_tbs_unique_ids_advance(der, 2u8, 257, 330) == Some(257));

    let e_bc = X509RawExtSpec {
        ext_start: 261,
        ext_end: 272,
        oid_tlv: spec_oid_bc_tlv(),
        critical: false,
        val_body: 270,
        val_end: 272,
    };
    let e_ku = X509RawExtSpec {
        ext_start: 272,
        ext_end: 285,
        oid_tlv: spec_oid_ku_tlv(),
        critical: false,
        val_body: 281,
        val_end: 285,
    };
    let e_eku = X509RawExtSpec {
        ext_start: 285,
        ext_end: 306,
        oid_tlv: spec_oid_eku_tlv(),
        critical: false,
        val_body: 294,
        val_end: 306,
    };
    let e_san = X509RawExtSpec {
        ext_start: 306,
        ext_end: 330,
        oid_tlv: spec_oid_san_tlv(),
        critical: false,
        val_body: 315,
        val_end: 330,
    };
    let exts = seq![e_bc, e_ku, e_eku, e_san];

    assert(der.subrange(263, 268) =~= spec_oid_bc_tlv());
    assert(der.subrange(274, 279) =~= spec_oid_ku_tlv());
    assert(der.subrange(287, 292) =~= spec_oid_eku_tlv());
    assert(der.subrange(308, 313) =~= spec_oid_san_tlv());
    lemma_ext_oids_distinct();

    assert(spec_raw_ext_valid_at(der, e_bc));
    assert(spec_raw_ext_valid_at(der, e_ku));
    assert(spec_raw_ext_valid_at(der, e_eku));
    assert(spec_raw_ext_valid_at(der, e_san));

    assert(spec_parse_basic_constraints_val(der, 270, 272) == Some((false, false, 0u8)));
    assert(spec_der_read_tl(der, 281) == Some((0x03u8, 283, 285)));
    assert(der[283] == 0x07u8 && der[284] == 0x80u8);
    assert((0x80u8 & 0x80u8) != 0u8 && (0x80u8 & 0x04u8) == 0u8) by (bit_vector);
    assert(spec_parse_key_usage_val(der, 281, 285) == Some((true, false)));
    assert(spec_parse_san_val(der, 315, 330) == Some((317, 330)));

    let kp_oids: Seq<(int, int)> = seq![(296, 306)];
    assert(der.subrange(296, 306) =~= spec_oid_kp_server_auth_tlv());
    assert(spec_is_eku_oid_tlv_at(der, 296, 306));
    assert(kp_oids.len() == 1 && kp_oids[0] == (296, 306));
    assert(exists|m: int|
        0 <= m < kp_oids.len()
            && ({
                let (s, e) = #[trigger] kp_oids[m];
                der.subrange(s, e) == spec_oid_kp_server_auth_tlv()
                    || der.subrange(s, e) == spec_oid_any_eku_tlv()
            })) by {
        let m: int = 0;
        let (s, e) = kp_oids[m];
        assert(der.subrange(s, e) == spec_oid_kp_server_auth_tlv());
    };
    assert(spec_eku_oids_partition_at(der, 296, 306, kp_oids, true));
    assert(spec_der_read_tl(der, 294) == Some((0x30u8, 296, 306)));
    lemma_eku_ext_val_sound_from_partition(der, 294, 296, 306, kp_oids, true);
    assert(spec_eku_ext_val_sound(der, 294, 306, true));

    assert(exts.len() == 4);
    assert(spec_tbs_tail_and_extensions_at(der, 2u8, 257, 330, c, exts));
    assert(spec_tbs_tail_and_extensions_sound(der, 2u8, 257, 330, c));
    assert(spec_san_ext_at(der, 257, 306, 313, 257, 330, 317, 330));
    assert(spec_san_ext_valid(der, 257, 330, 317, 330));
}

/// Non-vacuity witness for `spec_x509_cert_parsed_sound` on a concrete
/// 353-byte X.509v3 P-384 leaf certificate DER (zero parameters, zero
/// assumptions, zero admits).
#[verifier::rlimit(60)]
pub proof fn lemma_nonvac_x509_cert_parsed_sound()
    ensures
        spec_nonvac_leaf_der().len() == 353,
        spec_nonvac_leaf_der().subrange(28, 101) == spec_gts_root_r4_subject_der(),
        spec_nonvac_leaf_der().subrange(317, 330)
            == seq![0x82u8, 0x0b] + spec_nonvac_sni_host(),
        spec_x509_cert_parsed_sound(spec_nonvac_leaf_der(), spec_nonvac_leaf_cert()),
{
    reveal(spec_der_read_tl);
    reveal(spec_sig_alg_ecdsa_sha256_tlv);
    reveal(spec_sig_alg_ecdsa_sha384_tlv);
    reveal(spec_x509_parse_time);
    reveal(spec_x509_cert_parsed_sound);
    reveal(spec_gts_root_r4_subject_der);
    reveal(spec_nonvac_p384_pubkey_bytes);
    reveal(spec_nonvac_leaf_spki);
    reveal(spec_nonvac_leaf_exts);
    reveal(spec_nonvac_leaf_tbs);
    reveal(spec_nonvac_leaf_der);

    let der = spec_nonvac_leaf_der();
    let c = spec_nonvac_leaf_cert();
    let alg = spec_sig_alg_ecdsa_sha384_tlv();

    lemma_nonvac_leaf_spki_sound();
    lemma_nonvac_leaf_exts_sound();

    assert(c.wf(353));
    assert(spec_x509_pk_view(c.pub_key) == spec_nonvac_p384_pubkey_bytes()@);
    assert(spec_der_read_tl(der, 0) == Some((0x30u8, 4, 353)));
    assert(spec_der_read_tl(der, 4) == Some((0x30u8, 8, 330)));
    assert(spec_der_read_tl(der, 330) == Some((0x30u8, 332, 342)));
    assert(der.subrange(330, 342) =~= alg);
    assert(der.subrange(16, 28) =~= alg);
    assert(spec_x509_parse_sig_alg(der.subrange(330, 342)) == Some(c.sig_alg));
    assert(spec_x509_parse_sig_alg(der.subrange(16, 28)) == Some(c.sig_alg));
    assert(spec_der_read_tl(der, 16) == Some((0x30u8, 18, 28)));
    assert(spec_der_read_tl(der, 342) == Some((0x03u8, 344, 353)));
    assert(der[344] == 0x00u8);

    // Header (v3, serial = 1)
    assert(spec_der_read_tl(der, 8) == Some((0xa0u8, 10, 13)));
    assert(spec_der_read_tl(der, 13) == Some((0x02u8, 15, 16)));
    assert(spec_tbs_header_sound(der, 8, 16) == Some(2u8));

    // Issuer (GTS Root R4 subject DER, 73 bytes), Validity, Subject
    assert(der.subrange(28, 101) =~= spec_gts_root_r4_subject_der());
    assert(spec_der_read_tl(der, 28) == Some((0x30u8, 30, 101)));
    assert(spec_der_read_tl(der, 133) == Some((0x30u8, 135, 137)));
    assert(spec_der_read_tl(der, 101) == Some((0x30u8, 103, 133)));
    assert(spec_der_read_tl(der, 103) == Some((0x17u8, 105, 118)));
    assert(spec_der_read_tl(der, 118) == Some((0x17u8, 120, 133)));
    assert(spec_civil_to_unix_secs(2025, 1, 1, 0, 0, 0) == Some(1_735_689_600u64)) by {
        assert(spec_leap_years_before(2025) - spec_leap_years_before(1970) == 14) by (compute_only);
    };
    assert(spec_civil_to_unix_secs(2027, 1, 1, 0, 0, 0) == Some(1_798_761_600u64)) by {
        assert(spec_leap_years_before(2027) - spec_leap_years_before(1970) == 14) by (compute_only);
    };
    assert(spec_x509_parse_time(der, 103, 133) == Some((1_735_689_600u64, 118)));
    assert(spec_x509_parse_time(der, 118, 133) == Some((1_798_761_600u64, 133)));
    assert(spec_tbs_validity_sound(der, 101, 133, c.not_before, c.not_after));
    assert(spec_x509_cert_parsed_sound(der, c));
}

/// Non-vacuity witness for `spec_tls13_chain_witness_valid`,
/// `spec_tls13_cert_chain_and_cv_sound`, and
/// `spec_tls13_cert_chain_and_cv_sound_policy` (both `allow_p256_leaf = false`
/// and `allow_p256_leaf = true`).
///
/// Concretely witnessed:
/// - TLS 1.3 `Certificate` handshake framing (`spec_nonvac_cert_hs_body()`)
/// - Non-empty 353-byte P-384 X.509v3 leaf cert DER (`spec_nonvac_leaf_der()`)
/// - Leaf P-384 pubkey is the on-curve NIST P-384 basepoint (`spec_on_p384_affine`)
/// - Leaf issuer DER matches pinned `GTS Root R4` (`spec_gts_root_r4_subject_der()`)
/// - Full structural soundness (`spec_x509_cert_parsed_sound`)
/// - Validity window (`1_735_689_600 <= 1_750_000_000 <= 1_798_761_600`)
/// - Leaf key usage, EKU, and exact SAN `dNSName` match for `"example.com"`
/// - Non-P-256 leaf policy compliance (`allow_p256_leaf = false`)
///
/// Parameterized ONLY on the two cryptographic signature checks:
/// - `spec_tls13_server_cv_valid_policy` (valid `CertificateVerify` sig)
/// - `spec_x509_is_signed_by_pinned_root` (valid pinned-root CA sig over leaf)
#[verifier::rlimit(80)]
pub proof fn lemma_nonvac_tls13_cert_chain_and_cv_sound_policy(
    cv_hs_body: Seq<u8>,
    th_cert: Seq<u8>,
)
    requires
        spec_tls13_server_cv_valid_policy(
            spec_nonvac_leaf_cert().pub_key,
            th_cert,
            cv_hs_body,
            false,
        ),
        spec_x509_is_signed_by_pinned_root(
            spec_nonvac_leaf_der(),
            spec_nonvac_leaf_cert(),
            spec_nonvac_sni_host(),
        ),
    ensures
        spec_tls13_chain_witness_valid(
            spec_nonvac_cert_hs_body(),
            cv_hs_body,
            th_cert,
            spec_nonvac_sni_host(),
            spec_nonvac_now_unix(),
            seq![spec_nonvac_leaf_der()],
            seq![spec_nonvac_leaf_cert()],
            false,
        ),
        spec_tls13_cert_chain_and_cv_sound(
            spec_nonvac_cert_hs_body(),
            cv_hs_body,
            th_cert,
            spec_nonvac_sni_host(),
            spec_nonvac_now_unix(),
        ),
        spec_tls13_cert_chain_and_cv_sound_policy(
            spec_nonvac_cert_hs_body(),
            cv_hs_body,
            th_cert,
            spec_nonvac_sni_host(),
            spec_nonvac_now_unix(),
            false,
        ),
        spec_tls13_cert_chain_and_cv_sound_policy(
            spec_nonvac_cert_hs_body(),
            cv_hs_body,
            th_cert,
            spec_nonvac_sni_host(),
            spec_nonvac_now_unix(),
            true,
        ),
{
    reveal(spec_nonvac_p384_pubkey_bytes);
    reveal(spec_gts_root_r4_subject_der);

    let cert_hs_body = spec_nonvac_cert_hs_body();
    let leaf_der = spec_nonvac_leaf_der();
    let leaf_cert = spec_nonvac_leaf_cert();
    let sni_host = spec_nonvac_sni_host();
    let now_unix = spec_nonvac_now_unix();
    let ders: Seq<Seq<u8>> = seq![leaf_der];
    let certs: Seq<X509CertParsed> = seq![leaf_cert];

    lemma_nonvac_x509_cert_parsed_sound();
    lemma_nonvac_p384_pubkey_on_curve();
    lemma_nonvac_san_matches_hostname();
    lemma_nonvac_cert_hs_body_framing();

    // Explicitly witness that the leaf public key is on-curve and the issuer
    // matches the pinned GTS Root R4 subject DER.
    let qx = spec_be_bytes_prefix(leaf_cert.pub_key.p384@.subrange(1, 49), 48);
    let qy = spec_be_bytes_prefix(leaf_cert.pub_key.p384@.subrange(49, 97), 48);
    assert(leaf_cert.pub_key.p384[0] == 0x04u8);
    assert(spec_on_p384_affine(qx, qy));
    let issuer = leaf_der.subrange(leaf_cert.issuer_start as int, leaf_cert.issuer_end as int);
    assert(issuer == spec_gts_root_r4_subject_der());

    assert(spec_tls13_server_cv_valid(leaf_cert.pub_key, th_cert, cv_hs_body));
    assert(spec_tls13_server_cv_valid_policy(leaf_cert.pub_key, th_cert, cv_hs_body, false));
    assert(spec_tls13_server_cv_valid_policy(leaf_cert.pub_key, th_cert, cv_hs_body, true));
    assert(spec_nonvac_now_unix() > 0);
    assert(sni_host.len() > 0);
    assert(cert_hs_body.len() >= 4);
    assert(cert_hs_body[0] as int == 0);
    let ctx_len = cert_hs_body[0] as int;
    let list_pos = 1 + ctx_len;
    assert(list_pos == 1 && list_pos + 3 <= cert_hs_body.len());
    let list_len = (cert_hs_body[list_pos] as int) * 65536
        + (cert_hs_body[list_pos + 1] as int) * 256
        + (cert_hs_body[list_pos + 2] as int);
    let entries_start = list_pos + 3;
    let entries_end = entries_start + list_len;
    assert(list_len == 358 && entries_start == 4 && entries_end == 362);
    assert(ders.len() == 1 && certs.len() == 1);
    assert(ders[0] == leaf_der && certs[0] == leaf_cert);
    assert(!certs[0].is_ca);
    assert(certs[0].has_key_usage ==> certs[0].ku_digital_sig);
    assert(certs[0].has_eku ==> certs[0].eku_server_auth);
    assert(certs[0].has_san);
    assert(spec_san_matches_hostname(
        ders[0].subrange(certs[0].san_start as int, certs[0].san_end as int),
        sni_host,
    ));
    assert(spec_tls13_server_cv_valid(certs[0].pub_key, th_cert, cv_hs_body));
    assert(spec_x509_is_signed_by_pinned_root(
        ders[ders.len() - 1],
        certs[certs.len() - 1],
        sni_host,
    ));
    assert(forall|i: int|
        0 <= i < ders.len() ==> ({
            let d = #[trigger] ders[i];
            let c = certs[i];
            d.len() > 0
                && (exists|s: int, e: int|
                    #[trigger] spec_is_subslice_within(
                        cert_hs_body,
                        entries_start,
                        entries_end,
                        d,
                        s,
                        e,
                    ))
                && c.wf(d.len() as int)
                && spec_x509_cert_parsed_sound(d, c)
                && c.not_before <= now_unix <= c.not_after
        })) by {
        assert(spec_is_subslice_within(cert_hs_body, 4, 362, leaf_der, 7, 360));
    };
    assert(forall|j: int|
        1 <= j < certs.len() ==> ({
            let child_der = ders[j - 1];
            let child = certs[j - 1];
            let ca_der = ders[j];
            let ca = #[trigger] certs[j];
            ca.is_ca
                && ca.pub_key.alg != X509_KEY_EC_P256
                && (ca.has_path_len ==> (j - 1) <= (ca.path_len as int))
                && (ca.has_key_usage ==> ca.ku_key_cert_sign)
                && (ca.has_eku ==> ca.eku_server_auth)
                && ca.not_before <= now_unix <= ca.not_after
                && child_der.subrange(child.issuer_start as int, child.issuer_end as int)
                    == ca_der.subrange(ca.subject_start as int, ca.subject_end as int)
                && spec_x509_verify_cert_sig(child_der, child, ca.pub_key)
        }));

    assert(spec_tls13_chain_witness_valid(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
        ders,
        certs,
        false,
    ));
    assert(spec_tls13_chain_witness_valid(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
        ders,
        certs,
        true,
    ));
    assert(spec_tls13_cert_chain_and_cv_sound(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
    ));
    assert(spec_tls13_cert_chain_and_cv_sound_policy(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
        false,
    ));
    assert(spec_tls13_cert_chain_and_cv_sound_policy(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
        true,
    ));
}


} // verus!
