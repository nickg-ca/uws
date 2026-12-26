//! Tests for deterministic ECDSA P-384 signing (RFC 6979 A.2.6 vectors, edge cases, round trips).
use crate::p384::sign::{
    build_p384_csr_der, build_self_signed_p384_cert_der, ct_is_zero_48, encode_der_integer_48,
    encode_der_integer_48_ct, p384_ecdsa_sign_der, p384_ecdsa_sign_raw, p384_keygen_from_seed,
    p384_public_key_uncompressed,
};
use crate::p384::{p384_ecdsa_verify_der, p384_ecdsa_verify_raw};
use crate::x509::{x509_parse_cert, x509_verify_cert_sig, x509_verify_hostname};

fn nib(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("bad hex"),
    }
}

fn h48(s: &str) -> [u8; 48] {
    let b = s.as_bytes();
    assert_eq!(b.len(), 96);
    let mut out = [0u8; 48];
    for i in 0..48 {
        out[i] = (nib(b[2 * i]) << 4) | nib(b[2 * i + 1]);
    }
    out
}

const N: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973";
const N_M1: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52972";
const N_M2: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52971";
const GX: &str = "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7";
const GY: &str = "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f";
const GY_NEG: &str = "c9e821b569d9d390a26167406d6d23d6070be242d765eb831625ceec4a0f473ef59f4e30e2817e6285bce2846f15f1a0";
const G2X: &str = "08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61";
const G2Y: &str = "8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80";

// RFC 6979 A.2.6 (P-384, SHA-384).
const X: &str = "6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d896d5724e4c70a825f872c9ea60d2edf5";
const QX: &str = "ec3a4e415b4e19a4568618029f427fa5da9a8bc4ae92e02e06aae5286b300c64def8f0ea9055866064a254515480bc13";
const QY: &str = "8015d9b72d7d57244ea8ef9ac0c621896708a59367f9dfb9f54ca84b3f1c9db1288b231c3ae0d4fe7344fd2533264720";
const H_SAMPLE: &str = "9a9083505bc92276aec4be312696ef7bf3bf603f4bbd381196a029f340585312313bca4a9b5b890efee42c77b1ee25fe";
const R_SAMPLE: &str = "94edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4ea95ad133c81a648152e44acf96e36dd1e80fabe46";
const S_SAMPLE: &str = "99ef4aeb15f178cea1fe40db2603138f130e740a19624526203b6351d0a3a94fa329c145786e679e7b82c71a38628ac8";
const H_TEST: &str = "768412320f7b0aa5812fce428dc4706b3cae50e02a64caa16a782249bfe8efc4b7ef1ccb126255d196047dfedf17a0a9";
const R_TEST: &str = "8203b63d3c853e8d77227fb377bcf7b7b772e97892a80f36ab775d509d7a5feb0542a7f0812998da8f1dd3ca3cf023db";
const S_TEST: &str = "ddd0760448d42d8a43af45af836fce4de8be06b485e9b61b827c2f13173923e06a739f040649a667bf3b828246baa5a5";

fn pub_of(d: &[u8; 48]) -> [u8; 97] {
    p384_public_key_uncompressed(d)
}

fn split_sig(sig: &[u8; 96]) -> ([u8; 48], [u8; 48]) {
    let mut r = [0u8; 48];
    let mut s = [0u8; 48];
    r.copy_from_slice(&sig[..48]);
    s.copy_from_slice(&sig[48..]);
    (r, s)
}

#[test]
fn rfc6979_a26_public_key() {
    let q = pub_of(&h48(X));
    assert_eq!(q[0], 0x04);
    assert_eq!(&q[1..49], &h48(QX));
    assert_eq!(&q[49..97], &h48(QY));
}

#[test]
fn rfc6979_a26_exact_signatures() {
    let x = h48(X);
    for (h, r, s) in [(H_SAMPLE, R_SAMPLE, S_SAMPLE), (H_TEST, R_TEST, S_TEST)] {
        let sig = p384_ecdsa_sign_raw(&x, &h48(h));
        let (rb, sb) = split_sig(&sig);
        assert_eq!(rb, h48(r));
        assert_eq!(sb, h48(s));
        let q = pub_of(&x);
        assert!(p384_ecdsa_verify_raw(&q, &h48(h), &rb, &sb));
    }
}

#[test]
fn pubkey_edge_scalars() {
    let mut one = [0u8; 48];
    one[47] = 1;
    let q1 = pub_of(&one);
    assert_eq!(&q1[1..49], &h48(GX));
    assert_eq!(&q1[49..97], &h48(GY));
    let mut two = [0u8; 48];
    two[47] = 2;
    let q2 = pub_of(&two);
    assert_eq!(&q2[1..49], &h48(G2X));
    assert_eq!(&q2[49..97], &h48(G2Y));
    let qn1 = pub_of(&h48(N_M1));
    assert_eq!(&qn1[1..49], &h48(GX));
    assert_eq!(&qn1[49..97], &h48(GY_NEG));
    // [0]G and [n]G are the point at infinity: (0, 0) coordinates.
    let q0 = pub_of(&[0u8; 48]);
    assert_eq!(&q0[1..97], &[0u8; 96][..]);
    let qn = pub_of(&h48(N));
    assert_eq!(&qn[1..97], &[0u8; 96][..]);
}

#[test]
fn keygen_edge_seeds() {
    let mut one = [0u8; 48];
    one[47] = 1;
    assert_eq!(p384_keygen_from_seed(&[0u8; 48]), one);
    assert_eq!(p384_keygen_from_seed(&h48(N_M1)), one);
    assert_eq!(p384_keygen_from_seed(&h48(N_M2)), h48(N_M1));
    let mut two = [0u8; 48];
    two[47] = 2;
    assert_eq!(p384_keygen_from_seed(&h48(N)), two);
    assert_eq!(
        p384_keygen_from_seed(&[0xffu8; 48]),
        h48(
            "000000000000000000000000000000000000000000000000389cb27e0bc8d220a7e5f24db74f58851313e695333ad68e"
        )
    );
    // Every output is a valid non-zero scalar below n (public key is finite).
    for seed in [
        [0u8; 48],
        [0xffu8; 48],
        h48(N),
        h48(N_M1),
        h48(N_M2),
        h48(X),
    ] {
        let d = p384_keygen_from_seed(&seed);
        let q = pub_of(&d);
        assert_ne!(&q[1..97], &[0u8; 96][..]);
    }
}

#[test]
fn sign_verify_round_trip_edge_hashes() {
    let x = h48(X);
    let q = pub_of(&x);
    let hashes = [
        [0u8; 48],
        [0xffu8; 48],
        h48(N),
        h48(N_M1),
        h48(N_M2),
        h48(H_SAMPLE),
        h48(H_TEST),
        h48(
            "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff",
        ),
    ];
    for h in hashes.iter() {
        let sig = p384_ecdsa_sign_raw(&x, h);
        // Deterministic.
        assert_eq!(sig, p384_ecdsa_sign_raw(&x, h));
        let (r, s) = split_sig(&sig);
        assert!(p384_ecdsa_verify_raw(&q, h, &r, &s));
        let mut der = [0u8; 104];
        let len = p384_ecdsa_sign_der(&x, h, &mut der);
        assert!((8..=104).contains(&len));
        assert!(p384_ecdsa_verify_der(&q, h, &der[..len]));
    }
}

#[test]
fn sign_verify_edge_private_keys() {
    let mut one = [0u8; 48];
    one[47] = 1;
    let h = h48(H_SAMPLE);
    for d in [one, h48(N_M1), h48(N_M2), h48(X)] {
        let q = pub_of(&d);
        let sig = p384_ecdsa_sign_raw(&d, &h);
        let (r, s) = split_sig(&sig);
        assert!(p384_ecdsa_verify_raw(&q, &h, &r, &s));
        let mut der = [0u8; 104];
        let len = p384_ecdsa_sign_der(&d, &h, &mut der);
        assert!(p384_ecdsa_verify_der(&q, &h, &der[..len]));
    }
}

#[test]
fn distinct_messages_use_distinct_nonces() {
    let x = h48(X);
    let a = p384_ecdsa_sign_raw(&x, &h48(H_SAMPLE));
    let b = p384_ecdsa_sign_raw(&x, &h48(H_TEST));
    assert_ne!(a[..48], b[..48]);
}

#[test]
fn tampering_is_rejected() {
    let x = h48(X);
    let q = pub_of(&x);
    let h = h48(H_SAMPLE);
    let sig = p384_ecdsa_sign_raw(&x, &h);
    let (r, s) = split_sig(&sig);
    assert!(p384_ecdsa_verify_raw(&q, &h, &r, &s));
    let mut r2 = r;
    r2[17] ^= 0x01;
    assert!(!p384_ecdsa_verify_raw(&q, &h, &r2, &s));
    let mut s2 = s;
    s2[30] ^= 0x80;
    assert!(!p384_ecdsa_verify_raw(&q, &h, &r, &s2));
    let mut h2 = h;
    h2[0] ^= 0x01;
    assert!(!p384_ecdsa_verify_raw(&q, &h2, &r, &s));
    let mut q2 = q;
    q2[5] ^= 0x01;
    assert!(!p384_ecdsa_verify_raw(&q2, &h, &r, &s));
    // DER: wrong hash and bit flips are rejected.
    let mut der = [0u8; 104];
    let len = p384_ecdsa_sign_der(&x, &h, &mut der);
    assert!(p384_ecdsa_verify_der(&q, &h, &der[..len]));
    assert!(!p384_ecdsa_verify_der(&q, &h2, &der[..len]));
    let mut bad = der;
    bad[len - 3] ^= 0x01;
    assert!(!p384_ecdsa_verify_der(&q, &h, &bad[..len]));
}

#[test]
fn der_encoding_shapes() {
    // r and s with leading zero bytes and high bits exercise the DER length/padding paths.
    let x = h48(X);
    let mut seen_len = [false; 105];
    let mut h = [0u8; 48];
    for i in 0..64u8 {
        h[47] = i;
        h[0] = i.wrapping_mul(37);
        let mut der = [0u8; 104];
        let len = p384_ecdsa_sign_der(&x, &h, &mut der);
        seen_len[len] = true;
        assert_eq!(der[0], 0x30);
        assert_eq!(der[1] as usize + 2, len);
        assert_eq!(der[2], 0x02);
        let rl = der[3] as usize;
        assert_eq!(der[4 + rl], 0x02);
        let sl = der[5 + rl] as usize;
        assert_eq!(6 + rl + sl, len);
        let q = pub_of(&x);
        assert!(p384_ecdsa_verify_der(&q, &h, &der[..len]));
    }
}

#[test]
fn der_int48_ct_matches_reference_encoder() {
    let mut cases = [[0u8; 48]; 6];
    cases[0][47] = 1;
    cases[1][47] = 0x80;
    cases[2][0] = 0x7f;
    cases[3][0] = 0x80;
    cases[4][20] = 0x81;
    cases[5] = [0xffu8; 48];
    for c in cases.iter() {
        let mut ref_buf = [0u8; 51];
        let ref_len = encode_der_integer_48(c, &mut ref_buf, 0);
        let (ct_buf, ct_len) = encode_der_integer_48_ct(c);
        assert_eq!(ct_len, ref_len);
        assert_eq!(&ct_buf[..ct_len], &ref_buf[..ref_len]);
    }
}

#[test]
fn self_signed_p384_cert_parses_and_verifies() {
    let priv_scalar = h48(X);
    let mut cert_buf = [0u8; 512];
    let cert_len = build_self_signed_p384_cert_der(&priv_scalar, &mut cert_buf);
    assert!((265..=365).contains(&cert_len));
    let cert_der = &cert_buf[..cert_len];
    let parsed = x509_parse_cert(cert_der).expect("parse self-signed P-384 cert");
    assert_eq!(parsed.pub_key.alg, crate::x509::X509_KEY_EC_P384);
    assert_eq!(parsed.pub_key.p384, pub_of(&priv_scalar));
    assert!(x509_verify_cert_sig(cert_der, &parsed, &parsed.pub_key));
    assert!(x509_verify_hostname(cert_der, &parsed, b"uws.test"));
    assert!(!x509_verify_hostname(cert_der, &parsed, b"other.test"));
}

#[test]
fn ct_is_zero_48_edge_cases() {
    assert!(ct_is_zero_48(&[0u8; 48]));
    for idx in [0usize, 23, 47] {
        let mut buf = [0u8; 48];
        buf[idx] = 0x01;
        assert!(!ct_is_zero_48(&buf));
    }
}

#[test]
fn p384_csr_der_short_and_long_domains_verify() {
    let priv_scalar = h48(X);
    let pub_key = pub_of(&priv_scalar);
    let alg_ecdsa_sha384: [u8; 12] = [
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
    ];

    for domain in [
        &b"example.com"[..],
        &b"a1234567890123456789012345678901234567890123.example.com"[..],
    ] {
        let mut csr = [0u8; 512];
        let csr_len = build_p384_csr_der(&priv_scalar, domain, &mut csr);
        assert!(csr_len > 180 && csr_len <= 512);
        assert_eq!(csr[0], 0x30);
        let pos = if csr[1] == 0x81 {
            assert_eq!(csr[2] as usize + 3, csr_len);
            3
        } else {
            assert_eq!(csr[1], 0x82);
            let body = ((csr[2] as usize) << 8) | (csr[3] as usize);
            assert_eq!(body + 4, csr_len);
            4
        };
        // Parse CRI TLV length
        assert_eq!(csr[pos], 0x30);
        let cri_len = if csr[pos + 1] == 0x81 {
            3 + (csr[pos + 2] as usize)
        } else {
            assert_eq!(csr[pos + 1], 0x82);
            4 + (((csr[pos + 2] as usize) << 8) | (csr[pos + 3] as usize))
        };
        let cri = &csr[pos..pos + cri_len];
        let alg_off = pos + cri_len;
        assert_eq!(&csr[alg_off..alg_off + 12], &alg_ecdsa_sha384);
        let bit_off = alg_off + 12;
        assert_eq!(csr[bit_off], 0x03);
        let bit_len = csr[bit_off + 1] as usize;
        assert_eq!(csr[bit_off + 2], 0x00);
        let sig_der = &csr[bit_off + 3..bit_off + 2 + bit_len];
        assert_eq!(bit_off + 2 + bit_len, csr_len);

        let cri_hash = crate::sha384::sha384(cri);
        assert!(p384_ecdsa_verify_der(&pub_key, &cri_hash, sig_der));
        assert!(csr.windows(domain.len()).any(|w| w == domain));
    }
}
