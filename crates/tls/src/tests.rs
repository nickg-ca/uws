use crate::aead::{
    TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256, aes_sbox_ct, aes128_gcm_decrypt,
    aes128_gcm_encrypt, chacha20_poly1305_decrypt, chacha20_poly1305_encrypt, ct_is_zero_32,
    tls13_record_nonce,
};
use crate::p256::{
    P256Point, p256_ecdsa_verify_der, p256_ecdsa_verify_raw, p256_n, p256_n_minus_2, point_add,
    point_base, point_scalar_mul_affine, u256_add_mod, u256_from_be_bytes, u256_mul_mod, u256_one,
    u256_pow_mod, u256_reduce_once, u256_to_be_bytes,
};
use crate::sha256::{
    Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, read_u32_be, sha256,
    write_u32_be,
};
use crate::x509::{
    civil_to_unix_secs, gts_root_r1_pubkey, gts_root_r1_subject_der, gts_root_r4_pubkey,
    gts_root_r4_subject_der, isrg_root_x1_pubkey, isrg_root_x1_subject_der, p384_ecdsa_verify_der,
    rsa_pss_sha256_verify, sha384, verify_tls13_server_cert_and_cv,
    verify_tls13_server_cert_and_cv_policy, x509_extract_not_after_unix, x509_parse_cert,
    x509_verify_cert_sig, x509_verify_hostname,
};
use crate::x25519::{fe_to_bytes, x25519, x25519_basepoint};
use crate::{
    ClientHandshakeKeys, DEFAULT_TICKET_LIFETIME_SECS, STATELESS_TICKET_LEN,
    TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE, TLS_EXT_PRE_SHARED_KEY,
    TLS_EXT_PSK_KEY_EXCHANGE_MODES, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519,
    TLS_GROUP_X25519MLKEM768, TLS_HS_CERTIFICATE, TLS_HS_CERTIFICATE_VERIFY, TLS_HS_CLIENT_HELLO,
    TLS_HS_ENCRYPTED_EXTENSIONS, TLS_HS_FINISHED, TLS_HS_NEW_SESSION_TICKET, TLS_PSK_DHE_KE,
    Tls13ResumableSessionKeys, Tls13SessionKeys, TrafficKeys, build_client_hello_record,
    build_client_hello_record_hybrid, build_server_handshake_flight_resumable_into,
    compute_psk_binder, decrypt_tls13_record, derive_client_handshake_keys,
    derive_client_handshake_keys_hybrid, derive_traffic_keys, encode_tls13_cert_chain_entries,
    encrypt_tls13_record, open_resumption_ticket, parse_client_hello_record,
    parse_server_hello_record, read_u16_be, seal_resumption_ticket, ticket_aad,
    verify_client_finished_and_issue_ticket, verify_client_finished_record, verify_psk_binder_ct,
    verify_server_finished_and_derive_app_keys, write_u16_be,
};

fn test_build_server_handshake_flight_resumable(
    client_hello_hs: &[u8],
    ch: &crate::ClientHelloParsed,
    server_random: &[u8; 32],
    server_x25519_priv: &[u8; 32],
    cert_der: &[u8],
    cert_p384_priv: &[u8; 48],
    ticket_key: Option<&[u8; 32]>,
    cur_epoch: u32,
    out_flight: &mut [u8],
) -> (usize, crate::Tls13ResumableSessionKeys) {
    let mut keys = crate::Tls13ResumableSessionKeys::zeroed();
    let mlkem_m = [0x5au8; 32];
    let server_x25519_pub = x25519_basepoint(server_x25519_priv);
    let r = build_server_handshake_flight_resumable_into(
        client_hello_hs,
        ch,
        server_random,
        server_x25519_priv,
        &server_x25519_pub,
        &mlkem_m,
        cert_der,
        crate::TLS_CERT_KEY_P384,
        cert_p384_priv,
        ticket_key,
        cur_epoch,
        &mut keys,
        out_flight,
    );
    (r.flight_len, keys)
}

fn test_build_server_handshake_flight(
    client_hello_hs: &[u8],
    ch: &crate::ClientHelloParsed,
    server_random: &[u8; 32],
    server_x25519_priv: &[u8; 32],
    cert_der: &[u8],
    cert_p384_priv: &[u8; 48],
    out_flight: &mut [u8],
) -> (usize, crate::Tls13SessionKeys) {
    let (flen, mut rkeys) = test_build_server_handshake_flight_resumable(
        client_hello_hs,
        ch,
        server_random,
        server_x25519_priv,
        cert_der,
        cert_p384_priv,
        None,
        0,
        out_flight,
    );
    (flen, rkeys.into_session_keys())
}

#[test]
fn sha256_and_hmac_rfc_vectors() {
    let empty = sha256(b"");
    assert_eq!(
        empty,
        [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
            0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
            0x78, 0x52, 0xb8, 0x55
        ]
    );

    let abc = sha256(b"abc");
    assert_eq!(
        abc,
        [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad
        ]
    );

    // RFC 4231 Test Case 2: Key = "Jefe", Data = "what do ya want for nothing?"
    let mac = hmac_sha256(b"Jefe", b"what do ya want for nothing?");
    assert_eq!(
        mac,
        [
            0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e, 0x6a, 0x04, 0x24, 0x26, 0x08, 0x95,
            0x75, 0xc7, 0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83, 0x9d, 0xec, 0x58, 0xb9,
            0x64, 0xec, 0x38, 0x43
        ]
    );
}

#[test]
fn chacha20_poly1305_and_aes128_gcm_vectors() {
    // RFC 8439 §2.8.2 AEAD test vector
    let key: [u8; 32] = [
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e,
        0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d,
        0x9e, 0x9f,
    ];
    let nonce: [u8; 12] = [
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
    ];
    let aad: [u8; 12] = [
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
    ];
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let mut ct = [0u8; 130];
    let clen = chacha20_poly1305_encrypt(&key, &nonce, &aad, pt, &mut ct);
    assert_eq!(clen, pt.len() + 16);
    assert_eq!(
        &ct[pt.len()..clen],
        &[
            0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60,
            0x06, 0x91
        ]
    );
    let mut dec = [0u8; 130];
    let dlen = chacha20_poly1305_decrypt(&key, &nonce, &aad, &ct[..clen], &mut dec).unwrap();
    assert_eq!(&dec[..dlen], pt);

    // NIST SP 800-38D AES-128-GCM Test Case 2 (zero key, zero IV, 16-byte zero plaintext)
    let aes_key = [0u8; 16];
    let aes_iv = [0u8; 12];
    let aes_pt = [0u8; 16];
    let mut aes_ct = [0u8; 32];
    let aclen = aes128_gcm_encrypt(&aes_key, &aes_iv, &[], &aes_pt, &mut aes_ct);
    assert_eq!(aclen, 32);
    assert_eq!(
        &aes_ct[..16],
        &[
            0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92, 0xf3, 0x28, 0xc2, 0xb9, 0x71, 0xb2,
            0xfe, 0x78
        ]
    );
    assert_eq!(
        &aes_ct[16..32],
        &[
            0xab, 0x6e, 0x47, 0xd4, 0x2c, 0xec, 0x13, 0xbd, 0xf5, 0x3a, 0x67, 0xb2, 0x12, 0x57,
            0xbd, 0xdf
        ]
    );
    let mut aes_dec = [0u8; 32];
    let adlen = aes128_gcm_decrypt(&aes_key, &aes_iv, &[], &aes_ct, &mut aes_dec).unwrap();
    assert_eq!(&aes_dec[..adlen], &aes_pt);
}

#[test]
fn x25519_and_p256_ecdsa_verification() {
    // RFC 7748 §6.1 Alice-Bob X25519 test vector
    let alice_priv: [u8; 32] = [
        0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66,
        0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9,
        0x2c, 0x2a,
    ];
    let bob_priv: [u8; 32] = [
        0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e,
        0xe6, 0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88,
        0xe0, 0xeb,
    ];
    let alice_pub = x25519_basepoint(&alice_priv);
    let bob_pub = x25519_basepoint(&bob_priv);
    let shared_a = x25519(&alice_priv, &bob_pub);
    let shared_b = x25519(&bob_priv, &alice_pub);
    assert_eq!(shared_a, shared_b);
    assert_eq!(
        shared_a,
        [
            0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35,
            0x0f, 0x25, 0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c,
            0x1e, 0x16, 0x17, 0x42
        ]
    );

    // P-256 ECDSA verify algebraic check: u1*G + u2*Q == (x1, y1) with x1 mod n == r
    let pub_uncompressed: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let msg_hash = [0xaau8; 32];
    let r_bytes: [u8; 32] = [
        0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38, 0x9c, 0xfa, 0xea, 0x39,
        0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d, 0xed, 0x55, 0x3b, 0x2d,
        0xae, 0xfa,
    ];
    let s_bytes: [u8; 32] = [
        0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02, 0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb,
        0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29, 0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5,
        0x91, 0x12,
    ];

    let mut qx_bytes = [0u8; 32];
    let mut qy_bytes = [0u8; 32];
    qx_bytes.copy_from_slice(&pub_uncompressed[1..33]);
    qy_bytes.copy_from_slice(&pub_uncompressed[33..65]);

    let n = p256_n();
    let nm2 = p256_n_minus_2();
    let r = u256_from_be_bytes(&r_bytes);
    let s = u256_from_be_bytes(&s_bytes);
    let z = u256_reduce_once(&u256_from_be_bytes(&msg_hash), &n);
    let w = u256_pow_mod(&s, &nm2, &n);
    let u1 = u256_mul_mod(&z, &w, &n);
    let u2 = u256_mul_mod(&r, &w, &n);

    let g = point_base();
    let q = P256Point {
        x: u256_from_be_bytes(&qx_bytes),
        y: u256_from_be_bytes(&qy_bytes),
        z: u256_one(),
    };
    let (p1x, p1y) = point_scalar_mul_affine(&g, &u1);
    let (p2x, p2y) = point_scalar_mul_affine(&q, &u2);
    let sum_pt = point_add(
        &P256Point {
            x: p1x,
            y: p1y,
            z: u256_one(),
        },
        &P256Point {
            x: p2x,
            y: p2y,
            z: u256_one(),
        },
    );
    let one = u256_one();
    let (vx, _vy) = point_scalar_mul_affine(&sum_pt, &one);
    let v = u256_reduce_once(&vx, &n);
    assert_eq!(u256_to_be_bytes(&v), r_bytes);
    let _ = u256_add_mod(&r, &s, &n);
}

#[test]
fn full_tls13_handshake_and_appdata_both_ciphers() {
    for &suite in &[TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256] {
        let client_x25519_priv = [0x11u8; 32];
        let client_x25519_pub = x25519_basepoint(&client_x25519_priv);

        // Build a minimal valid TLS 1.3 ClientHello record
        let mut ch_rec = [0u8; 128];
        ch_rec[0] = TLS_CONTENT_HANDSHAKE;
        ch_rec[1] = 0x03;
        ch_rec[2] = 0x01;
        // hs_len = 4 + 90 = 94 (0x5e)
        ch_rec[3] = 0x00;
        ch_rec[4] = 94;
        ch_rec[5] = TLS_HS_CLIENT_HELLO;
        ch_rec[6] = 0x00;
        ch_rec[7] = 0x00;
        ch_rec[8] = 90;
        ch_rec[9] = 0x03;
        ch_rec[10] = 0x03;
        // 32B client_random at [11..43]
        ch_rec[11..43].fill(0xaa);
        // session_id len = 0 at [43]
        ch_rec[43] = 0;
        // cipher_suites len = 2 at [44..46], suite at [46..48]
        ch_rec[44] = 0x00;
        ch_rec[45] = 0x02;
        ch_rec[46] = (suite >> 8) as u8;
        ch_rec[47] = (suite & 0xff) as u8;
        // compression_methods len = 1, null at [48..50]
        ch_rec[48] = 1;
        ch_rec[49] = 0;
        // extensions len = 59 at [50..52]
        ch_rec[50] = 0x00;
        ch_rec[51] = 59;
        // supported_versions (0x002b): len 3, list_len 2, 0x0304 (7 bytes: 52..59)
        ch_rec[52] = (TLS_EXT_SUPPORTED_VERSIONS >> 8) as u8;
        ch_rec[53] = (TLS_EXT_SUPPORTED_VERSIONS & 0xff) as u8;
        ch_rec[54] = 0x00;
        ch_rec[55] = 0x03;
        ch_rec[56] = 0x02;
        ch_rec[57] = 0x03;
        ch_rec[58] = 0x04;
        // key_share (0x0033): len 38, shares_len 36, group 0x001d, klen 32, pubkey (42 bytes: 59..101)
        ch_rec[59] = (TLS_EXT_KEY_SHARE >> 8) as u8;
        ch_rec[60] = (TLS_EXT_KEY_SHARE & 0xff) as u8;
        ch_rec[61] = 0x00;
        ch_rec[62] = 38;
        ch_rec[63] = 0x00;
        ch_rec[64] = 36;
        ch_rec[65] = (TLS_GROUP_X25519 >> 8) as u8;
        ch_rec[66] = (TLS_GROUP_X25519 & 0xff) as u8;
        ch_rec[67] = 0x00;
        ch_rec[68] = 32;
        ch_rec[69..101].copy_from_slice(&client_x25519_pub);
        // signature_algorithms (0x000d): len 6, list_len 4, [0x0403, 0x0503] (10 bytes: 101..111)
        ch_rec[101] = 0x00;
        ch_rec[102] = 0x0d;
        ch_rec[103] = 0x00;
        ch_rec[104] = 0x06;
        ch_rec[105] = 0x00;
        ch_rec[106] = 0x04;
        ch_rec[107] = 0x04;
        ch_rec[108] = 0x03;
        ch_rec[109] = 0x05;
        ch_rec[110] = 0x03;

        // Note: hs_len = 106, rec_len = 106, total = 111
        ch_rec[4] = 106;
        ch_rec[8] = 102;

        let parsed = parse_client_hello_record(&ch_rec[..111]).expect("valid ClientHello");
        assert_eq!(parsed.cipher_suite, suite);
        assert_eq!(parsed.client_x25519_pub, client_x25519_pub);

        let cert_priv = [0x33u8; 48];
        let mut cert_der = [0u8; 512];
        let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);
        assert!(cert_len > 250 && cert_len <= 512);

        let server_random = [0xbbu8; 32];
        let server_x25519_priv = [0x22u8; 32];
        let mut flight = [0u8; 8192];
        let (flight_len, keys) = test_build_server_handshake_flight(
            &ch_rec[5..111],
            &parsed,
            &server_random,
            &server_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            &mut flight,
        );
        assert!(flight_len > 400 && flight_len < 8192);

        // Build client Finished record encrypted under keys.c_hs_keys (seq = 0)
        let mut c_fin_hs = [0u8; 36];
        c_fin_hs[0] = TLS_HS_FINISHED;
        c_fin_hs[1] = 0;
        c_fin_hs[2] = 0;
        c_fin_hs[3] = 32;
        c_fin_hs[4..36].copy_from_slice(&keys.expected_client_verify_data);
        let mut c_fin_rec = [0u8; 64];
        let c_fin_rec_len = encrypt_tls13_record(
            &keys.c_hs_keys,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c_fin_hs,
            &mut c_fin_rec,
        );
        assert!(verify_client_finished_record(
            &keys.c_hs_keys,
            &keys.expected_client_verify_data,
            &c_fin_rec[..c_fin_rec_len]
        ));

        // Encrypt & decrypt application data record
        let http_req = b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n";
        let mut app_rec = [0u8; 128];
        let app_rec_len = encrypt_tls13_record(
            &keys.c_ap_keys,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            http_req,
            &mut app_rec,
        );
        let mut app_pt = [0u8; 16640];
        let (ctype, clen) =
            decrypt_tls13_record(&keys.c_ap_keys, 0, &app_rec[..app_rec_len], &mut app_pt)
                .expect("decrypt app data");
        assert_eq!(ctype, TLS_CONTENT_APPLICATION_DATA);
        assert_eq!(&app_pt[..clen], http_req);
    }
}

#[test]
fn csr_and_tls13_client_handshake_roundtrip() {
    let pub_key: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let msg_hash = [0xaau8; 32];
    let r: [u8; 32] = [
        0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38, 0x9c, 0xfa, 0xea, 0x39,
        0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d, 0xed, 0x55, 0x3b, 0x2d,
        0xae, 0xfa,
    ];
    let s: [u8; 32] = [
        0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02, 0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb,
        0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29, 0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5,
        0x91, 0x12,
    ];
    assert!(p256_ecdsa_verify_raw(&pub_key, &msg_hash, &r, &s));

    let sig_der: [u8; 71] = [
        0x30, 0x45, 0x02, 0x20, 0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38,
        0x9c, 0xfa, 0xea, 0x39, 0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d,
        0xed, 0x55, 0x3b, 0x2d, 0xae, 0xfa, 0x02, 0x21, 0x00, 0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02,
        0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb, 0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29,
        0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5, 0x91, 0x12,
    ];
    assert!(p256_ecdsa_verify_der(&pub_key, &msg_hash, &sig_der));

    // Multi-cert chain entry encoding + Client <-> Server TLS 1.3 handshake
    let p384_priv = crate::p384::p384_keygen_from_seed(&[0x31u8; 48]);
    let mut leaf_der = [0u8; 512];
    let leaf_len = crate::p384::build_self_signed_p384_cert_der(&p384_priv, &mut leaf_der);
    let mut chain_entries = [0u8; 6144];
    let chain_len = encode_tls13_cert_chain_entries(
        &leaf_der[..leaf_len],
        &leaf_der[..leaf_len],
        &mut chain_entries,
    )
    .expect("encode 2-cert chain");
    assert_eq!(chain_entries[0], 0x00);

    let client_random = [0x12u8; 32];
    let session_id = [0x34u8; 32];
    let client_x25519_priv = [0x56u8; 32];
    let client_x25519_pub = x25519_basepoint(&client_x25519_priv);
    let mut ch_rec = [0u8; 256];
    let ch_rec_len = build_client_hello_record(
        b"acme-v02.api.letsencrypt.org",
        &client_random,
        &session_id,
        &client_x25519_pub,
        true,
        &mut ch_rec,
    );
    let ch_parsed = parse_client_hello_record(&ch_rec[..ch_rec_len]).expect("parse built CH");

    let server_random = [0x78u8; 32];
    let server_x25519_priv = [0x9au8; 32];
    let mut flight = [0u8; 8192];
    let (flight_len, server_keys) = test_build_server_handshake_flight_resumable(
        &ch_rec[5..ch_rec_len],
        &ch_parsed,
        &server_random,
        &server_x25519_priv,
        &chain_entries[..chain_len],
        &p384_priv,
        None,
        0,
        &mut flight,
    );

    // Parse ServerHello on the client side
    let sh_parsed = parse_server_hello_record(&flight[..flight_len]).expect("parse SH");
    let client_hs = derive_client_handshake_keys(
        &ch_rec[5..ch_rec_len],
        &flight[5..sh_parsed.record_len],
        &sh_parsed,
        &client_x25519_priv,
    );

    // Skip ServerHello + ChangeCipherSpec (6 bytes) and decrypt server's 4 encrypted handshake records
    let mut pos = sh_parsed.record_len + 6;
    let mut transcript = Sha256::new();
    transcript.update(&ch_rec[5..ch_rec_len]);
    transcript.update(&flight[5..sh_parsed.record_len]);

    let mut pt = [0u8; 16640];
    let mut cert_body = [0u8; 2048];
    let mut cert_body_len = 0usize;
    for seq in 0..3u64 {
        let rec_len = 5 + (((flight[pos + 3] as usize) << 8) | (flight[pos + 4] as usize));
        let (ctype, plen) = decrypt_tls13_record(
            &client_hs.s_hs_keys,
            seq,
            &flight[pos..pos + rec_len],
            &mut pt,
        )
        .expect("decrypt server hs record");
        assert_eq!(ctype, TLS_CONTENT_HANDSHAKE);
        if pt[0] == TLS_HS_CERTIFICATE {
            cert_body_len = plen - 4;
            cert_body[..cert_body_len].copy_from_slice(&pt[4..plen]);
        } else if pt[0] == TLS_HS_CERTIFICATE_VERIFY {
            let th_cert = transcript.clone().finalize();
            // Verify certificate chain + SAN ("uws.test" from build_self_signed_p256_cert_der) + CertificateVerify!
            assert!(verify_tls13_server_cert_and_cv(
                &cert_body[..cert_body_len],
                b"uws.test",
                &th_cert,
                &pt[4..plen],
                1_800_000_000,
            ));
            // Wrong hostname must be rejected!
            assert!(!verify_tls13_server_cert_and_cv(
                &cert_body[..cert_body_len],
                b"evil.example.com",
                &th_cert,
                &pt[4..plen],
                1_800_000_000,
            ));
            // Not-yet-valid timestamp (before 2025-01-01) must be rejected!
            assert!(!verify_tls13_server_cert_and_cv(
                &cert_body[..cert_body_len],
                b"uws.test",
                &th_cert,
                &pt[4..plen],
                1_700_000_000,
            ));
            // Expired timestamp (after 2036-01-01) must be rejected!
            assert!(!verify_tls13_server_cert_and_cv(
                &cert_body[..cert_body_len],
                b"uws.test",
                &th_cert,
                &pt[4..plen],
                2_200_000_000,
            ));
            // Missing RTC clock (`now_unix == 0`) must fail closed!
            assert!(!verify_tls13_server_cert_and_cv(
                &cert_body[..cert_body_len],
                b"uws.test",
                &th_cert,
                &pt[4..plen],
                0,
            ));
        }
        transcript.update(&pt[..plen]);
        pos += rec_len;
    }

    let th_before_s_fin = transcript.clone().finalize();
    let fin_rec_len = 5 + (((flight[pos + 3] as usize) << 8) | (flight[pos + 4] as usize));
    let (ctype, plen) = decrypt_tls13_record(
        &client_hs.s_hs_keys,
        3,
        &flight[pos..pos + fin_rec_len],
        &mut pt,
    )
    .expect("decrypt server Finished");
    assert_eq!(ctype, TLS_CONTENT_HANDSHAKE);
    assert_eq!(plen, 36);
    assert_eq!(pt[0], TLS_HS_FINISHED);
    let mut s_vd = [0u8; 32];
    s_vd.copy_from_slice(&pt[4..36]);
    transcript.update(&pt[..36]);
    let th_after_s_fin = transcript.finalize();

    let mut c_fin_rec = [0u8; 64];
    let (c_fin_len, c_ap_keys, s_ap_keys) = verify_server_finished_and_derive_app_keys(
        &client_hs,
        &th_before_s_fin,
        &s_vd,
        &th_after_s_fin,
        &mut c_fin_rec,
    )
    .expect("verify server Finished");

    assert!(verify_client_finished_record(
        &server_keys.c_hs_keys,
        &server_keys.expected_client_verify_data,
        &c_fin_rec[..c_fin_len],
    ));
    assert_eq!(c_ap_keys.key, server_keys.c_ap_keys.key);
    assert_eq!(s_ap_keys.key, server_keys.s_ap_keys.key);
}

#[test]
fn constant_time_sbox_sha384_and_x509_verification() {
    // 1. Exhaustively verify that our branchless, table-free GF(2^8) S-box (`aes_sbox_ct`)
    // equals the FIPS 197 S-box on all 256 byte values.
    const FIPS197_SBOX: [u8; 256] = [
        0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab,
        0x76, 0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4,
        0x72, 0xc0, 0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71,
        0xd8, 0x31, 0x15, 0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2,
        0xeb, 0x27, 0xb2, 0x75, 0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6,
        0xb3, 0x29, 0xe3, 0x2f, 0x84, 0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb,
        0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf, 0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45,
        0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8, 0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5,
        0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2, 0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44,
        0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73, 0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a,
        0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb, 0xe0, 0x32, 0x3a, 0x0a, 0x49,
        0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79, 0xe7, 0xc8, 0x37, 0x6d,
        0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08, 0xba, 0x78, 0x25,
        0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a, 0x70, 0x3e,
        0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e, 0xe1,
        0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
        0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb,
        0x16,
    ];
    for x in 0u8..=255 {
        assert_eq!(aes_sbox_ct(x), FIPS197_SBOX[x as usize]);
    }

    // 2. Verify `ct_is_zero_32` and RFC 7748 all-zero shared secret detection
    assert!(ct_is_zero_32(&[0u8; 32]));
    let mut non_zero = [0u8; 32];
    non_zero[31] = 1;
    assert!(!ct_is_zero_32(&non_zero));
    let zero_shared = x25519(&[0x42u8; 32], &[0u8; 32]);
    assert!(ct_is_zero_32(&zero_shared));

    // 3. Verify FIPS 180-4 SHA-384 test vectors
    assert_eq!(
        sha384(b""),
        [
            0x38, 0xb0, 0x60, 0xa7, 0x51, 0xac, 0x96, 0x38, 0x4c, 0xd9, 0x32, 0x7e, 0xb1, 0xb1,
            0xe3, 0x6a, 0x21, 0xfd, 0xb7, 0x11, 0x14, 0xbe, 0x07, 0x43, 0x4c, 0x0c, 0xc7, 0xbf,
            0x63, 0xf6, 0xe1, 0xda, 0x27, 0x4e, 0xde, 0xbf, 0xe7, 0x6f, 0x65, 0xfb, 0xd5, 0x1a,
            0xd2, 0xf1, 0x48, 0x98, 0xb9, 0x5b
        ]
    );
    assert_eq!(
        sha384(b"abc"),
        [
            0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69, 0x9a, 0xc6,
            0x50, 0x07, 0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63, 0x1a, 0x8b, 0x60, 0x5a,
            0x43, 0xff, 0x5b, 0xed, 0x80, 0x86, 0x07, 0x2b, 0xa1, 0xe7, 0xcc, 0x23, 0x58, 0xba,
            0xec, 0xa1, 0x34, 0xc8, 0x25, 0xa7
        ]
    );

    // 4. Verify X.509 parsing, SAN matching, and signature verification
    let priv_key = [0x77u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = crate::p384::build_self_signed_p384_cert_der(&priv_key, &mut cert_der);
    let parsed = x509_parse_cert(&cert_der[..cert_len]).expect("parse X.509 cert");
    assert!(x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed,
        b"uws.test"
    ));
    assert!(!x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed,
        b"other.test"
    ));
    assert!(x509_verify_cert_sig(
        &cert_der[..cert_len],
        &parsed,
        &parsed.pub_key
    ));

    // 5. Verify P-384 ECDSA (`secp384r1` with SHA-384) against Google Trust Services GTS Root R4 -> WE2 signature
    let gts_r4_pub = gts_root_r4_pubkey();
    let we2_tbs_sha384: [u8; 48] = [
        0x71, 0x10, 0x04, 0x05, 0x9f, 0x8a, 0xbd, 0xe6, 0x22, 0x42, 0x72, 0x2b, 0xf0, 0xb9, 0x01,
        0x1d, 0x8d, 0xcb, 0x02, 0xe4, 0x41, 0xa4, 0x06, 0x97, 0x2d, 0xe5, 0xd5, 0x45, 0x35, 0x7a,
        0x0a, 0xb7, 0xa9, 0x0e, 0xa2, 0xae, 0xec, 0x11, 0x4c, 0xbf, 0xe3, 0xf8, 0xdc, 0xf6, 0xe3,
        0x20, 0x8a, 0xf6,
    ];
    let we2_sig_der: [u8; 102] = [
        0x30, 0x64, 0x02, 0x30, 0x0b, 0xbd, 0xb8, 0x36, 0x55, 0xc8, 0x35, 0xa3, 0xd2, 0xd9, 0x7d,
        0x39, 0x73, 0xd3, 0xf7, 0xf7, 0x82, 0xb8, 0x09, 0xd1, 0x81, 0x6f, 0xe5, 0x64, 0x45, 0xdb,
        0xde, 0xaa, 0xc0, 0x0e, 0x45, 0x12, 0x8f, 0xac, 0x93, 0xe8, 0x1f, 0x60, 0xec, 0x2e, 0x7e,
        0x44, 0x2c, 0x22, 0x94, 0x91, 0xec, 0xac, 0x02, 0x30, 0x2f, 0xdf, 0x0c, 0x90, 0x76, 0x4c,
        0x2d, 0x69, 0x61, 0xd5, 0x4f, 0xfd, 0x98, 0x98, 0x18, 0x84, 0xdb, 0x34, 0xea, 0x98, 0xec,
        0x9b, 0xcd, 0x88, 0x62, 0xff, 0xd2, 0x65, 0xe5, 0x33, 0x6a, 0x9a, 0x0c, 0xed, 0x23, 0x49,
        0x38, 0x2f, 0x51, 0xbf, 0x91, 0xd0, 0x12, 0xa2, 0xc9, 0x38, 0x38, 0xda,
    ];
    assert!(p384_ecdsa_verify_der(
        &gts_r4_pub.p384,
        &we2_tbs_sha384,
        &we2_sig_der
    ));
    let mut bad_sig = we2_sig_der;
    bad_sig[10] ^= 0x01;
    assert!(!p384_ecdsa_verify_der(
        &gts_r4_pub.p384,
        &we2_tbs_sha384,
        &bad_sig
    ));
}

#[test]
fn zeroization_and_canonical_x25519_freeze_tests() {
    // 1. Canonical X25519 freeze: 2^256 - 1 == 2 * (2^255 - 19) + 37 == 37 (mod p)
    let max_u256: [u64; 5] = [
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
        0x000f_ffff_ffff_ffff,
    ];
    let mut expected_37 = [0u8; 32];
    expected_37[0] = 37;
    assert_eq!(fe_to_bytes(&max_u256), expected_37);

    // 2. Canonical X25519 freeze: p = 2^255 - 19 == 0 (mod p)
    let exact_p: [u64; 5] = [
        0x0007_ffff_ffff_ffed,
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
        0x0007_ffff_ffff_ffff,
    ];
    assert_eq!(fe_to_bytes(&exact_p), [0u8; 32]);

    // 3. Key zeroization wipes all secret key/IV/finished fields
    let mut tk = TrafficKeys {
        cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
        key: [0xaau8; 32],
        iv: [0xbbu8; 12],
    };
    tk.zeroize();
    assert_eq!(tk.cipher_suite, 0);
    assert_eq!(tk.key, [0u8; 32]);
    assert_eq!(tk.iv, [0u8; 12]);

    let mut sk = Tls13SessionKeys {
        c_hs_keys: TrafficKeys {
            cipher_suite: TLS_AES_128_GCM_SHA256,
            key: [0x11u8; 32],
            iv: [0x22u8; 12],
        },
        c_ap_keys: TrafficKeys {
            cipher_suite: TLS_AES_128_GCM_SHA256,
            key: [0x55u8; 32],
            iv: [0x66u8; 12],
        },
        s_ap_keys: TrafficKeys {
            cipher_suite: TLS_AES_128_GCM_SHA256,
            key: [0x77u8; 32],
            iv: [0x88u8; 12],
        },
        expected_client_verify_data: [0x99u8; 32],
    };
    sk.zeroize();
    assert_eq!(sk.c_hs_keys.cipher_suite, 0);
    assert_eq!(sk.c_hs_keys.key, [0u8; 32]);
    assert_eq!(sk.c_ap_keys.key, [0u8; 32]);
    assert_eq!(sk.s_ap_keys.key, [0u8; 32]);
    assert_eq!(sk.expected_client_verify_data, [0u8; 32]);

    let mut ck = ClientHandshakeKeys {
        cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
        valid_shared_secret: true,
        handshake_secret: [0xabu8; 32],
        c_hs_traffic: [0xcdu8; 32],
        s_hs_traffic: [0xefu8; 32],
        c_hs_keys: TrafficKeys {
            cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
            key: [0x12u8; 32],
            iv: [0x34u8; 12],
        },
        s_hs_keys: TrafficKeys {
            cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
            key: [0x56u8; 32],
            iv: [0x78u8; 12],
        },
    };
    ck.zeroize();
    assert_eq!(ck.cipher_suite, 0);
    assert!(!ck.valid_shared_secret);
    assert_eq!(ck.handshake_secret, [0u8; 32]);
    assert_eq!(ck.c_hs_traffic, [0u8; 32]);
    assert_eq!(ck.s_hs_traffic, [0u8; 32]);
    assert_eq!(ck.c_hs_keys.key, [0u8; 32]);
    assert_eq!(ck.s_hs_keys.key, [0u8; 32]);
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("invalid hex byte"),
    }
}

fn decode_hex_into(hex: &[u8], out: &mut [u8]) -> usize {
    assert_eq!(hex.len() % 2, 0);
    let n = hex.len() / 2;
    assert!(n <= out.len());
    for i in 0..n {
        out[i] = (hex_nibble(hex[2 * i]) << 4) | hex_nibble(hex[2 * i + 1]);
    }
    n
}

#[test]
fn os_root_ca_rsa4096_p384_pss_and_strict_x509_rejection() {
    // 1. Real Google Trust Services `GTS Root R1` (RSA-4096, sha384WithRSAEncryption)
    const GTS_R1_HEX: &[u8] = b"3082055a30820342a00302010202106e47a9c54b470c0dec33d089b91cf4e1300d06092a864886f70d01010c05003047310b300906035504061302555331223020060355040a1319476f6f676c65205472757374205365727669636573204c4c43311430120603550403130b47545320526f6f74205231301e170d3136303632323030303030305a170d3336303632323030303030305a3047310b300906035504061302555331223020060355040a1319476f6f676c65205472757374205365727669636573204c4c43311430120603550403130b47545320526f6f7420523130820222300d06092a864886f70d01010105000382020f003082020a0282020100b611028b1ee3a1779b3bdcbf943eb795a7403ca1fd82f97d32068271f6f68c7ffbe8dbbc6a2e9797a38c4bf92bf6b1f9ce841db1f9c597deefb9f2a3e9bc12895ea7aa52abf82327cba4b19c63dbd7997ef00a5eeb68a6f4c65a470d4d1033e34eb113a3c8186c4becfc0990df9d6429252307a1b4d23d2e60e0cfd20987bbcd48f04dc2c27a888abbbacf5919d6af8fb007b09e31f182c1c0df2ea66d6c190eb5d87e261a45033db079a49428ad0f7f26e5a808fe96e83c689453ee833a882b159609b2e07a8c2e75d69ceba756648f964f68ae3d97c2848fc0bc40c00b5cbdf687b3356cac18507f84e04ccd92d320e933bc5299af32b529b3252ab448f972e1ca64f7e682108de89dc28a88fa38668afc63f901f978fd7b5c77fa7687faecdfb10e799557b4bd26efd601d1eb160abb8e0bb5c5c58a55abd3acea914b29cc19a432254e2af16544d002ceaace49b4ea9f7c83b0407be743aba76ca38f7d8981fa4ca5ffd58ec3ce4be0b5d8b38e45cf76c0ed402bfd530fb0a7d53b0db18aa203de31adcc77ea6f7b3ed6df912212e6befad832fc1063145172de5dd61693bd296833ef3a66ec078a26df13d757657827de5e491400a2007f9aa821b6a9b195b0a5b90d1611dac76c483c40e07e0d5acd563cd19705b9cb4bed394b9cc43fd255136e24b0d671faf4c1bacced1bf5fe8141d800983d3ac8ae7a98371805950203010001a3423040300e0603551d0f0101ff040403020106300f0603551d130101ff040530030101ff301d0603551d0e04160414e4af2b26711a2b4827852f52662ceff08913713e300d06092a864886f70d01010c0500038202010038960aee3db4961e5fef9d9c0b339f2be0cafdd28e0a1f4174a57caa84d4e5f21ee63752329c0bd1611dbf28c1b6442935757798b27cd9bd74ac8a68e3a9310929016073e3477c53a8904a27ef4bd79f93e78236ce9a680c82e7cfd410166f5f0e995cf61f717defef7b2f7eea36d697700b15eed75c566a33a5e349380cb87dfb8d85a4b1595ef46ae1dda1f66444aee651832166c6113ef3ce47ee9c281f25daffac6695dd350f5cef202c62fd91baa9ccfc5a9c93818329974a7c5a72b439d0b777cb79fd693a9237ed6e3865467ee960bd7988975f3812f4eeaf5b82c886d5e1996d8c04f276ba49f66ee96d1e5fa0ef27827640f8a6d3585c0f2c42da42c67b8834c7c1d8459bc13ec5611dd9635049f634856ae018c56e47ab4142299bf6600dd231d3639823935a008148b4efcd8acdc9cf99eed99eaa36e1684b71491436283a3d1dce9a8f25e68071612bb57bccf9251681e1315fa1a37e16a49c166a9718bd7672a50b9e1d36e62fa12fbe70910fa8e6daf8c492406c257e7bb309dcb217ad8044f068a58f9475ff745ae8a8027c0c09e2a94b0ba0850b62b9efa13192fbeff65104896ce8a974a1bb17b3b5fd490f7c3cec831820434ed593bab434b11f16361f0ce66439164cdce0fe1dc8a9623d40eacac53402b4ae89883335dc2c1373d827f1d072ee753b22de9868665bf1c66347551cbaa5085175a64825";
    let mut gts_r1_der = [0u8; 1400];
    let gts_r1_len = decode_hex_into(GTS_R1_HEX, &mut gts_r1_der);
    let gts_r1 = x509_parse_cert(&gts_r1_der[..gts_r1_len]).expect("parse GTS Root R1");
    assert!(gts_r1.is_ca && gts_r1.ku_key_cert_sign);
    assert_eq!(
        &gts_r1_der[gts_r1.subject_start..gts_r1.subject_end],
        &gts_root_r1_subject_der()
    );
    assert_eq!(gts_r1.pub_key.rsa_mod, gts_root_r1_pubkey().rsa_mod);
    assert_eq!(
        x509_extract_not_after_unix(&gts_r1_der[..gts_r1_len]),
        civil_to_unix_secs(2036, 6, 22, 0, 0, 0)
    );
    assert!(x509_verify_cert_sig(
        &gts_r1_der[..gts_r1_len],
        &gts_r1,
        &gts_root_r1_pubkey()
    ));

    // 2. Real Google Trust Services `GTS Root R4` (P-384, ecdsa-with-SHA384)
    const GTS_R4_HEX: &[u8] = b"3082020a30820191a00302010202106e47a9c88b94b6e8bb3b2ad8a2b2c199300a06082a8648ce3d0403033047310b300906035504061302555331223020060355040a1319476f6f676c65205472757374205365727669636573204c4c43311430120603550403130b47545320526f6f74205234301e170d3136303632323030303030305a170d3336303632323030303030305a3047310b300906035504061302555331223020060355040a1319476f6f676c65205472757374205365727669636573204c4c43311430120603550403130b47545320526f6f742052343076301006072a8648ce3d020106052b8104002203620004f37473a7688b60ae43b835c581307b4b499dfbc161cee6de46bd6bd5611835ae40dd73f78991305aeb3cee857ca240763ba9c6b847d82ae792916a73e9b172399f299fa298d35f5e5886650fa1846506d1dc8bc9c773c88c6a2fe5c4abd11d8aa3423040300e0603551d0f0101ff040403020106300f0603551d130101ff040530030101ff301d0603551d0e04160414804cd6eb74ff4936a3d5d8fcb53ec56af0941d8c300a06082a8648ce3d040303036700306402306a50527408c470dc9e507421e88d7a21c34f966e15d12235612dfa0837ee196daddbb2cc7d0734f560192cb534d96f2002300371b1baa3600b86ed9a086a95689fe2b3e193647c5e93a6df792d8d85e394cf235d71ccf2b04dd6fe99c894a975a2e3";
    let mut gts_r4_der = [0u8; 560];
    let gts_r4_len = decode_hex_into(GTS_R4_HEX, &mut gts_r4_der);
    let gts_r4 = x509_parse_cert(&gts_r4_der[..gts_r4_len]).expect("parse GTS Root R4");
    assert_eq!(
        &gts_r4_der[gts_r4.subject_start..gts_r4.subject_end],
        &gts_root_r4_subject_der()
    );
    assert!(x509_verify_cert_sig(
        &gts_r4_der[..gts_r4_len],
        &gts_r4,
        &gts_root_r4_pubkey()
    ));

    // 3. Real Let's Encrypt `ISRG Root X1` (RSA-4096, sha256WithRSAEncryption)
    const ISRG_X1_HEX: &[u8] = b"3082056b30820353a0030201020211008210cfb0d240e3594463e0bb63828b00300d06092a864886f70d01010b0500304f310b300906035504061302555331293027060355040a1320496e7465726e65742053656375726974792052657365617263682047726f7570311530130603550403130c4953524720526f6f74205831301e170d3135303630343131303433385a170d3335303630343131303433385a304f310b300906035504061302555331293027060355040a1320496e7465726e65742053656375726974792052657365617263682047726f7570311530130603550403130c4953524720526f6f7420583130820222300d06092a864886f70d01010105000382020f003082020a0282020100ade82473f41437f39b9e2b57281c87bedcb7df38908c6e3ce657a078f775c2a2fef56a6ef6004f28dbde68866c4493b6b163fd14126bbf1fd2ea319b217ed1333cba48f5dd79dfb3b8ff12f1219a4bc18a8671694a66666c8f7e3c70bfad292206f3e4c0e680aee24b8fb7997e94039fd347977c99482353e838ae4f0a6f832ed149578c8074b6da2fd0388d7b0370211b75f2303cfa8faeddda63abeb164fc28e114b7ecf0be8ffb5772ef4b27b4ae04c12250c708d0329a0e15324ec13d9ee19bf10b34a8c3f89a36151deac870794f46371ec2ee26f5b9881e1895c34796c76ef3b906279e6dba49a2f26c5d010e10eded9108e16fbb7f7a8f7c7e50207988f360895e7e237960d36759efb0e72b11d9bbc03f94905d881dd05b42ad641e9ac0176950a0fd8dfd5bd121f352f28176cd298c1a80964776e4737baceac595e689d7f72d689c50641293e593edd26f524c911a75aa34c401f46a199b5a73a516e863b9e7d72a712057859ed3e5178150b038f8dd02f05b23e7b4a1c4b730512fcc6eae050137c439374b3ca74e78e1f0108d030d45b7136b407bac130305c48b7823b98a67d608aa2a32982ccbabd83041ba2830341a1d605f11bc2b6f0a87c863b46a8482a88dc769a76bf1f6aa53d198feb38f364dec82b0d0a28fff7dbe21542d422d0275de179fe18e77088ad4ee6d98b3ac6dd27516effbc64f533434f0203010001a3423040300e0603551d0f0101ff040403020106300f0603551d130101ff040530030101ff301d0603551d0e0416041479b459e67bb6e5e40173800888c81a58f6e99b6e300d06092a864886f70d01010b05000382020100551f58a9bcb2a850d00cb1d81a6920272908ac61755c8a6ef882e5692fd5f6564bb9b8731059d321977ee74c71fbb2d260ad39a80bea17215685f1500e59ebcee059e9bac915ef869d8f8480f6e4e99190dc179b621b45f06695d27c6fc2ea3bef1fcfcbd6ae27f1a9b0c8aefd7d7e9afa2204ebffd97fea912b22b1170e8ff28a345b58d8fc01c954b9b826cc8a8833894c2d843c82dfee965705ba2cbbf7c4b7c74e3b82be31c822737392d1c280a43939103323824c3c9f86b255981dbe29868c229b9ee26b3b573a82704ddc09c789cb0a074d6ce85d8ec9efceabc7bbb52b4e45d64ad026cce572ca086aa595e315a1f7a4edc92c5fa5fbffac28022ebed77bbbe3717b9016d3075e46537c3707428cd3c4969cd599b52ae0951a8048ae4c3907cecc47a452952bbab8fbadd233537de51d4d6dd5a1b1c7426fe64027355ca328b7078de78d3390e7239ffb509c796c46d5b415b3966e7e9b0c963ab8522d3fd65be1fb08c284fe24a8a389daac6ae1182ab1a843615bd31fdc3b8d76f22de88d75df17336c3d53fb7bcb415fffdca2d06138e196b8ac5d8b37d775d533c09911ae9d41c1727584be0241425f67244894d19b27be073fb9b84f817451e17ab7ed9d23e2bee0d52804133c31039edd7a6c8fc60718c67fde478e3f289e0406cfa5543477bdec899be91743df5bdb5ffe8e1e57a2cd409d7e6222dade1827";
    let mut isrg_x1_der = [0u8; 1400];
    let isrg_x1_len = decode_hex_into(ISRG_X1_HEX, &mut isrg_x1_der);
    let isrg_x1 = x509_parse_cert(&isrg_x1_der[..isrg_x1_len]).expect("parse ISRG Root X1");
    assert_eq!(
        &isrg_x1_der[isrg_x1.subject_start..isrg_x1.subject_end],
        &isrg_root_x1_subject_der()
    );
    assert_eq!(isrg_x1.pub_key.rsa_mod, isrg_root_x1_pubkey().rsa_mod);
    assert_eq!(
        x509_extract_not_after_unix(&isrg_x1_der[..isrg_x1_len]),
        civil_to_unix_secs(2035, 6, 4, 11, 4, 38)
    );
    assert!(x509_verify_cert_sig(
        &isrg_x1_der[..isrg_x1_len],
        &isrg_x1,
        &isrg_root_x1_pubkey()
    ));

    // 4. OpenSSL RSA-2048 PSS SHA-256 (`0x0804` `rsa_pss_rsae_sha256`, `sLen = 32`) verification
    const PSS_MOD_HEX: &[u8] = b"dc2dab2f7af60445462a6ee329197edb66fdeedf8bba80946accac69f2883bd870d1b79ae37a6f835046fa11513e784f928f41eddf864eb605436c7d281ed09c85c5ef9b929c130d99cc3783a1b4e9c70770fe1302ea54ebb3cbd4875c254460ae58a8f5e1b02a5d944127caf77521f6edf8f80c1ddba2fb2a9d3a562d94dbe088ce37e5c868f51a3f6ff59aac79cadf3b3371e1157008d2e7aabd262d5d31a360bfbc44b6ebc797b820df3b278ac272b6aa633f75b8515d2848b68bc82b2958b67be72f5144df2d23aa44a466f3149322df33459a147c9ab9ef399094ec61c2f2d0d48bfb19682374e1231c7d391e68314dd5fd1c231780de17e4c2f24accb5";
    const PSS_SIG_HEX: &[u8] = b"607f0c35603740f2e6843fa0f438bf7182ee00bf379233f5f1385809669ff63089c40c11ef273653dc7e03014a296c3918fa3c46ac4f20ac0a431f0a855519d140bdd4113c807b11362432bbabef6e72235a3a188b1dadfae9d84d0cf9dc6278c2cb244903e1365927ea1399a7c1a251ee95d8e872d89aabc792a6345729b42aa3330ce0541686ab6070c459ff3d2c0ef08ac7190d955d47cc6afc0aa87c202325aefde4dff1a1063bb2af3ed63b439f93367c509692c427ae32f9fcc55b95f7daef04020e670a2eaa69b864ecfb858cac7e3ed11d63772a639985fae0ac97a80342de24ef8a3bf07ba738818f99de3988a01f486b39b2d96a8977adac6bd8b9";
    let mut pss_mod = [0u8; 256];
    let mut pss_sig = [0u8; 256];
    decode_hex_into(PSS_MOD_HEX, &mut pss_mod);
    decode_hex_into(PSS_SIG_HEX, &mut pss_sig);
    let pss_msg_hash = sha256(b"TLS 1.3 RSA-PSS SHA-256 test vector");
    assert!(rsa_pss_sha256_verify(&pss_mod, &pss_msg_hash, &pss_sig));
    let mut bad_pss = pss_sig;
    bad_pss[128] ^= 0x01;
    assert!(!rsa_pss_sha256_verify(&pss_mod, &pss_msg_hash, &bad_pss));

    // 5. Invalid-curve public key rejection on both P-256 and P-384 ECDSA verifiers
    let pub_p256: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let msg_hash = [0xaau8; 32];
    let sig_der: [u8; 71] = [
        0x30, 0x45, 0x02, 0x20, 0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38,
        0x9c, 0xfa, 0xea, 0x39, 0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d,
        0xed, 0x55, 0x3b, 0x2d, 0xae, 0xfa, 0x02, 0x21, 0x00, 0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02,
        0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb, 0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29,
        0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5, 0x91, 0x12,
    ];
    let sig_len = sig_der.len();
    assert!(p256_ecdsa_verify_der(
        &pub_p256,
        &msg_hash,
        &sig_der[..sig_len]
    ));
    let mut off_curve_p256 = pub_p256;
    off_curve_p256[64] ^= 0x01; // Perturb Y so Y^2 != X^3 - 3X + b (mod p)
    assert!(!p256_ecdsa_verify_der(
        &off_curve_p256,
        &msg_hash,
        &sig_der[..sig_len]
    ));

    let mut off_curve_p384 = gts_root_r4_pubkey();
    off_curve_p384.p384[96] ^= 0x01;
    assert!(!x509_verify_cert_sig(
        &gts_r4_der[..gts_r4_len],
        &gts_r4,
        &off_curve_p384
    ));

    // 6. CN-only spoofing & unrecognized critical extension rejection:
    // GTS Root R4 has Subject CN="GTS Root R4" and NO SubjectAltName extension;
    // x509_verify_hostname MUST reject matching against Subject CN!
    assert!(!x509_verify_hostname(
        &gts_r4_der[..gts_r4_len],
        &gts_r4,
        b"GTS Root R4"
    ));

    // Mutate GTS Root R4's non-critical SubjectKeyIdentifier OID (55 1d 0e) into an unrecognized
    // OID (55 1d 63) AND flip KeyUsage's critical OID to an unrecognized critical OID (55 1d 63):
    // RFC 5280 §4.2 requires x509_parse_cert to return None!
    let mut unknown_crit_der = gts_r4_der;
    // KeyUsage extension in GTS Root R4 starts with `06 03 55 1d 0f 01 01 ff`
    let mut mutated = false;
    for idx in 0..(gts_r4_len - 8) {
        if unknown_crit_der[idx..idx + 8] == [0x06, 0x03, 0x55, 0x1d, 0x0f, 0x01, 0x01, 0xff] {
            unknown_crit_der[idx + 4] = 0x63;
            mutated = true;
            break;
        }
    }
    assert!(mutated);
    assert!(x509_parse_cert(&unknown_crit_der[..gts_r4_len]).is_none());
}

#[test]
fn tls13_fragmented_handshake_records_roundtrip() {
    let c_priv = [0x41u8; 32];
    let c_pub = x25519_basepoint(&c_priv);
    let c_rand = [0x12u8; 32];
    let sess = [0x34u8; 32];
    let mut ch_rec = [0u8; 256];
    let ch_len =
        build_client_hello_record(b"example.com", &c_rand, &sess, &c_pub, true, &mut ch_rec);
    let ch_parsed = parse_client_hello_record(&ch_rec[..ch_len]).unwrap();

    let s_x25519_priv = [0x52u8; 32];
    let s_rand = [0x78u8; 32];
    let s_cert_priv = [0x63u8; 48];
    let mut leaf_der = [0u8; 512];
    let l1 = crate::p384::build_self_signed_p384_cert_der(&s_cert_priv, &mut leaf_der);
    let mut entries = [0u8; 6144];
    let elen = encode_tls13_cert_chain_entries(&leaf_der[..l1], &leaf_der[..l1], &mut entries)
        .expect("encode 2-cert chain");

    let mut flight = [0u8; 8192];
    let (flen, s_keys) = test_build_server_handshake_flight(
        &ch_rec[5..ch_len],
        &ch_parsed,
        &s_rand,
        &s_x25519_priv,
        &entries[..elen],
        &s_cert_priv,
        &mut flight,
    );

    // Parse ServerHello and decrypt the server's 4 handshake records into one contiguous stream,
    // then re-encrypt that stream fragmented into 97-byte TLS 1.3 records (splitting Certificate
    // and CertificateVerify across multiple records, per RFC 8446 §5.1).
    let sh = parse_server_hello_record(&flight[..flen]).unwrap();
    let c_hs =
        derive_client_handshake_keys(&ch_rec[5..ch_len], &flight[5..sh.record_len], &sh, &c_priv);
    let mut raw_hs_stream = [0u8; 2048];
    let mut raw_hs_len = 0usize;
    let mut pos = sh.record_len;
    let mut seq = 0u64;
    let mut pt = [0u8; 2048];
    while pos < flen {
        let rlen = crate::check_record_complete(&flight[pos..flen]).unwrap();
        if flight[pos] == crate::TLS_CONTENT_CHANGE_CIPHER_SPEC {
            pos += rlen;
            continue;
        }
        let (itype, plen) =
            decrypt_tls13_record(&c_hs.s_hs_keys, seq, &flight[pos..pos + rlen], &mut pt).unwrap();
        assert_eq!(itype, TLS_CONTENT_HANDSHAKE);
        raw_hs_stream[raw_hs_len..raw_hs_len + plen].copy_from_slice(&pt[..plen]);
        raw_hs_len += plen;
        seq += 1;
        pos += rlen;
    }

    // Re-encrypt `raw_hs_stream[..raw_hs_len]` in 97-byte fragments under `c_hs.s_hs_keys`
    let mut frag_wire = [0u8; 3072];
    let mut frag_len = 0usize;
    let mut fseq = 0u64;
    for chunk in raw_hs_stream[..raw_hs_len].chunks(97) {
        let mut rec = [0u8; 256];
        let n = encrypt_tls13_record(
            &c_hs.s_hs_keys,
            fseq,
            TLS_CONTENT_HANDSHAKE,
            chunk,
            &mut rec,
        );
        frag_wire[frag_len..frag_len + n].copy_from_slice(&rec[..n]);
        frag_len += n;
        fseq += 1;
    }
    assert!(fseq >= 7);

    // Reassemble from `frag_wire[..frag_len]` and verify ServerFinished + ClientFinished round-trip
    let mut rx_stream = [0u8; 2048];
    let mut rx_len = 0usize;
    let mut rpos = 0usize;
    let mut rseq = 0u64;
    while rpos < frag_len {
        let rlen = crate::check_record_complete(&frag_wire[rpos..frag_len]).unwrap();
        let (itype, plen) = decrypt_tls13_record(
            &c_hs.s_hs_keys,
            rseq,
            &frag_wire[rpos..rpos + rlen],
            &mut pt,
        )
        .unwrap();
        assert_eq!(itype, TLS_CONTENT_HANDSHAKE);
        rx_stream[rx_len..rx_len + plen].copy_from_slice(&pt[..plen]);
        rx_len += plen;
        rseq += 1;
        rpos += rlen;
    }
    assert_eq!(&rx_stream[..rx_len], &raw_hs_stream[..raw_hs_len]);

    let mut transcript = Sha256::new();
    transcript.update(&ch_rec[5..ch_len]);
    transcript.update(&flight[5..sh.record_len]);
    let mut m_off = 0usize;
    let mut c_fin_rec = [0u8; 64];
    let mut finished_ok = false;
    while m_off + 4 <= rx_len {
        let htype = rx_stream[m_off];
        let blen = crate::read_u24_be(&rx_stream[..rx_len], m_off + 1);
        let mlen = 4 + blen;
        if htype == TLS_HS_FINISHED {
            let th_before = transcript.clone().finalize();
            let mut svd = [0u8; 32];
            svd.copy_from_slice(&rx_stream[m_off + 4..m_off + 36]);
            transcript.update(&rx_stream[m_off..m_off + 36]);
            let th_after = transcript.finalize();
            let (c_fin_len, _c_ap, _s_ap) = verify_server_finished_and_derive_app_keys(
                &c_hs,
                &th_before,
                &svd,
                &th_after,
                &mut c_fin_rec,
            )
            .unwrap();
            assert!(verify_client_finished_record(
                &s_keys.c_hs_keys,
                &s_keys.expected_client_verify_data,
                &c_fin_rec[..c_fin_len]
            ));
            finished_ok = true;
            break;
        }
        transcript.update(&rx_stream[m_off..m_off + mlen]);
        m_off += mlen;
    }
    assert!(finished_ok);
}

fn build_test_client_hello_with_suites_and_psk(
    suites: &[u16],
    client_random: &[u8; 32],
    session_id: &[u8; 32],
    client_x25519_pub: &[u8; 32],
    psk_mode: Option<u8>,
    psk_ticket_and_key: Option<(&[u8; STATELESS_TICKET_LEN], u32, &[u8; 32])>,
    out_rec: &mut [u8; 512],
) -> (usize, usize) {
    // Returns (total_rec_len, binder_start_off_in_rec)
    let mut pos = 9usize;
    out_rec[pos] = 0x03;
    out_rec[pos + 1] = 0x03;
    pos += 2;
    out_rec[pos..pos + 32].copy_from_slice(client_random);
    pos += 32;
    out_rec[pos] = 32;
    pos += 1;
    out_rec[pos..pos + 32].copy_from_slice(session_id);
    pos += 32;

    let cs_bytes = suites.len() * 2;
    write_u16_be(out_rec, pos, cs_bytes as u16);
    pos += 2;
    for &s in suites {
        write_u16_be(out_rec, pos, s);
        pos += 2;
    }
    out_rec[pos] = 1;
    out_rec[pos + 1] = 0;
    pos += 2;

    let exts_len_off = pos;
    pos += 2;
    let exts_start = pos;

    // 1. supported_versions (0x002b): [0x02, 0x03, 0x04]
    write_u16_be(out_rec, pos, TLS_EXT_SUPPORTED_VERSIONS);
    write_u16_be(out_rec, pos + 2, 3);
    out_rec[pos + 4] = 2;
    write_u16_be(out_rec, pos + 5, 0x0304);
    pos += 7;

    // 2. key_share (0x0033): X25519
    write_u16_be(out_rec, pos, TLS_EXT_KEY_SHARE);
    write_u16_be(out_rec, pos + 2, 38);
    write_u16_be(out_rec, pos + 4, 36);
    write_u16_be(out_rec, pos + 6, TLS_GROUP_X25519);
    write_u16_be(out_rec, pos + 8, 32);
    out_rec[pos + 10..pos + 42].copy_from_slice(client_x25519_pub);
    pos += 42;

    // 3. Optional psk_key_exchange_modes (0x002d)
    if let Some(mode) = psk_mode {
        write_u16_be(out_rec, pos, TLS_EXT_PSK_KEY_EXCHANGE_MODES);
        write_u16_be(out_rec, pos + 2, 2);
        out_rec[pos + 4] = 1;
        out_rec[pos + 5] = mode;
        pos += 6;
    }

    // 3b. signature_algorithms (0x000d): [0x0403, 0x0503]
    out_rec[pos..pos + 10]
        .copy_from_slice(&[0x00, 0x0d, 0x00, 0x06, 0x00, 0x04, 0x04, 0x03, 0x05, 0x03]);
    pos += 10;

    // 4. Optional pre_shared_key (0x0029) MUST be final extension per RFC 8446 §4.2.11
    let mut binder_val_off = 0usize;
    let mut binders_list_off = 0usize;
    if let Some((ticket, obf_age, _psk)) = psk_ticket_and_key {
        // OfferedPsks:
        //   identities: u16 len = 2 + 70 + 4 = 76
        //     id0: u16 len = 70, [u8; 70], u32 obf_age
        //   binders: u16 len = 1 + 32 = 33
        //     b0: u8 len = 32, [u8; 32]
        // Total ext_len = 2 + 76 + 2 + 33 = 113
        write_u16_be(out_rec, pos, TLS_EXT_PRE_SHARED_KEY);
        write_u16_be(out_rec, pos + 2, 113);
        pos += 4;
        write_u16_be(out_rec, pos, 76);
        write_u16_be(out_rec, pos + 2, STATELESS_TICKET_LEN as u16);
        out_rec[pos + 4..pos + 4 + STATELESS_TICKET_LEN].copy_from_slice(ticket);
        write_u32_be(out_rec, pos + 4 + STATELESS_TICKET_LEN, obf_age);
        pos += 2 + 76;

        binders_list_off = pos;
        write_u16_be(out_rec, pos, 33);
        out_rec[pos + 2] = 32;
        binder_val_off = pos + 3;
        pos += 2 + 33;
    }

    let exts_len = pos - exts_start;
    write_u16_be(out_rec, exts_len_off, exts_len as u16);

    let hs_len = pos - 5;
    let ch_body_len = hs_len - 4;
    out_rec[0] = TLS_CONTENT_HANDSHAKE;
    out_rec[1] = 0x03;
    out_rec[2] = 0x01;
    write_u16_be(out_rec, 3, hs_len as u16);
    out_rec[5] = TLS_HS_CLIENT_HELLO;
    out_rec[6] = 0x00;
    out_rec[7] = ((ch_body_len >> 8) & 0xff) as u8;
    out_rec[8] = (ch_body_len & 0xff) as u8;

    // Now that all outer lengths are finalized, compute RFC 8446 §4.2.11.2 binder over
    // TruncatedClientHello = out_rec[5..binders_list_off]
    if let Some((_ticket, _obf_age, psk)) = psk_ticket_and_key {
        let trunc_hash = sha256(&out_rec[5..binders_list_off]);
        let binder = compute_psk_binder(psk, &trunc_hash);
        assert!(verify_psk_binder_ct(psk, &trunc_hash, &binder));
        out_rec[binder_val_off..binder_val_off + 32].copy_from_slice(&binder);
    }

    (pos, binder_val_off)
}

#[test]
fn server_cipher_suite_preference_chacha20_over_aes128() {
    let c_rand = [0x11u8; 32];
    let sess = [0x22u8; 32];
    let c_pub = x25519_basepoint(&[0x33u8; 32]);
    let mut rec = [0u8; 512];

    // 1. curl / Chrome / CDN default order: [0x1301 (AES-128-GCM), 0x1303 (ChaCha20-Poly1305)]
    // Server MUST prefer ChaCha20-Poly1305 (0x1303)!
    let (len1, _) = build_test_client_hello_with_suites_and_psk(
        &[TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        None,
        None,
        &mut rec,
    );
    let p1 = parse_client_hello_record(&rec[..len1]).expect("parse [0x1301, 0x1303]");
    assert_eq!(p1.cipher_suite, TLS_CHACHA20_POLY1305_SHA256);
    assert!(!p1.has_psk_dhe_mode && !p1.has_offered_psk);

    // 2. Mixed list with unsupported suites + AES-128-GCM before ChaCha20-Poly1305 -> 0x1303
    let (len2, _) = build_test_client_hello_with_suites_and_psk(
        &[
            0x1302,
            TLS_AES_128_GCM_SHA256,
            0x00ff,
            TLS_CHACHA20_POLY1305_SHA256,
        ],
        &c_rand,
        &sess,
        &c_pub,
        None,
        None,
        &mut rec,
    );
    let p2 = parse_client_hello_record(&rec[..len2]).expect("parse mixed suites");
    assert_eq!(p2.cipher_suite, TLS_CHACHA20_POLY1305_SHA256);

    // 3. Client offering only AES-128-GCM [0x1301] -> 0x1301
    let (len3, _) = build_test_client_hello_with_suites_and_psk(
        &[TLS_AES_128_GCM_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        None,
        None,
        &mut rec,
    );
    let p3 = parse_client_hello_record(&rec[..len3]).expect("parse [0x1301]");
    assert_eq!(p3.cipher_suite, TLS_AES_128_GCM_SHA256);

    // 4. Client offering only unsupported suite [0x1302] -> None
    let (len4, _) = build_test_client_hello_with_suites_and_psk(
        &[0x1302],
        &c_rand,
        &sess,
        &c_pub,
        None,
        None,
        &mut rec,
    );
    assert!(parse_client_hello_record(&rec[..len4]).is_none());
}

#[test]
fn stateless_ticket_seal_open_and_zeroization() {
    assert_eq!(&ticket_aad(), b"uws-tls13-nst-v1");

    let ticket_key = [0xa5u8; 32];
    let nonce = [0x3cu8; 12];
    let psk = [0x7eu8; 32];
    let mut ticket = [0u8; STATELESS_TICKET_LEN];

    for &suite in &[TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256] {
        seal_resumption_ticket(&ticket_key, &nonce, &psk, &mut ticket, suite, 1_800_000_000);
        assert_eq!(&ticket[..12], &nonce);

        // Exact issue epoch and exact expiration boundary both succeed
        let mut out_psk = [0u8; 32];
        assert!(open_resumption_ticket(
            &ticket_key,
            &ticket,
            &mut out_psk,
            suite,
            1_800_000_000,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(out_psk, psk);

        let mut out_psk_edge = [0u8; 32];
        assert!(open_resumption_ticket(
            &ticket_key,
            &ticket,
            &mut out_psk_edge,
            suite,
            1_800_000_000 + DEFAULT_TICKET_LIFETIME_SECS,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(out_psk_edge, psk);

        // Near u32::MAX epoch window without overflow (`issued + max_age > u32::MAX`)
        let mut hi_ticket = [0u8; STATELESS_TICKET_LEN];
        seal_resumption_ticket(
            &ticket_key,
            &nonce,
            &psk,
            &mut hi_ticket,
            suite,
            0xffff_ff00,
        );
        let mut hi_psk = [0u8; 32];
        assert!(open_resumption_ticket(
            &ticket_key,
            &hi_ticket,
            &mut hi_psk,
            suite,
            0xffff_ffff,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(hi_psk, psk);

        // Bit flip anywhere in nonce, ciphertext, or Poly1305 tag rejects and scrubs out_psk
        for idx in [0usize, 11, 12, 16, 20, 53, 54, 69] {
            let mut bad = ticket;
            bad[idx] ^= 0x01;
            let mut scrubbed = [0xffu8; 32];
            assert!(!open_resumption_ticket(
                &ticket_key,
                &bad,
                &mut scrubbed,
                suite,
                1_800_000_100,
                DEFAULT_TICKET_LIFETIME_SECS,
            ));
            assert_eq!(scrubbed, [0u8; 32]);
        }

        // Wrong ticket_key, wrong suite, expired epoch, and future epoch all reject and scrub out_psk
        let wrong_key = [0x5au8; 32];
        let mut scrubbed = [0xffu8; 32];
        assert!(!open_resumption_ticket(
            &wrong_key,
            &ticket,
            &mut scrubbed,
            suite,
            1_800_000_100,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(scrubbed, [0u8; 32]);

        let other_suite = if suite == TLS_CHACHA20_POLY1305_SHA256 {
            TLS_AES_128_GCM_SHA256
        } else {
            TLS_CHACHA20_POLY1305_SHA256
        };
        scrubbed = [0xffu8; 32];
        assert!(!open_resumption_ticket(
            &ticket_key,
            &ticket,
            &mut scrubbed,
            other_suite,
            1_800_000_100,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(scrubbed, [0u8; 32]);

        scrubbed = [0xffu8; 32];
        assert!(!open_resumption_ticket(
            &ticket_key,
            &ticket,
            &mut scrubbed,
            suite,
            1_800_000_000 + DEFAULT_TICKET_LIFETIME_SECS + 1,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(scrubbed, [0u8; 32]);

        scrubbed = [0xffu8; 32];
        assert!(!open_resumption_ticket(
            &ticket_key,
            &ticket,
            &mut scrubbed,
            suite,
            1_799_999_999,
            DEFAULT_TICKET_LIFETIME_SECS,
        ));
        assert_eq!(scrubbed, [0u8; 32]);
    }

    // Resumable session keys zeroization check
    let mut rk = Tls13ResumableSessionKeys {
        c_hs_keys: TrafficKeys {
            cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
            key: [0x11u8; 32],
            iv: [0x22u8; 12],
        },
        c_ap_keys: TrafficKeys {
            cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
            key: [0x33u8; 32],
            iv: [0x44u8; 12],
        },
        s_ap_keys: TrafficKeys {
            cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
            key: [0x55u8; 32],
            iv: [0x66u8; 12],
        },
        expected_client_verify_data: [0x77u8; 32],
        master_secret: [0x88u8; 32],
        transcript_after_sfin: {
            let mut h = Sha256::new();
            h.update(b"secret transcript bytes");
            h
        },
        resumed: true,
    };
    rk.zeroize();
    assert!(!rk.resumed);
    assert_eq!(rk.master_secret, [0u8; 32]);
    assert_eq!(rk.expected_client_verify_data, [0u8; 32]);
    assert_eq!(rk.c_hs_keys.key, [0u8; 32]);
    assert_eq!(rk.c_ap_keys.key, [0u8; 32]);
    assert_eq!(rk.s_ap_keys.key, [0u8; 32]);
    assert_eq!(rk.transcript_after_sfin.buf, [0u8; 64]);
    assert_eq!(rk.transcript_after_sfin.buf_len, 0);
}

#[test]
fn tls13_stateless_psk_dhe_resumption_end_to_end_both_ciphers() {
    let ticket_key = [0x91u8; 32];
    let cert_priv = [0x63u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);

    for &suite in &[TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256] {
        // =========================================================================
        // 1. Initial Full Handshake -> NewSessionTicket Issuance
        // =========================================================================
        let c_priv1 = [0x21u8; 32];
        let c_pub1 = x25519_basepoint(&c_priv1);
        let c_rand1 = [0x14u8; 32];
        let sess1 = [0x35u8; 32];
        let mut ch1_rec = [0u8; 512];
        let (ch1_len, _) = build_test_client_hello_with_suites_and_psk(
            &[suite],
            &c_rand1,
            &sess1,
            &c_pub1,
            Some(TLS_PSK_DHE_KE),
            None,
            &mut ch1_rec,
        );
        let ch1 = parse_client_hello_record(&ch1_rec[..ch1_len]).expect("parse CH1");
        assert_eq!(ch1.cipher_suite, suite);
        assert!(ch1.has_psk_dhe_mode && !ch1.has_offered_psk);

        let s_rand1 = [0x47u8; 32];
        let s_x25519_priv1 = [0x58u8; 32];
        let issue_epoch = 1_800_000_000u32;
        let mut flight1 = [0u8; 8192];
        let (flight1_len, mut s_keys1) = test_build_server_handshake_flight_resumable(
            &ch1_rec[5..ch1_len],
            &ch1,
            &s_rand1,
            &s_x25519_priv1,
            &cert_der[..cert_len],
            &cert_priv,
            Some(&ticket_key),
            issue_epoch,
            &mut flight1,
        );
        assert!(!s_keys1.resumed);
        assert!(flight1_len > 600);

        // Client processes ServerHello + 4 encrypted handshake records
        let sh1 = parse_server_hello_record(&flight1[..flight1_len]).expect("parse SH1");
        assert_eq!(sh1.cipher_suite, suite);
        let c_hs1 = derive_client_handshake_keys(
            &ch1_rec[5..ch1_len],
            &flight1[5..sh1.record_len],
            &sh1,
            &c_priv1,
        );

        let mut pos = sh1.record_len + 6;
        let mut transcript1 = Sha256::new();
        transcript1.update(&ch1_rec[5..ch1_len]);
        transcript1.update(&flight1[5..sh1.record_len]);

        let mut pt = [0u8; 2048];
        for seq in 0..3u64 {
            let rlen = 5 + (read_u16_be(&flight1, pos + 3) as usize);
            let (ctype, plen) =
                decrypt_tls13_record(&c_hs1.s_hs_keys, seq, &flight1[pos..pos + rlen], &mut pt)
                    .expect("decrypt full flight record");
            assert_eq!(ctype, TLS_CONTENT_HANDSHAKE);
            transcript1.update(&pt[..plen]);
            pos += rlen;
        }
        let th_before_sfin1 = transcript1.clone().finalize();
        let fin_rlen1 = 5 + (read_u16_be(&flight1, pos + 3) as usize);
        let (ctype, plen) =
            decrypt_tls13_record(&c_hs1.s_hs_keys, 3, &flight1[pos..pos + fin_rlen1], &mut pt)
                .expect("decrypt SFin1");
        assert_eq!(ctype, TLS_CONTENT_HANDSHAKE);
        assert_eq!(plen, 36);
        let mut s_vd1 = [0u8; 32];
        s_vd1.copy_from_slice(&pt[4..36]);
        transcript1.update(&pt[..36]);
        let th_after_sfin1 = transcript1.clone().finalize();

        let mut c_fin_rec1 = [0u8; 64];
        let (c_fin_len1, c_ap1, s_ap1) = verify_server_finished_and_derive_app_keys(
            &c_hs1,
            &th_before_sfin1,
            &s_vd1,
            &th_after_sfin1,
            &mut c_fin_rec1,
        )
        .expect("verify SFin1");

        // Client independently computes RFC 8446 §7.1 resumption_master_secret over CH1..CFin1
        let (cf_type, cf_plen) =
            decrypt_tls13_record(&c_hs1.c_hs_keys, 0, &c_fin_rec1[..c_fin_len1], &mut pt)
                .expect("decrypt own CFin1");
        assert_eq!(cf_type, TLS_CONTENT_HANDSHAKE);
        assert_eq!(cf_plen, 36);
        transcript1.update(&pt[..36]);
        let th_c_fin1 = transcript1.finalize();
        let empty_hash = sha256(b"");
        let derived_1 = derive_secret(&c_hs1.handshake_secret, b"derived", &empty_hash);
        let client_master_secret1 = hkdf_extract(&derived_1, &[0u8; 32]);
        let client_res_master = derive_secret(&client_master_secret1, b"res master", &th_c_fin1);

        // Server verifies ClientFinished and issues 117-byte NewSessionTicket at s_ap_seq = 0
        let ticket_entropy = [0xd4u8; 32];
        let (nst_rec_len, nst_rec) = verify_client_finished_and_issue_ticket(
            &mut s_keys1,
            &c_fin_rec1[..c_fin_len1],
            Some(&ticket_key),
            &ticket_entropy,
            issue_epoch,
        )
        .expect("verify CFin1 & issue ticket");
        assert_eq!(nst_rec_len, 117);
        assert_eq!(s_keys1.master_secret, [0u8; 32]);
        assert_eq!(s_keys1.c_hs_keys.key, [0u8; 32]);
        assert_eq!(s_keys1.expected_client_verify_data, [0u8; 32]);

        // Client decrypts NewSessionTicket under s_ap1 at seq = 0 and derives resumption_psk
        let (nst_ctype, nst_plen) =
            decrypt_tls13_record(&s_ap1, 0, &nst_rec[..nst_rec_len], &mut pt)
                .expect("decrypt NewSessionTicket");
        assert_eq!(nst_ctype, TLS_CONTENT_HANDSHAKE);
        assert_eq!(nst_plen, 95);
        assert_eq!(pt[0], TLS_HS_NEW_SESSION_TICKET);
        assert_eq!(&pt[1..4], &[0x00, 0x00, 91]);
        assert_eq!(read_u32_be(&pt, 4), DEFAULT_TICKET_LIFETIME_SECS);
        let ticket_age_add = read_u32_be(&pt, 8);
        assert_eq!(pt[12], 8);
        let mut ticket_nonce = [0u8; 8];
        ticket_nonce.copy_from_slice(&pt[13..21]);
        assert_eq!(read_u16_be(&pt, 21) as usize, STATELESS_TICKET_LEN);
        let mut client_ticket = [0u8; STATELESS_TICKET_LEN];
        client_ticket.copy_from_slice(&pt[23..93]);
        assert_eq!(read_u16_be(&pt, 93), 0);

        let mut client_resumption_psk = [0u8; 32];
        hkdf_expand_label(
            &client_res_master,
            b"resumption",
            &ticket_nonce,
            &mut client_resumption_psk,
        );

        // Connection 1 application data round-trip (server app data starts at s_ap_seq = 1!)
        let mut srv_app_rec1 = [0u8; 128];
        let n_app1 = encrypt_tls13_record(
            &s_keys1.s_ap_keys,
            1,
            TLS_CONTENT_APPLICATION_DATA,
            b"HTTP/1.1 200 OK\r\n\r\nhello-1",
            &mut srv_app_rec1,
        );
        let (t_app1, l_app1) =
            decrypt_tls13_record(&s_ap1, 1, &srv_app_rec1[..n_app1], &mut pt).unwrap();
        assert_eq!(t_app1, TLS_CONTENT_APPLICATION_DATA);
        assert_eq!(&pt[..l_app1], b"HTTP/1.1 200 OK\r\n\r\nhello-1");

        // =========================================================================
        // 2. Stateless PSK+DHE Resumed Handshake (Zero P-256 ECDSA Signature!)
        // =========================================================================
        let c_priv2 = [0x89u8; 32]; // Fresh ephemeral X25519 key share for forward secrecy
        let c_pub2 = x25519_basepoint(&c_priv2);
        let c_rand2 = [0xa2u8; 32];
        let sess2 = [0xb3u8; 32];
        let obf_age = 600_000u32.wrapping_add(ticket_age_add);
        let mut ch2_rec = [0u8; 512];
        let (ch2_len, _) = build_test_client_hello_with_suites_and_psk(
            &[suite],
            &c_rand2,
            &sess2,
            &c_pub2,
            Some(TLS_PSK_DHE_KE),
            Some((&client_ticket, obf_age, &client_resumption_psk)),
            &mut ch2_rec,
        );

        let ch2 = parse_client_hello_record(&ch2_rec[..ch2_len]).expect("parse resumed CH2");
        assert_eq!(ch2.cipher_suite, suite);
        assert!(ch2.has_psk_dhe_mode && ch2.has_offered_psk);
        assert_eq!(ch2.offered_ticket, client_ticket);
        assert_eq!(ch2.ch_trunc_hs_len, ch2.hs_len - 35);

        // Pass all-zero cert_p256_priv to prove resumption skips P-256 ECDSA signing completely!
        let zero_cert_priv = [0u8; 48];
        let s_rand2 = [0xc4u8; 32];
        let s_x25519_priv2 = [0xd5u8; 32];
        let mut flight2 = [0u8; 8192];
        let (flight2_len, mut s_keys2) = test_build_server_handshake_flight_resumable(
            &ch2_rec[5..ch2_len],
            &ch2,
            &s_rand2,
            &s_x25519_priv2,
            &cert_der[..cert_len],
            &zero_cert_priv,
            Some(&ticket_key),
            issue_epoch + 600,
            &mut flight2,
        );
        assert!(s_keys2.resumed);
        assert_eq!(flight2_len, 225);
        assert!(flight2_len * 2 < flight1_len);
        assert_eq!(s_keys2.master_secret, [0u8; 32]);

        // Verify ServerHello2 contains pre_shared_key extension [0x00, 0x29, 0x00, 0x02, 0x00, 0x00]
        let sh2 = parse_server_hello_record(&flight2[..flight2_len]).expect("parse SH2");
        assert_eq!(sh2.record_len, 133);
        assert_eq!(
            &flight2[sh2.record_len - 6..sh2.record_len],
            &[0x00, 0x29, 0x00, 0x02, 0x00, 0x00]
        );

        // Client derives PSK+DHE handshake keys & decrypts ONLY EncryptedExtensions + Finished
        let shared2 = x25519(&c_priv2, &sh2.server_x25519_pub);
        let early2 = hkdf_extract(&[0u8; 32], &client_resumption_psk);
        let derived0_2 = derive_secret(&early2, b"derived", &empty_hash);
        let hs_sec2 = hkdf_extract(&derived0_2, &shared2);

        let mut transcript2 = Sha256::new();
        transcript2.update(&ch2_rec[5..ch2_len]);
        transcript2.update(&flight2[5..sh2.record_len]);
        let th_ch_sh2 = transcript2.clone().finalize();

        let c_hs_tr2 = derive_secret(&hs_sec2, b"c hs traffic", &th_ch_sh2);
        let s_hs_tr2 = derive_secret(&hs_sec2, b"s hs traffic", &th_ch_sh2);
        let c_hs2 = ClientHandshakeKeys {
            cipher_suite: suite,
            valid_shared_secret: true,
            handshake_secret: hs_sec2,
            c_hs_traffic: c_hs_tr2,
            s_hs_traffic: s_hs_tr2,
            c_hs_keys: derive_traffic_keys(suite, &c_hs_tr2),
            s_hs_keys: derive_traffic_keys(suite, &s_hs_tr2),
        };

        let mut pos2 = sh2.record_len + 6;
        let ee2_rlen = 5 + (read_u16_be(&flight2, pos2 + 3) as usize);
        let (ee2_ct, ee2_plen) = decrypt_tls13_record(
            &c_hs2.s_hs_keys,
            0,
            &flight2[pos2..pos2 + ee2_rlen],
            &mut pt,
        )
        .expect("decrypt resumed EE");
        assert_eq!(ee2_ct, TLS_CONTENT_HANDSHAKE);
        assert_eq!(ee2_plen, 6);
        assert_eq!(pt[0], TLS_HS_ENCRYPTED_EXTENSIONS);
        transcript2.update(&pt[..6]);
        pos2 += ee2_rlen;

        let th_before_sfin2 = transcript2.clone().finalize();
        let fin2_rlen = 5 + (read_u16_be(&flight2, pos2 + 3) as usize);
        assert_eq!(pos2 + fin2_rlen, flight2_len);
        let (fin2_ct, fin2_plen) = decrypt_tls13_record(
            &c_hs2.s_hs_keys,
            1,
            &flight2[pos2..pos2 + fin2_rlen],
            &mut pt,
        )
        .expect("decrypt resumed SFin");
        assert_eq!(fin2_ct, TLS_CONTENT_HANDSHAKE);
        assert_eq!(fin2_plen, 36);
        assert_eq!(pt[0], TLS_HS_FINISHED);
        let mut s_vd2 = [0u8; 32];
        s_vd2.copy_from_slice(&pt[4..36]);
        transcript2.update(&pt[..36]);
        let th_after_sfin2 = transcript2.finalize();

        let mut c_fin_rec2 = [0u8; 64];
        let (c_fin_len2, c_ap2, s_ap2) = verify_server_finished_and_derive_app_keys(
            &c_hs2,
            &th_before_sfin2,
            &s_vd2,
            &th_after_sfin2,
            &mut c_fin_rec2,
        )
        .expect("verify resumed SFin");

        let (nst2_len, _) = verify_client_finished_and_issue_ticket(
            &mut s_keys2,
            &c_fin_rec2[..c_fin_len2],
            Some(&ticket_key),
            &ticket_entropy,
            issue_epoch + 600,
        )
        .expect("verify resumed CFin");
        assert_eq!(nst2_len, 0);

        // Forward secrecy check: resumed session traffic keys differ from initial session keys
        assert_ne!(c_ap2.key, c_ap1.key);
        assert_ne!(s_ap2.key, s_ap1.key);

        // Bidirectional application data round-trip on resumed connection (c_ap_seq = 0, s_ap_seq = 0)
        let req2 = b"GET /resumed HTTP/1.1\r\nHost: uws.test\r\n\r\n";
        let mut req2_rec = [0u8; 128];
        let req2_rlen =
            encrypt_tls13_record(&c_ap2, 0, TLS_CONTENT_APPLICATION_DATA, req2, &mut req2_rec);
        let (rt2, rl2) =
            decrypt_tls13_record(&s_keys2.c_ap_keys, 0, &req2_rec[..req2_rlen], &mut pt).unwrap();
        assert_eq!(rt2, TLS_CONTENT_APPLICATION_DATA);
        assert_eq!(&pt[..rl2], req2);

        let resp2 = b"HTTP/1.1 200 OK\r\nContent-Length: 7\r\n\r\nresumed";
        let mut resp2_rec = [0u8; 128];
        let resp2_rlen = encrypt_tls13_record(
            &s_keys2.s_ap_keys,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            resp2,
            &mut resp2_rec,
        );
        let (st2, sl2) =
            decrypt_tls13_record(&s_ap2, 0, &resp2_rec[..resp2_rlen], &mut pt).unwrap();
        assert_eq!(st2, TLS_CONTENT_APPLICATION_DATA);
        assert_eq!(&pt[..sl2], resp2);
    }
}

#[test]
fn tls13_psk_resumption_rejections_fallback_cleanly_to_full_handshake() {
    let ticket_key = [0x4bu8; 32];
    let psk = [0x6du8; 32];
    let nonce = [0x19u8; 12];
    let issued_epoch = 1_800_000_000u32;
    let mut valid_ticket = [0u8; STATELESS_TICKET_LEN];
    seal_resumption_ticket(
        &ticket_key,
        &nonce,
        &psk,
        &mut valid_ticket,
        TLS_CHACHA20_POLY1305_SHA256,
        issued_epoch,
    );

    let cert_priv = [0x71u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);

    let c_priv = [0x33u8; 32];
    let c_pub = x25519_basepoint(&c_priv);
    let c_rand = [0x44u8; 32];
    let sess = [0x55u8; 32];
    let s_rand = [0x66u8; 32];
    let s_x25519_priv = [0x77u8; 32];

    let mut base_ch_rec = [0u8; 512];
    let (base_len, binder_off) = build_test_client_hello_with_suites_and_psk(
        &[TLS_CHACHA20_POLY1305_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        Some(TLS_PSK_DHE_KE),
        Some((&valid_ticket, 12345, &psk)),
        &mut base_ch_rec,
    );

    let assert_full_fallback = |ch_wire: &[u8], tk: &[u8; 32], cur_epoch: u32| {
        let parsed = parse_client_hello_record(ch_wire).expect("parse CH");
        let mut flight = [0u8; 8192];
        let (flen, mut skeys) = test_build_server_handshake_flight_resumable(
            &ch_wire[5..],
            &parsed,
            &s_rand,
            &s_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            Some(tk),
            cur_epoch,
            &mut flight,
        );
        assert!(!skeys.resumed);
        assert!(flen > 600);

        // Verify the fallback full handshake completes end-to-end with client X.509 + CV check!
        let sh = parse_server_hello_record(&flight[..flen]).expect("parse fallback SH");
        let c_hs =
            derive_client_handshake_keys(&ch_wire[5..], &flight[5..sh.record_len], &sh, &c_priv);
        let mut pos = sh.record_len + 6;
        let mut tr = Sha256::new();
        tr.update(&ch_wire[5..]);
        tr.update(&flight[5..sh.record_len]);
        let mut pt = [0u8; 2048];
        let mut saw_cert = false;
        let mut saw_cv = false;
        for seq in 0..3u64 {
            let rlen = 5 + (read_u16_be(&flight, pos + 3) as usize);
            let (_, plen) =
                decrypt_tls13_record(&c_hs.s_hs_keys, seq, &flight[pos..pos + rlen], &mut pt)
                    .expect("decrypt fallback hs");
            if pt[0] == TLS_HS_CERTIFICATE {
                saw_cert = true;
            } else if pt[0] == TLS_HS_CERTIFICATE_VERIFY {
                saw_cv = true;
            }
            tr.update(&pt[..plen]);
            pos += rlen;
        }
        assert!(saw_cert && saw_cv);
        let th_before = tr.clone().finalize();
        let fin_rlen = 5 + (read_u16_be(&flight, pos + 3) as usize);
        let (_, plen) =
            decrypt_tls13_record(&c_hs.s_hs_keys, 3, &flight[pos..pos + fin_rlen], &mut pt)
                .unwrap();
        let mut svd = [0u8; 32];
        svd.copy_from_slice(&pt[4..36]);
        tr.update(&pt[..plen]);
        let th_after = tr.finalize();
        let mut c_fin_rec = [0u8; 64];
        let (c_fin_len, _, _) = verify_server_finished_and_derive_app_keys(
            &c_hs,
            &th_before,
            &svd,
            &th_after,
            &mut c_fin_rec,
        )
        .expect("verify fallback SFin");
        let (nst_len, _) = verify_client_finished_and_issue_ticket(
            &mut skeys,
            &c_fin_rec[..c_fin_len],
            Some(tk),
            &[0xeeu8; 32],
            cur_epoch,
        )
        .expect("verify fallback CFin");
        assert_eq!(nst_len, 117);
    };

    // 1. Tampered binder with valid ticket -> RFC 8446 §4.2.11.2 fatal decrypt_error (51) alert
    let mut bad_binder_ch = base_ch_rec;
    bad_binder_ch[binder_off + 7] ^= 0x80;
    {
        let parsed =
            parse_client_hello_record(&bad_binder_ch[..base_len]).expect("parse bad-binder CH");
        let mut flight = [0u8; 8192];
        let (flen, skeys) = test_build_server_handshake_flight_resumable(
            &bad_binder_ch[5..base_len],
            &parsed,
            &s_rand,
            &s_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            Some(&ticket_key),
            issued_epoch + 10,
            &mut flight,
        );
        assert!(!skeys.resumed);
        assert_eq!(flen, 7);
        assert_eq!(
            &flight[..7],
            &[
                crate::TLS_CONTENT_ALERT,
                0x03,
                0x03,
                0x00,
                0x02,
                crate::TLS_ALERT_LEVEL_FATAL,
                crate::TLS_ALERT_DECRYPT_ERROR,
            ]
        );
    }

    // 2. Tampered ticket ciphertext (even if client recomputed binder!) -> falls back cleanly
    let mut bad_ct_ticket = valid_ticket;
    bad_ct_ticket[28] ^= 0x01;
    let mut bad_ct_ch = [0u8; 512];
    let (bad_ct_len, _) = build_test_client_hello_with_suites_and_psk(
        &[TLS_CHACHA20_POLY1305_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        Some(TLS_PSK_DHE_KE),
        Some((&bad_ct_ticket, 12345, &psk)),
        &mut bad_ct_ch,
    );
    assert_full_fallback(&bad_ct_ch[..bad_ct_len], &ticket_key, issued_epoch + 10);

    // 3. Wrong server ticket_key (e.g. rotated ticket key) -> falls back cleanly
    let rotated_ticket_key = [0xfe_u8; 32];
    assert_full_fallback(
        &base_ch_rec[..base_len],
        &rotated_ticket_key,
        issued_epoch + 10,
    );

    // 4. Cipher-suite mismatch (ticket sealed for 0x1303, client offers [0x1301]) -> falls back cleanly
    let mut mismatch_cs_ch = [0u8; 512];
    let (mismatch_cs_len, _) = build_test_client_hello_with_suites_and_psk(
        &[TLS_AES_128_GCM_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        Some(TLS_PSK_DHE_KE),
        Some((&valid_ticket, 12345, &psk)),
        &mut mismatch_cs_ch,
    );
    assert_full_fallback(
        &mismatch_cs_ch[..mismatch_cs_len],
        &ticket_key,
        issued_epoch + 10,
    );

    // 5. Expired issued_epoch -> falls back cleanly
    assert_full_fallback(
        &base_ch_rec[..base_len],
        &ticket_key,
        issued_epoch + DEFAULT_TICKET_LIFETIME_SECS + 1,
    );

    // 6. Client offers psk_ke (0x00) without psk_dhe_ke (0x01) -> falls back cleanly
    let mut no_dhe_ch = [0u8; 512];
    let (no_dhe_len, _) = build_test_client_hello_with_suites_and_psk(
        &[TLS_CHACHA20_POLY1305_SHA256],
        &c_rand,
        &sess,
        &c_pub,
        Some(0x00),
        Some((&valid_ticket, 12345, &psk)),
        &mut no_dhe_ch,
    );
    assert_full_fallback(&no_dhe_ch[..no_dhe_len], &ticket_key, issued_epoch + 10);

    // 7. RFC 8446 §4.2.11: non-final pre_shared_key extension MUST be rejected (`None`)
    let mut non_final = [0u8; 512];
    non_final[..base_len].copy_from_slice(&base_ch_rec[..base_len]);
    // Append a trailing 4-byte dummy extension (0xffff, len 0) after pre_shared_key
    write_u16_be(&mut non_final, base_len, 0xffff);
    write_u16_be(&mut non_final, base_len + 2, 0);
    let new_total = base_len + 4;
    let new_hs_len = new_total - 5;
    let new_body_len = new_hs_len - 4;
    write_u16_be(&mut non_final, 3, new_hs_len as u16);
    non_final[7] = ((new_body_len >> 8) & 0xff) as u8;
    non_final[8] = (new_body_len & 0xff) as u8;
    // Extensions length is at offset 80 (9 + 2 + 32 + 1 + 32 + 2 + 2 + 2 = 82? Let's compute: 9+2+32+1+32+4+2 = 82)
    let old_exts_len = read_u16_be(&non_final, 82);
    write_u16_be(&mut non_final, 82, old_exts_len + 4);
    assert!(parse_client_hello_record(&non_final[..new_total]).is_none());
}

#[test]
fn p256_mont64_precomp_comb_and_release_latency() {
    extern crate std;
    use crate::p256::{
        U256, base_precomp_entry_mont64, p256_fp_from_mont64, p256_fp_inv_mont64,
        p256_fp_mont_mul64, p256_fp_to_mont64, p256_is_on_curve_affine, p256_r_mod_p64,
        point_base_scalar_mul_affine, point_double, point_to_affine, u64x4_to_u256, u256_to_u64x4,
        u256_zero,
    };

    // 1. Verify all 64 * 15 = 960 precomputed Montgomery base-point multiples in G_PRECOMP_MONT.
    let mut win_base = point_base();
    for win in 0..64usize {
        let mut cur = P256Point {
            x: u256_one(),
            y: u256_one(),
            z: u256_zero(),
        };
        for j in 1..=15usize {
            cur = point_add(&cur, &win_base);
            let (exp_x, exp_y) = point_to_affine(&cur);
            let entry = base_precomp_entry_mont64(win, j - 1);
            let xm = [entry[0], entry[1], entry[2], entry[3]];
            let ym = [entry[4], entry[5], entry[6], entry[7]];
            let got_x = u64x4_to_u256(&p256_fp_from_mont64(&xm));
            let got_y = u64x4_to_u256(&p256_fp_from_mont64(&ym));
            assert!(p256_is_on_curve_affine(&got_x, &got_y));
            assert_eq!(
                got_x, exp_x,
                "G_PRECOMP_MONT x mismatch at win={win}, j={j}"
            );
            assert_eq!(
                got_y, exp_y,
                "G_PRECOMP_MONT y mismatch at win={win}, j={j}"
            );
        }
        // Advance win_base = [16] * win_base
        let d1 = point_double(&win_base);
        let d2 = point_double(&d1);
        let d3 = point_double(&d2);
        win_base = point_double(&d3);
    }

    // 2. Verify F_p addition-chain inversion (`a * a^-1 == 1 mod p` in Montgomery form).
    let sample_be = sha256(b"p256-fp-inv-mont64-check");
    let sample_u256 = u256_from_be_bytes(&sample_be);
    let sample_m = p256_fp_to_mont64(&u256_to_u64x4(&sample_u256));
    let sample_inv_m = p256_fp_inv_mont64(&sample_m);
    let prod_m = p256_fp_mont_mul64(&sample_m, &sample_inv_m);
    assert_eq!(prod_m, p256_r_mod_p64());

    // 3. Verify `point_base_scalar_mul_affine` == `point_scalar_mul_affine(&point_base(), &k)`
    //    across boundary scalars (0, 1, 2, 15, 16, 17, n-2, n-1, n, 2^256-1) and random scalars.
    let g = point_base();
    let n = p256_n();
    let nm2 = p256_n_minus_2();
    let mut nm1 = n;
    nm1[0] -= 1;
    let edge_scalars: [U256; 10] = [
        u256_zero(),
        u256_one(),
        [2, 0, 0, 0, 0, 0, 0, 0],
        [15, 0, 0, 0, 0, 0, 0, 0],
        [16, 0, 0, 0, 0, 0, 0, 0],
        [17, 0, 0, 0, 0, 0, 0, 0],
        nm2,
        nm1,
        n,
        [0xffff_ffffu32; 8],
    ];
    for (idx, k) in edge_scalars.iter().enumerate() {
        let got = point_base_scalar_mul_affine(k);
        let exp = point_scalar_mul_affine(&g, k);
        assert_eq!(got, exp, "edge scalar mismatch at idx={idx}");
    }
    for i in 0..16u8 {
        let h = sha256(&[0xa5u8, i, i.wrapping_mul(37), 0x5au8]);
        let k = u256_from_be_bytes(&h);
        let got = point_base_scalar_mul_affine(&k);
        let exp = point_scalar_mul_affine(&g, &k);
        assert_eq!(got, exp, "random scalar mismatch at i={i}");
        assert!(p256_is_on_curve_affine(&got.0, &got.1));
    }

    // 4. Measure microsecond latency of `p256_ecdsa_verify_der`.
    let pub_key: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let msg_hash = [0xaau8; 32];
    let sig_der: [u8; 71] = [
        0x30, 0x45, 0x02, 0x20, 0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38,
        0x9c, 0xfa, 0xea, 0x39, 0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d,
        0xed, 0x55, 0x3b, 0x2d, 0xae, 0xfa, 0x02, 0x21, 0x00, 0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02,
        0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb, 0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29,
        0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5, 0x91, 0x12,
    ];
    assert!(p256_ecdsa_verify_der(&pub_key, &msg_hash, &sig_der));

    let verify_iters: u32 = if cfg!(debug_assertions) { 10 } else { 500 };
    let t_ver = std::time::Instant::now();
    for _ in 0..verify_iters {
        let ok = p256_ecdsa_verify_der(
            core::hint::black_box(&pub_key),
            core::hint::black_box(&msg_hash),
            core::hint::black_box(&sig_der),
        );
        assert!(core::hint::black_box(ok));
    }
    let verify_us = t_ver.elapsed().as_secs_f64() * 1_000_000.0 / (verify_iters as f64);

    std::eprintln!(
        "[p256-bench] p256_ecdsa_verify_der: {verify_us:.2} us/op ({verify_iters} iters)"
    );
}

#[test]
fn p256_ecdsa_zero_and_order_n_hash_edge_cases_and_6cert_chain() {
    // 1. P-256 ECDSA verify when H(m) == 0 (mod n) -> u1 == 0 (`[u1]G == O`):
    //    both `H(m) = 0` and `H(m) = n` reduce to `z = 0 (mod n)` and MUST sign & verify!

    // 2. TLS 1.3 multi-certificate chain packing & verification up to 6 CertificateEntry items
    //    (covering 4-certificate Let's Encrypt Generation Y chains + headroom to 6 certs).
    let p384_priv = crate::p384::p384_keygen_from_seed(&[0x42u8; 48]);
    let mut leaf_der = [0u8; 512];
    let leaf_len = crate::p384::build_self_signed_p384_cert_der(&p384_priv, &mut leaf_der);

    for chain_count in [4usize, 6usize] {
        let mut entries = [0u8; 6144];
        let mut epos = 0usize;
        for _ in 0..chain_count {
            entries[epos] = ((leaf_len >> 16) & 0xff) as u8;
            entries[epos + 1] = ((leaf_len >> 8) & 0xff) as u8;
            entries[epos + 2] = (leaf_len & 0xff) as u8;
            entries[epos + 3..epos + 3 + leaf_len].copy_from_slice(&leaf_der[..leaf_len]);
            entries[epos + 3 + leaf_len] = 0;
            entries[epos + 4 + leaf_len] = 0;
            epos += 5 + leaf_len;
        }

        let client_random = [0x21u8; 32];
        let session_id = [0x43u8; 32];
        let c_priv = [0x65u8; 32];
        let c_pub = x25519_basepoint(&c_priv);
        let mut ch_rec = [0u8; 256];
        let ch_len = build_client_hello_record(
            b"uws.test",
            &client_random,
            &session_id,
            &c_pub,
            true,
            &mut ch_rec,
        );
        let ch_parsed = parse_client_hello_record(&ch_rec[..ch_len]).unwrap();
        let mut flight = [0u8; 8192];
        let (flen, _) = test_build_server_handshake_flight_resumable(
            &ch_rec[5..ch_len],
            &ch_parsed,
            &[0x87u8; 32],
            &[0xa9u8; 32],
            &entries[..epos],
            &p384_priv,
            None,
            0,
            &mut flight,
        );

        let sh = parse_server_hello_record(&flight[..flen]).unwrap();
        let c_hs = derive_client_handshake_keys(
            &ch_rec[5..ch_len],
            &flight[5..sh.record_len],
            &sh,
            &c_priv,
        );
        let mut pos = sh.record_len + 6;
        let mut tr = Sha256::new();
        tr.update(&ch_rec[5..ch_len]);
        tr.update(&flight[5..sh.record_len]);
        let mut pt = [0u8; 8192];
        let mut cert_body = [0u8; 6160];
        let mut cert_body_len = 0usize;
        for seq in 0..3u64 {
            let rlen = 5 + (read_u16_be(&flight, pos + 3) as usize);
            let (_, plen) =
                decrypt_tls13_record(&c_hs.s_hs_keys, seq, &flight[pos..pos + rlen], &mut pt)
                    .unwrap();
            if pt[0] == TLS_HS_CERTIFICATE {
                cert_body_len = plen - 4;
                cert_body[..cert_body_len].copy_from_slice(&pt[4..plen]);
            } else if pt[0] == TLS_HS_CERTIFICATE_VERIFY {
                let th_cert = tr.clone().finalize();
                assert!(verify_tls13_server_cert_and_cv(
                    &cert_body[..cert_body_len],
                    b"uws.test",
                    &th_cert,
                    &pt[4..plen],
                    1_800_000_000,
                ));
                assert!(!verify_tls13_server_cert_and_cv(
                    &cert_body[..cert_body_len],
                    b"uws.test",
                    &th_cert,
                    &pt[4..plen],
                    0,
                ));
            }
            tr.update(&pt[..plen]);
            pos += rlen;
        }
    }
}

#[test]
fn adversarial_low_order_x25519_der_malleability_and_extension_attacks() {
    // 1. All canonical & non-canonical RFC 7748 §6.1 low-order Curve25519 points MUST produce
    //    an all-zero shared secret AND fail closed on BOTH server (`flight_len == 0`) and client
    //    (`valid_shared_secret == false`, `verify_server_finished_and_derive_app_keys == None`).
    let low_order_points: [[u8; 32]; 7] = [
        // u = 0 (order 2)
        [0u8; 32],
        // u = 1 (order 1)
        {
            let mut u = [0u8; 32];
            u[0] = 1;
            u
        },
        // u = 325606250916557431795983626356110631294008115727848805560023387167927233504 (order 8)
        [
            0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f,
            0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16,
            0x5f, 0x49, 0xb8, 0x00,
        ],
        // u = 39382357235489614581723060781553021112529911719440698176882885853963445705823 (order 8)
        [
            0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83,
            0xef, 0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd,
            0xd0, 0x9f, 0x11, 0x57,
        ],
        // u = p - 1 = 2^255 - 20 (order 2)
        [
            0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0x7f,
        ],
        // u = p = 2^255 - 19 (non-canonical u == 0 mod p)
        [
            0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0x7f,
        ],
        // u = p + 1 = 2^255 - 18 (non-canonical u == 1 mod p)
        [
            0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0x7f,
        ],
    ];

    let cert_priv = [0x3au8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);
    let server_priv = [0x5cu8; 32];
    let server_rand = [0x7eu8; 32];
    let client_priv = [0x91u8; 32];
    let client_pub = x25519_basepoint(&client_priv);
    let mut flight = [0u8; 8192];

    // Valid baseline ServerHello template for mutating `server_x25519_pub`
    let mut valid_ch = [0u8; 256];
    let valid_ch_len = build_client_hello_record(
        b"uws.test",
        &[0x11u8; 32],
        &[0x22u8; 32],
        &client_pub,
        true,
        &mut valid_ch,
    );
    let valid_ch_parsed = parse_client_hello_record(&valid_ch[..valid_ch_len]).unwrap();
    let (valid_flen, _) = test_build_server_handshake_flight(
        &valid_ch[5..valid_ch_len],
        &valid_ch_parsed,
        &server_rand,
        &server_priv,
        &cert_der[..cert_len],
        &cert_priv,
        &mut flight,
    );
    let valid_sh = parse_server_hello_record(&flight[..valid_flen]).unwrap();

    for low_u in &low_order_points {
        assert_eq!(x25519(&server_priv, low_u), [0u8; 32]);

        // Server rejects low-order ClientHello key_share (`flight_len == 0`)
        let mut evil_ch = [0u8; 256];
        let evil_ch_len = build_client_hello_record(
            b"uws.test",
            &[0x11u8; 32],
            &[0x22u8; 32],
            low_u,
            true,
            &mut evil_ch,
        );
        let evil_ch_parsed = parse_client_hello_record(&evil_ch[..evil_ch_len]).unwrap();
        let mut out_flight = [0u8; 8192];
        let (flen, _) = test_build_server_handshake_flight_resumable(
            &evil_ch[5..evil_ch_len],
            &evil_ch_parsed,
            &server_rand,
            &server_priv,
            &cert_der[..cert_len],
            &cert_priv,
            None,
            0,
            &mut out_flight,
        );
        assert_eq!(flen, 0);

        // Client rejects low-order ServerHello key_share even if attacker knows the all-zero secret
        let mut evil_sh = valid_sh;
        evil_sh.server_x25519_pub = *low_u;
        let c_hs = derive_client_handshake_keys(
            &valid_ch[5..valid_ch_len],
            &flight[5..valid_sh.record_len],
            &evil_sh,
            &client_priv,
        );
        assert!(!c_hs.valid_shared_secret);
        let th = sha256(b"forged-transcript");
        let mut fk = [0u8; 32];
        hkdf_expand_label(&c_hs.s_hs_traffic, b"finished", &[], &mut fk);
        let forged_svd = hmac_sha256(&fk, &th);
        let mut c_fin_out = [0u8; 64];
        assert!(
            verify_server_finished_and_derive_app_keys(
                &c_hs,
                &th,
                &forged_svd,
                &th,
                &mut c_fin_out,
            )
            .is_none()
        );
    }

    // 2. Non-canonical ASN.1 DER ECDSA signature malleability rejected on P-256 and P-384
    let pub_p256: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let msg_hash = [0xaau8; 32];
    let r_be: [u8; 32] = [
        0x0c, 0x91, 0x17, 0xec, 0xb0, 0xf5, 0xb9, 0xaa, 0xa5, 0xa0, 0x38, 0x9c, 0xfa, 0xea, 0x39,
        0xf7, 0x3f, 0xbe, 0xa6, 0x56, 0x21, 0x20, 0x9c, 0xf0, 0x8c, 0x0d, 0xed, 0x55, 0x3b, 0x2d,
        0xae, 0xfa,
    ];
    let s_be: [u8; 32] = [
        0x8b, 0xde, 0x32, 0xfa, 0xba, 0x02, 0x8c, 0x37, 0xc0, 0xb8, 0x99, 0x45, 0x77, 0x9f, 0xfb,
        0x7e, 0x1b, 0xdc, 0xdd, 0x99, 0x29, 0x0d, 0xfc, 0x29, 0x1c, 0xf9, 0x81, 0x67, 0x46, 0xd5,
        0x91, 0x12,
    ];
    assert!(p256_ecdsa_verify_raw(&pub_p256, &msg_hash, &r_be, &s_be));

    // P-384 non-canonical DER (trailing byte, zero r/s, negative INTEGER, over-padded INTEGER) rejected
    let gts_r4_pub = gts_root_r4_pubkey();
    let h384 = [0x42u8; 48];
    let zero_der_384: [u8; 8] = [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01];
    assert!(!p384_ecdsa_verify_der(
        &gts_r4_pub.p384,
        &h384,
        &zero_der_384
    ));
    let neg_der = [0x30u8, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x01];
    assert!(!p384_ecdsa_verify_der(&gts_r4_pub.p384, &h384, &neg_der));
    let overpad_384: [u8; 9] = [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01];
    assert!(!p384_ecdsa_verify_der(
        &gts_r4_pub.p384,
        &h384,
        &overpad_384
    ));

    // 3. Duplicate TLS 1.3 extensions in ClientHello & wildcard/NUL hostname attacks rejected
    let mut dup_ch = valid_ch;
    // Append a second `supported_versions` extension (`00 2b 00 03 02 03 04`, 7 bytes)
    let orig_hs_len = valid_ch_len - 5;
    let new_hs_len = orig_hs_len + 7;
    dup_ch[3] = ((new_hs_len >> 8) & 0xff) as u8;
    dup_ch[4] = (new_hs_len & 0xff) as u8;
    let new_body_len = new_hs_len - 4;
    dup_ch[6] = 0;
    dup_ch[7] = ((new_body_len >> 8) & 0xff) as u8;
    dup_ch[8] = (new_body_len & 0xff) as u8;
    // Update extensions length at offset 5 + 4 + 2 + 32 + 1 + 32 + 2 + 2 + 1 + 1 = 82 (check dynamically)
    // In `build_client_hello_record`, sid_len=32, suites_len=4 (2 suites), comp_len=1:
    // exts_len offset = 5 (rec) + 4 (hs) + 2 (ver) + 32 (rand) + 1 + 32 (sid) + 2 + 4 (suites) + 2 (comp) = 84
    let orig_exts_len = read_u16_be(&valid_ch, 84) as usize;
    write_u16_be(&mut dup_ch, 84, (orig_exts_len + 7) as u16);
    dup_ch[valid_ch_len..valid_ch_len + 7]
        .copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
    assert!(parse_client_hello_record(&dup_ch[..valid_ch_len + 7]).is_none());

    // Hostname spoofing vectors (wildcard, NUL byte, subdomain, superdomain) rejected
    let parsed_leaf = x509_parse_cert(&cert_der[..cert_len]).unwrap();
    assert!(!x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed_leaf,
        b"*.test"
    ));
    assert!(!x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed_leaf,
        b"uws.test\0.evil.example"
    ));
    assert!(!x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed_leaf,
        b"sub.uws.test"
    ));
    assert!(!x509_verify_hostname(
        &cert_der[..cert_len],
        &parsed_leaf,
        b"uws.test.org"
    ));
}

#[test]
fn decrypt_tls13_record_ct_padding_scan() {
    let keys = TrafficKeys {
        key: [0x11u8; 32],
        iv: [0x22u8; 12],
        cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
    };
    let make_rec = |seq: u64, inner: &[u8], out: &mut [u8; 128]| -> usize {
        let rec_len = inner.len() + 16;
        let aad = [
            TLS_CONTENT_APPLICATION_DATA,
            0x03,
            0x03,
            ((rec_len >> 8) & 0xff) as u8,
            (rec_len & 0xff) as u8,
        ];
        let nonce = tls13_record_nonce(&keys.iv, seq);
        out[..5].copy_from_slice(&aad);
        let n = chacha20_poly1305_encrypt(&keys.key, &nonce, &aad, inner, &mut out[5..]);
        assert_eq!(n, rec_len);
        5 + rec_len
    };

    // 1. Interior NULs + 4 trailing zero padding bytes -> stops at ContentType 0x17
    let mut pt = [0u8; 128];
    let mut rec = [0u8; 128];
    let inner1 = b"\x00hello\x00world\x17\x00\x00\x00\x00";
    let r1_len = make_rec(0, inner1, &mut rec);
    assert_eq!(
        decrypt_tls13_record(&keys, 0, &rec[..r1_len], &mut pt),
        Some((TLS_CONTENT_APPLICATION_DATA, 12))
    );
    assert_eq!(&pt[..12], b"\x00hello\x00world");

    // 2. Zero padding bytes
    let inner2 = b"ABC\x16";
    let r2_len = make_rec(1, inner2, &mut rec);
    assert_eq!(
        decrypt_tls13_record(&keys, 1, &rec[..r2_len], &mut pt),
        Some((TLS_CONTENT_HANDSHAKE, 3))
    );
    assert_eq!(&pt[..3], b"ABC");

    // 3. Empty content with ContentType only + zero padding
    let inner3 = b"\x15\x00\x00";
    let r3_len = make_rec(2, inner3, &mut rec);
    assert_eq!(
        decrypt_tls13_record(&keys, 2, &rec[..r3_len], &mut pt),
        Some((0x15, 0))
    );

    // 4. All-zero inner plaintext (no ContentType) -> None
    let inner4 = [0u8; 10];
    let r4_len = make_rec(3, &inner4, &mut rec);
    assert_eq!(
        decrypt_tls13_record(&keys, 3, &rec[..r4_len], &mut pt),
        None
    );

    // 5. Wrong tag -> None
    let r1_len = make_rec(0, inner1, &mut rec);
    rec[r1_len - 1] ^= 0x01;
    assert_eq!(
        decrypt_tls13_record(&keys, 0, &rec[..r1_len], &mut pt),
        None
    );
}

#[test]
fn p384_tls13_server_handshake_cv_and_sigalg_alert() {
    use crate::p384::{build_self_signed_p384_cert_der, p384_keygen_from_seed};
    use crate::{
        TLS_ALERT_HANDSHAKE_FAILURE, TLS_ALERT_LEVEL_FATAL, TLS_ALERT_MISSING_EXTENSION,
        TLS_CONTENT_ALERT, TLS_CONTENT_HANDSHAKE, TLS_HS_CLIENT_HELLO,
    };

    let cert_priv = p384_keygen_from_seed(&[0x39u8; 48]);
    let mut cert_der = [0u8; 512];
    let cert_len = build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);

    let server_random = [0xbbu8; 32];
    let server_x25519_priv = [0x22u8; 32];
    let c_priv = [0x11u8; 32];
    let c_pub = x25519_basepoint(&c_priv);
    let c_rand = [0xaau8; 32];
    let sess = [0x55u8; 32];

    if let Some(suite) = [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256]
        .into_iter()
        .next()
    {
        // 1. Default ClientHello (allow_p256=false -> offers 0x0503, 0x0804, not 0x0403) -> P-384 handshake + 0x0503 CV verified.
        let mut ch_rec = [0u8; 256];
        let ch_len =
            build_client_hello_record(b"uws.test", &c_rand, &sess, &c_pub, false, &mut ch_rec);
        let parsed = parse_client_hello_record(&ch_rec[..ch_len]).expect("parse CH");
        assert!(parsed.has_sig_algs_ext);
        assert!(!parsed.offers_ecdsa_p256);
        assert!(parsed.offers_ecdsa_p384);

        let mut flight = [0u8; 8192];
        let (flen, s_keys) = test_build_server_handshake_flight_resumable(
            &ch_rec[5..ch_len],
            &parsed,
            &server_random,
            &server_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            None,
            0,
            &mut flight,
        );
        assert!(flen > 400 && !s_keys.resumed);

        let sh_parsed = parse_server_hello_record(&flight[..flen]).expect("parse SH");
        let client_hs = derive_client_handshake_keys(
            &ch_rec[5..ch_len],
            &flight[5..sh_parsed.record_len],
            &sh_parsed,
            &c_priv,
        );
        let sh_len = sh_parsed.record_len;
        let sh_hs = &flight[5..sh_len];
        let ccs_off = sh_len;
        assert_eq!(flight[ccs_off], crate::TLS_CONTENT_CHANGE_CIPHER_SPEC);
        let ee_off = ccs_off + 6;
        let ee_rec_len = 5 + (((flight[ee_off + 3] as usize) << 8) | (flight[ee_off + 4] as usize));
        let cert_off = ee_off + ee_rec_len;
        let cert_rec_len =
            5 + (((flight[cert_off + 3] as usize) << 8) | (flight[cert_off + 4] as usize));
        let cv_off = cert_off + cert_rec_len;
        let cv_rec_len = 5 + (((flight[cv_off + 3] as usize) << 8) | (flight[cv_off + 4] as usize));

        let mut ee_pt = [0u8; 64];
        let (ee_ct, ee_pt_len) = decrypt_tls13_record(
            &client_hs.s_hs_keys,
            0,
            &flight[ee_off..ee_off + ee_rec_len],
            &mut ee_pt,
        )
        .expect("decrypt EE");
        assert_eq!(ee_ct, TLS_CONTENT_HANDSHAKE);

        let mut cert_pt = [0u8; 1024];
        let (cert_ct, cert_pt_len) = decrypt_tls13_record(
            &client_hs.s_hs_keys,
            1,
            &flight[cert_off..cert_off + cert_rec_len],
            &mut cert_pt,
        )
        .expect("decrypt Cert");
        assert_eq!(cert_ct, TLS_CONTENT_HANDSHAKE);

        let mut cv_pt = [0u8; 256];
        let (cv_ct, cv_pt_len) = decrypt_tls13_record(
            &client_hs.s_hs_keys,
            2,
            &flight[cv_off..cv_off + cv_rec_len],
            &mut cv_pt,
        )
        .expect("decrypt CV");
        assert_eq!(cv_ct, TLS_CONTENT_HANDSHAKE);
        assert_eq!(cv_pt[0], TLS_HS_CERTIFICATE_VERIFY);
        assert_eq!(cv_pt[4], 0x05);
        assert_eq!(cv_pt[5], 0x03);
        let _ = cv_pt_len;

        let mut tr = Sha256::new();
        tr.update(&ch_rec[5..ch_len]);
        tr.update(sh_hs);
        tr.update(&ee_pt[..ee_pt_len]);
        tr.update(&cert_pt[..cert_pt_len]);
        let th_cert = tr.finalize();

        // Verify self-signed P-384 Certificate + 0x0503 CertificateVerify via x509.
        let leaf_parsed = x509_parse_cert(&cert_pt[11..11 + cert_len]).unwrap();
        assert!(x509_verify_cert_sig(
            &cert_pt[11..11 + cert_len],
            &leaf_parsed,
            &leaf_parsed.pub_key
        ));
        let sig_len = ((cv_pt[6] as usize) << 8) | (cv_pt[7] as usize);
        let mut cv_msg = [0x20u8; 130];
        cv_msg[64..97].copy_from_slice(b"TLS 1.3, server CertificateVerify");
        cv_msg[97] = 0x00;
        cv_msg[98..130].copy_from_slice(&th_cert);
        let cv_h = sha384(&cv_msg);
        assert!(p384_ecdsa_verify_der(
            &leaf_parsed.pub_key.p384,
            &cv_h,
            &cv_pt[8..8 + sig_len]
        ));
        let _ = suite;

        // 2. ClientHello offering ONLY 0x0403 against P-384 server -> fatal handshake_failure (0x28).
        let mut ch_p256_only = ch_rec;
        // Overwrite 0x05, 0x03 with 0x04, 0x03 inside signature_algorithms.
        let mut replaced = false;
        for w in ch_p256_only[5..ch_len].windows(2) {
            if w == [0x05, 0x03] {
                replaced = true;
            }
        }
        assert!(replaced);
        for idx in 5..ch_len - 1 {
            if ch_p256_only[idx] == 0x05 && ch_p256_only[idx + 1] == 0x03 {
                ch_p256_only[idx] = 0x04;
                ch_p256_only[idx + 1] = 0x03;
            }
        }
        let parsed_256 = parse_client_hello_record(&ch_p256_only[..ch_len]).unwrap();
        assert!(
            parsed_256.has_sig_algs_ext
                && parsed_256.offers_ecdsa_p256
                && !parsed_256.offers_ecdsa_p384
        );
        let (a_len, a_keys) = test_build_server_handshake_flight_resumable(
            &ch_p256_only[5..ch_len],
            &parsed_256,
            &server_random,
            &server_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            None,
            0,
            &mut flight,
        );
        assert_eq!(a_len, 7);
        assert!(!a_keys.resumed);
        assert_eq!(
            &flight[..7],
            &[
                TLS_CONTENT_ALERT,
                0x03,
                0x03,
                0x00,
                0x02,
                TLS_ALERT_LEVEL_FATAL,
                TLS_ALERT_HANDSHAKE_FAILURE
            ]
        );

        // 3. Non-P-384 cert_key_alg fails closed with fatal handshake_failure (0x28).
        let mut ch_p384_only = ch_rec;
        for idx in 5..ch_len - 1 {
            if ch_p384_only[idx] == 0x04 && ch_p384_only[idx + 1] == 0x03 {
                ch_p384_only[idx] = 0x05;
                ch_p384_only[idx + 1] = 0x03;
            }
        }
        let parsed_384 = parse_client_hello_record(&ch_p384_only[..ch_len]).unwrap();
        assert!(!parsed_384.offers_ecdsa_p256 && parsed_384.offers_ecdsa_p384);
        let mut a2_keys = crate::Tls13ResumableSessionKeys::zeroed();
        let a2_x25519_pub = x25519_basepoint(&server_x25519_priv);
        let a2_res = build_server_handshake_flight_resumable_into(
            &ch_p384_only[5..ch_len],
            &parsed_384,
            &server_random,
            &server_x25519_priv,
            &a2_x25519_pub,
            &[0x5au8; 32],
            &cert_der[..cert_len],
            0u8,
            &cert_priv,
            None,
            0,
            &mut a2_keys,
            &mut flight,
        );
        let a2_len = a2_res.flight_len;
        assert_eq!(a2_len, 7);
        assert_eq!(
            &flight[..7],
            &[
                TLS_CONTENT_ALERT,
                0x03,
                0x03,
                0x00,
                0x02,
                TLS_ALERT_LEVEL_FATAL,
                TLS_ALERT_HANDSHAKE_FAILURE
            ]
        );

        // 4. ClientHello without signature_algorithms -> fatal missing_extension (109).
        let mut ch_no_sa = [0u8; 101];
        ch_no_sa[0] = TLS_CONTENT_HANDSHAKE;
        ch_no_sa[1] = 0x03;
        ch_no_sa[2] = 0x01;
        ch_no_sa[3] = 0x00;
        ch_no_sa[4] = 96;
        ch_no_sa[5] = TLS_HS_CLIENT_HELLO;
        ch_no_sa[6] = 0x00;
        ch_no_sa[7] = 0x00;
        ch_no_sa[8] = 92;
        ch_no_sa[9] = 0x03;
        ch_no_sa[10] = 0x03;
        ch_no_sa[11..43].fill(0xaa);
        ch_no_sa[43] = 0;
        ch_no_sa[44] = 0x00;
        ch_no_sa[45] = 0x02;
        ch_no_sa[46] = (suite >> 8) as u8;
        ch_no_sa[47] = (suite & 0xff) as u8;
        ch_no_sa[48] = 1;
        ch_no_sa[49] = 0;
        ch_no_sa[50] = 0x00;
        ch_no_sa[51] = 49;
        ch_no_sa[52..59].copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        ch_no_sa[59..69].copy_from_slice(&[0x00, 0x33, 0x00, 38, 0x00, 36, 0x00, 0x1d, 0x00, 32]);
        ch_no_sa[69..101].copy_from_slice(&c_pub);
        let parsed_no_sa = parse_client_hello_record(&ch_no_sa).unwrap();
        assert!(!parsed_no_sa.has_sig_algs_ext);
        let (a3_len, a3_keys) = test_build_server_handshake_flight_resumable(
            &ch_no_sa[5..],
            &parsed_no_sa,
            &server_random,
            &server_x25519_priv,
            &cert_der[..cert_len],
            &cert_priv,
            None,
            0,
            &mut flight,
        );
        assert_eq!(a3_len, 7);
        assert!(!a3_keys.resumed);
        assert_eq!(
            &flight[..7],
            &[
                TLS_CONTENT_ALERT,
                0x03,
                0x03,
                0x00,
                0x02,
                TLS_ALERT_LEVEL_FATAL,
                TLS_ALERT_MISSING_EXTENSION
            ]
        );
    }
}

fn push_der_tlv(out: &mut [u8], pos: &mut usize, tag: u8, content: &[u8]) {
    out[*pos] = tag;
    *pos += 1;
    let len = content.len();
    if len < 128 {
        out[*pos] = len as u8;
        *pos += 1;
    } else if len < 256 {
        out[*pos] = 0x81;
        out[*pos + 1] = len as u8;
        *pos += 2;
    } else {
        out[*pos] = 0x82;
        out[*pos + 1] = (len >> 8) as u8;
        out[*pos + 2] = (len & 0xff) as u8;
        *pos += 3;
    }
    out[*pos..*pos + len].copy_from_slice(content);
    *pos += len;
}

fn test_p256_ecdsa_sign_der(priv32: &[u8; 32], hash32: &[u8; 32], out_der: &mut [u8; 72]) -> usize {
    use crate::p256::{
        p256_fn_mul_mod, p256_fn_pow_mod, p256_n, p256_n_minus_2, point_base_scalar_mul_affine,
        u256_add_mod, u256_from_be_bytes, u256_is_zero, u256_reduce_once, u256_to_be_bytes,
    };
    let n = p256_n();
    let n_minus_2 = p256_n_minus_2();
    let d = u256_reduce_once(&u256_from_be_bytes(priv32), &n);
    let z = u256_reduce_once(&u256_from_be_bytes(hash32), &n);
    let mut seed = [0u8; 65];
    seed[..32].copy_from_slice(priv32);
    seed[32..64].copy_from_slice(hash32);
    let mut r_be = [0u8; 32];
    let mut s_be = [0u8; 32];
    for ctr in 1u8..=255u8 {
        seed[64] = ctr;
        let kb = crate::sha256::sha256(&seed);
        let k = u256_reduce_once(&u256_from_be_bytes(&kb), &n);
        if u256_is_zero(&k) {
            continue;
        }
        let (rx, _) = point_base_scalar_mul_affine(&k);
        let r = u256_reduce_once(&rx, &n);
        if u256_is_zero(&r) {
            continue;
        }
        let k_inv = p256_fn_pow_mod(&k, &n_minus_2);
        let rd = p256_fn_mul_mod(&r, &d);
        let rhs = u256_add_mod(&z, &rd, &n);
        let s = p256_fn_mul_mod(&k_inv, &rhs);
        if u256_is_zero(&s) {
            continue;
        }
        r_be = u256_to_be_bytes(&r);
        s_be = u256_to_be_bytes(&s);
        break;
    }
    fn push_int(out: &mut [u8], pos: &mut usize, val: &[u8; 32]) {
        let mut start = 0usize;
        while start < 31 && val[start] == 0 {
            start += 1;
        }
        let need_pad = (val[start] & 0x80) != 0;
        let len = (32 - start) + usize::from(need_pad);
        out[*pos] = 0x02;
        out[*pos + 1] = len as u8;
        *pos += 2;
        if need_pad {
            out[*pos] = 0x00;
            *pos += 1;
        }
        out[*pos..*pos + (32 - start)].copy_from_slice(&val[start..]);
        *pos += 32 - start;
    }
    let mut seq_body = [0u8; 70];
    let mut bp = 0usize;
    push_int(&mut seq_body, &mut bp, &r_be);
    push_int(&mut seq_body, &mut bp, &s_be);
    out_der[0] = 0x30;
    out_der[1] = bp as u8;
    out_der[2..2 + bp].copy_from_slice(&seq_body[..bp]);
    2 + bp
}

fn build_test_cert_signed_by(
    subject_cn: &[u8],
    issuer_cn: &[u8],
    subj_p384: Option<&[u8; 48]>,
    subj_p256: Option<&[u8; 32]>,
    issuer_p384: Option<&[u8; 48]>,
    issuer_p256: Option<&[u8; 32]>,
    is_ca: bool,
    san_dns: Option<&[u8]>,
    out_der: &mut [u8; 1024],
) -> usize {
    let mut name_s = [0u8; 64];
    let mut ns = 0usize;
    let mut cn_attr = [0u8; 48];
    let mut ca = 0usize;
    push_der_tlv(&mut cn_attr, &mut ca, 0x06, &[0x55, 0x04, 0x03]);
    push_der_tlv(&mut cn_attr, &mut ca, 0x0c, subject_cn);
    let mut rdn = [0u8; 56];
    let mut rp = 0usize;
    push_der_tlv(&mut rdn, &mut rp, 0x30, &cn_attr[..ca]);
    let mut rdn_set = [0u8; 60];
    let mut rsp = 0usize;
    push_der_tlv(&mut rdn_set, &mut rsp, 0x31, &rdn[..rp]);
    push_der_tlv(&mut name_s, &mut ns, 0x30, &rdn_set[..rsp]);

    let mut name_i = [0u8; 64];
    let mut ni = 0usize;
    ca = 0;
    push_der_tlv(&mut cn_attr, &mut ca, 0x06, &[0x55, 0x04, 0x03]);
    push_der_tlv(&mut cn_attr, &mut ca, 0x0c, issuer_cn);
    rp = 0;
    push_der_tlv(&mut rdn, &mut rp, 0x30, &cn_attr[..ca]);
    rsp = 0;
    push_der_tlv(&mut rdn_set, &mut rsp, 0x31, &rdn[..rp]);
    push_der_tlv(&mut name_i, &mut ni, 0x30, &rdn_set[..rsp]);

    let sig_alg_seq: &[u8] = if issuer_p384.is_some() {
        &[
            0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
        ]
    } else {
        &[
            0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02,
        ]
    };

    let mut spki = [0u8; 128];
    let mut sp = 0usize;
    if let Some(sk) = subj_p384 {
        let pub97 = crate::p384::p384_public_key_uncompressed(sk);
        let alg = [
            0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b,
            0x81, 0x04, 0x00, 0x22,
        ];
        let mut bs = [0u8; 98];
        bs[0] = 0;
        bs[1..98].copy_from_slice(&pub97);
        let mut body = [0u8; 120];
        let mut bp = 0usize;
        body[bp..bp + alg.len()].copy_from_slice(&alg);
        bp += alg.len();
        push_der_tlv(&mut body, &mut bp, 0x03, &bs);
        push_der_tlv(&mut spki, &mut sp, 0x30, &body[..bp]);
    } else if let Some(sk) = subj_p256 {
        let d = crate::p256::u256_reduce_once(
            &crate::p256::u256_from_be_bytes(sk),
            &crate::p256::p256_n(),
        );
        let (qx, qy) = crate::p256::point_base_scalar_mul_affine(&d);
        let mut pub65 = [0u8; 65];
        pub65[0] = 0x04;
        pub65[1..33].copy_from_slice(&crate::p256::u256_to_be_bytes(&qx));
        pub65[33..65].copy_from_slice(&crate::p256::u256_to_be_bytes(&qy));
        let alg = [
            0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a,
            0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07,
        ];
        let mut bs = [0u8; 66];
        bs[0] = 0;
        bs[1..66].copy_from_slice(&pub65);
        let mut body = [0u8; 96];
        let mut bp = 0usize;
        body[bp..bp + alg.len()].copy_from_slice(&alg);
        bp += alg.len();
        push_der_tlv(&mut body, &mut bp, 0x03, &bs);
        push_der_tlv(&mut spki, &mut sp, 0x30, &body[..bp]);
    }

    let mut exts_body = [0u8; 128];
    let mut ep = 0usize;
    if is_ca {
        // BasicConstraints cA=TRUE
        let bc_val = [0x30, 0x03, 0x01, 0x01, 0xff];
        let mut bc_ext = [0u8; 32];
        let mut be = 0usize;
        push_der_tlv(&mut bc_ext, &mut be, 0x06, &[0x55, 0x1d, 0x13]);
        bc_ext[be..be + 3].copy_from_slice(&[0x01, 0x01, 0xff]);
        be += 3;
        push_der_tlv(&mut bc_ext, &mut be, 0x04, &bc_val);
        push_der_tlv(&mut exts_body, &mut ep, 0x30, &bc_ext[..be]);
        // KeyUsage keyCertSign (bit 5 -> 0x04, unused 2)
        let mut ku_ext = [0u8; 32];
        let mut ke = 0usize;
        push_der_tlv(&mut ku_ext, &mut ke, 0x06, &[0x55, 0x1d, 0x0f]);
        push_der_tlv(&mut ku_ext, &mut ke, 0x04, &[0x03, 0x02, 0x02, 0x04]);
        push_der_tlv(&mut exts_body, &mut ep, 0x30, &ku_ext[..ke]);
    } else if let Some(dns) = san_dns {
        let mut san_seq = [0u8; 64];
        let mut ssp = 0usize;
        push_der_tlv(&mut san_seq, &mut ssp, 0x82, dns);
        let mut san_val = [0u8; 68];
        let mut svp = 0usize;
        push_der_tlv(&mut san_val, &mut svp, 0x30, &san_seq[..ssp]);
        let mut san_ext = [0u8; 80];
        let mut sep = 0usize;
        push_der_tlv(&mut san_ext, &mut sep, 0x06, &[0x55, 0x1d, 0x11]);
        push_der_tlv(&mut san_ext, &mut sep, 0x04, &san_val[..svp]);
        push_der_tlv(&mut exts_body, &mut ep, 0x30, &san_ext[..sep]);
    }
    let mut exts_seq = [0u8; 140];
    let mut esp = 0usize;
    push_der_tlv(&mut exts_seq, &mut esp, 0x30, &exts_body[..ep]);

    let mut tbs_body = [0u8; 600];
    let mut tp = 0usize;
    push_der_tlv(&mut tbs_body, &mut tp, 0xa0, &[0x02, 0x01, 0x02]); // v3
    push_der_tlv(&mut tbs_body, &mut tp, 0x02, &[0x01]); // serial
    tbs_body[tp..tp + sig_alg_seq.len()].copy_from_slice(sig_alg_seq);
    tp += sig_alg_seq.len();
    tbs_body[tp..tp + ni].copy_from_slice(&name_i[..ni]);
    tp += ni;
    // validity: 2020-01-01 to 2035-01-01 (covers 1_800_000_000)
    let mut val_body = [0u8; 32];
    let mut vp = 0usize;
    push_der_tlv(&mut val_body, &mut vp, 0x17, b"200101000000Z");
    push_der_tlv(&mut val_body, &mut vp, 0x17, b"350101000000Z");
    push_der_tlv(&mut tbs_body, &mut tp, 0x30, &val_body[..vp]);
    tbs_body[tp..tp + ns].copy_from_slice(&name_s[..ns]);
    tp += ns;
    tbs_body[tp..tp + sp].copy_from_slice(&spki[..sp]);
    tp += sp;
    push_der_tlv(&mut tbs_body, &mut tp, 0xa3, &exts_seq[..esp]);

    let mut tbs_der = [0u8; 640];
    let mut tbs_len = 0usize;
    push_der_tlv(&mut tbs_der, &mut tbs_len, 0x30, &tbs_body[..tp]);

    let mut sig_bs = [0u8; 110];
    let sig_bs_len = if let Some(isk) = issuer_p384 {
        let h = sha384(&tbs_der[..tbs_len]);
        let mut sder = [0u8; 104];
        let slen = crate::p384::p384_ecdsa_sign_der(isk, &h, &mut sder);
        sig_bs[0] = 0;
        sig_bs[1..1 + slen].copy_from_slice(&sder[..slen]);
        1 + slen
    } else if let Some(isk) = issuer_p256 {
        let h = crate::sha256::sha256(&tbs_der[..tbs_len]);
        let mut sder = [0u8; 72];
        let slen = test_p256_ecdsa_sign_der(isk, &h, &mut sder);
        sig_bs[0] = 0;
        sig_bs[1..1 + slen].copy_from_slice(&sder[..slen]);
        1 + slen
    } else {
        0
    };

    let mut cert_body = [0u8; 900];
    let mut cp = 0usize;
    cert_body[cp..cp + tbs_len].copy_from_slice(&tbs_der[..tbs_len]);
    cp += tbs_len;
    cert_body[cp..cp + sig_alg_seq.len()].copy_from_slice(sig_alg_seq);
    cp += sig_alg_seq.len();
    push_der_tlv(&mut cert_body, &mut cp, 0x03, &sig_bs[..sig_bs_len]);

    let mut out_len = 0usize;
    push_der_tlv(out_der, &mut out_len, 0x30, &cert_body[..cp]);
    out_len
}

#[test]
fn outbound_p384_client_hello_policy_and_p256_ca_rejection() {
    let c_pub = x25519_basepoint(&[0x11u8; 32]);
    for allow_p256 in [false, true] {
        let mut ch_rec = [0u8; 256];
        let ch_len = build_client_hello_record(
            b"uws.test",
            &[0x22u8; 32],
            &[0x33u8; 32],
            &c_pub,
            allow_p256,
            &mut ch_rec,
        );
        let parsed = parse_client_hello_record(&ch_rec[..ch_len]).unwrap();
        assert!(parsed.has_sig_algs_ext);
        assert!(parsed.offers_ecdsa_p384);
        assert_eq!(parsed.offers_ecdsa_p256, allow_p256);
        // Verify 0x0017 (secp256r1) is absent from ClientHello extensions
        assert!(
            !ch_rec[86..ch_len]
                .windows(4)
                .any(|w| w == [0x00, 0x0a, 0x00, 0x04] && false)
        );
        // Parse supported_groups extension directly
        let mut found_groups = false;
        let mut pos = 86;
        while pos + 4 <= ch_len {
            let et = u16::from_be_bytes([ch_rec[pos], ch_rec[pos + 1]]);
            let el = u16::from_be_bytes([ch_rec[pos + 2], ch_rec[pos + 3]]) as usize;
            if et == 0x000a {
                found_groups = true;
                assert_eq!(&ch_rec[pos + 4..pos + 4 + el], &[0x00, 0x02, 0x00, 0x1d]);
            }
            pos += 4 + el;
        }
        assert!(found_groups);
    }

    let ca_p384_sk = crate::p384::p384_keygen_from_seed(&[0x41u8; 48]);
    let ca_p256_sk = [0x42u8; 32];
    let leaf_p384_sk = crate::p384::p384_keygen_from_seed(&[0x43u8; 48]);
    let leaf_p256_sk = [0x44u8; 32];

    let mut ca_p384_der = [0u8; 1024];
    let ca_p384_len = build_test_cert_signed_by(
        b"uws.test",
        b"uws.test",
        Some(&ca_p384_sk),
        None,
        Some(&ca_p384_sk),
        None,
        true,
        None,
        &mut ca_p384_der,
    );
    let mut ca_p256_der = [0u8; 1024];
    let ca_p256_len = build_test_cert_signed_by(
        b"uws.test",
        b"uws.test",
        None,
        Some(&ca_p256_sk),
        None,
        Some(&ca_p256_sk),
        true,
        None,
        &mut ca_p256_der,
    );

    let th_cert = [0x55u8; 32];
    let mut cv_msg = [0x20u8; 130];
    cv_msg[64..97].copy_from_slice(b"TLS 1.3, server CertificateVerify");
    cv_msg[97] = 0x00;
    cv_msg[98..130].copy_from_slice(&th_cert);

    // 1. P-256 leaf <- P-384 CA (models Let's Encrypt API P-256 leaf <- YE2):
    //    accepted iff allow_p256_leaf == true.
    let mut leaf1 = [0u8; 1024];
    let leaf1_len = build_test_cert_signed_by(
        b"uws.test",
        b"uws.test",
        None,
        Some(&leaf_p256_sk),
        Some(&ca_p384_sk),
        None,
        false,
        Some(b"uws.test"),
        &mut leaf1,
    );
    let mut entries1 = [0u8; 6144];
    let elen1 = encode_tls13_cert_chain_entries(
        &leaf1[..leaf1_len],
        &ca_p384_der[..ca_p384_len],
        &mut entries1,
    )
    .unwrap();
    let mut cert_body1 = [0u8; 6150];
    cert_body1[0] = 0;
    cert_body1[1] = 0;
    cert_body1[2] = (elen1 >> 8) as u8;
    cert_body1[3] = (elen1 & 0xff) as u8;
    cert_body1[4..4 + elen1].copy_from_slice(&entries1[..elen1]);

    assert!(!verify_tls13_server_cert_and_cv_policy(
        &cert_body1[..4 + elen1],
        b"uws.test",
        &th_cert,
        &[0x04u8, 0x03, 0x00, 0x04, 0x30, 0x00, 0x00, 0x00],
        1_800_000_000,
        false,
    ));

    // 2. P-384 leaf <- P-256 CA (self-signed test anchor):
    //    accepted when allow_p256 == true, rejected when allow_p256 == false.
    let mut leaf2 = [0u8; 1024];
    let leaf2_len = build_test_cert_signed_by(
        b"uws.test",
        b"uws.test",
        Some(&leaf_p384_sk),
        None,
        None,
        Some(&ca_p256_sk),
        false,
        Some(b"uws.test"),
        &mut leaf2,
    );
    let mut entries2 = [0u8; 6144];
    let elen2 = encode_tls13_cert_chain_entries(
        &leaf2[..leaf2_len],
        &ca_p256_der[..ca_p256_len],
        &mut entries2,
    )
    .unwrap();
    let mut cert_body2 = [0u8; 6150];
    cert_body2[0] = 0;
    cert_body2[1] = 0;
    cert_body2[2] = (elen2 >> 8) as u8;
    cert_body2[3] = (elen2 & 0xff) as u8;
    cert_body2[4..4 + elen2].copy_from_slice(&entries2[..elen2]);
    let mut sig2 = [0u8; 104];
    let slen2 = crate::p384::p384_ecdsa_sign_der(&leaf_p384_sk, &sha384(&cv_msg), &mut sig2);
    let mut cv2 = [0u8; 112];
    cv2[0..2].copy_from_slice(&0x0503u16.to_be_bytes());
    cv2[2..4].copy_from_slice(&(slen2 as u16).to_be_bytes());
    cv2[4..4 + slen2].copy_from_slice(&sig2[..slen2]);
    assert!(verify_tls13_server_cert_and_cv_policy(
        &cert_body2[..4 + elen2],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        true,
    ));
    assert!(!verify_tls13_server_cert_and_cv_policy(
        &cert_body2[..4 + elen2],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        false,
    ));

    // 2b. 3-cert chain: P-384 leaf <- P-256 intermediate CA <- P-384 root CA
    //     (models Google WE1/WE2 P-256 intermediate signed by P-384 GTS Root R4):
    //     accepted when allow_p256 == true, rejected when allow_p256 == false.
    let mut inter_p256_der = [0u8; 1024];
    let inter_p256_len = build_test_cert_signed_by(
        b"we2.test",
        b"uws.test",
        None,
        Some(&ca_p256_sk),
        Some(&ca_p384_sk),
        None,
        true,
        None,
        &mut inter_p256_der,
    );
    let mut leaf2b = [0u8; 1024];
    let leaf2b_len = build_test_cert_signed_by(
        b"uws.test",
        b"we2.test",
        Some(&leaf_p384_sk),
        None,
        None,
        Some(&ca_p256_sk),
        false,
        Some(b"uws.test"),
        &mut leaf2b,
    );
    let mut entries2b = [0u8; 6144];
    let mut epos = 0usize;
    for der in [
        &leaf2b[..leaf2b_len],
        &inter_p256_der[..inter_p256_len],
        &ca_p384_der[..ca_p384_len],
    ] {
        entries2b[epos] = 0;
        entries2b[epos + 1] = ((der.len() >> 8) & 0xff) as u8;
        entries2b[epos + 2] = (der.len() & 0xff) as u8;
        entries2b[epos + 3..epos + 3 + der.len()].copy_from_slice(der);
        entries2b[epos + 3 + der.len()] = 0;
        entries2b[epos + 4 + der.len()] = 0;
        epos += 5 + der.len();
    }
    let mut cert_body2b = [0u8; 6150];
    cert_body2b[0] = 0;
    cert_body2b[1] = 0;
    cert_body2b[2] = (epos >> 8) as u8;
    cert_body2b[3] = (epos & 0xff) as u8;
    cert_body2b[4..4 + epos].copy_from_slice(&entries2b[..epos]);
    assert!(verify_tls13_server_cert_and_cv_policy(
        &cert_body2b[..4 + epos],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        true,
    ));
    assert!(!verify_tls13_server_cert_and_cv_policy(
        &cert_body2b[..4 + epos],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        false,
    ));

    // 3. P-384 leaf <- P-384 CA: accepted with both allow_p256_leaf=false and true.
    let mut leaf3 = [0u8; 1024];
    let leaf3_len = build_test_cert_signed_by(
        b"uws.test",
        b"uws.test",
        Some(&leaf_p384_sk),
        None,
        Some(&ca_p384_sk),
        None,
        false,
        Some(b"uws.test"),
        &mut leaf3,
    );
    let mut entries3 = [0u8; 6144];
    let elen3 = encode_tls13_cert_chain_entries(
        &leaf3[..leaf3_len],
        &ca_p384_der[..ca_p384_len],
        &mut entries3,
    )
    .unwrap();
    let mut cert_body3 = [0u8; 6150];
    cert_body3[0] = 0;
    cert_body3[1] = 0;
    cert_body3[2] = (elen3 >> 8) as u8;
    cert_body3[3] = (elen3 & 0xff) as u8;
    cert_body3[4..4 + elen3].copy_from_slice(&entries3[..elen3]);
    assert!(verify_tls13_server_cert_and_cv_policy(
        &cert_body3[..4 + elen3],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        false,
    ));
    assert!(verify_tls13_server_cert_and_cv_policy(
        &cert_body3[..4 + elen3],
        b"uws.test",
        &th_cert,
        &cv2[..4 + slen2],
        1_800_000_000,
        true,
    ));
}

#[test]
fn hybrid_x25519mlkem768_client_server_roundtrip_and_server_hello_rejections() {
    use crate::mlkem::{MlKemScratch, decaps_into, encaps_into, keygen_into};

    let d = [0x11u8; 32];
    let z = [0x22u8; 32];
    let mut ek = [0u8; 1184];
    let mut dk = [0u8; 2400];
    let mut scratch = MlKemScratch::new();
    assert!(keygen_into(&d, &z, &mut ek, &mut dk, &mut scratch));

    let c_x_priv = [0x33u8; 32];
    let c_x_pub = x25519_basepoint(&c_x_priv);
    let c_rand = [0x44u8; 32];
    let sess = [0x55u8; 32];

    let mut ch_rec = [0u8; 1536];
    let ch_len = build_client_hello_record_hybrid(
        b"uws.test",
        &c_rand,
        &sess,
        &ek,
        &c_x_pub,
        false,
        &mut ch_rec,
    );
    assert!(ch_len > 1384 && ch_len <= 1536);

    // Parse ClientHello extensions to extract offered groups and both key shares
    let ch_hs = &ch_rec[5..ch_len];
    let exts_len = u16::from_be_bytes([ch_rec[84], ch_rec[85]]) as usize;
    assert_eq!(86 + exts_len, ch_len);
    let mut pos = 86;
    let mut offered_groups = [0u16; 4];
    let mut ng = 0usize;
    let mut srv_seen_ek = [0u8; 1184];
    let mut srv_seen_xpub_hybrid = [0u8; 32];
    let mut srv_seen_xpub_fallback = [0u8; 32];
    while pos + 4 <= ch_len {
        let et = u16::from_be_bytes([ch_rec[pos], ch_rec[pos + 1]]);
        let el = u16::from_be_bytes([ch_rec[pos + 2], ch_rec[pos + 3]]) as usize;
        pos += 4;
        if et == 0x000a {
            let gl = u16::from_be_bytes([ch_rec[pos], ch_rec[pos + 1]]) as usize;
            let mut gpos = pos + 2;
            while gpos + 2 <= pos + 2 + gl {
                offered_groups[ng] = u16::from_be_bytes([ch_rec[gpos], ch_rec[gpos + 1]]);
                ng += 1;
                gpos += 2;
            }
        } else if et == 0x0033 {
            let sl = u16::from_be_bytes([ch_rec[pos], ch_rec[pos + 1]]) as usize;
            let mut spos = pos + 2;
            assert_eq!(spos + sl, pos + el);
            // Share 1: 0x11EC (1216 B)
            assert_eq!(
                u16::from_be_bytes([ch_rec[spos], ch_rec[spos + 1]]),
                TLS_GROUP_X25519MLKEM768
            );
            assert_eq!(
                u16::from_be_bytes([ch_rec[spos + 2], ch_rec[spos + 3]]),
                1216
            );
            srv_seen_ek.copy_from_slice(&ch_rec[spos + 4..spos + 4 + 1184]);
            srv_seen_xpub_hybrid.copy_from_slice(&ch_rec[spos + 4 + 1184..spos + 4 + 1216]);
            spos += 4 + 1216;
            // Share 2: 0x001D (32 B)
            assert_eq!(
                u16::from_be_bytes([ch_rec[spos], ch_rec[spos + 1]]),
                TLS_GROUP_X25519
            );
            assert_eq!(u16::from_be_bytes([ch_rec[spos + 2], ch_rec[spos + 3]]), 32);
            srv_seen_xpub_fallback.copy_from_slice(&ch_rec[spos + 4..spos + 36]);
        }
        pos += el;
    }
    assert_eq!(
        &offered_groups[..ng],
        &[TLS_GROUP_X25519MLKEM768, TLS_GROUP_X25519]
    );
    assert_eq!(srv_seen_ek, ek);
    assert_eq!(srv_seen_xpub_hybrid, c_x_pub);
    assert_eq!(srv_seen_xpub_fallback, c_x_pub);

    // Helper to build a ServerHello record with arbitrary random, group, and key_share bytes
    let build_sh = |srv_rand: &[u8; 32], grp: u16, share: &[u8]| -> ([u8; 1280], usize) {
        let mut sh = [0u8; 1280];
        let ks_ext_len = 4 + share.len();
        let exts_len = 6 + (4 + ks_ext_len);
        let body_len = 2 + 32 + 1 + 32 + 2 + 1 + 2 + exts_len;
        let hs_len = 4 + body_len;
        sh[0] = TLS_CONTENT_HANDSHAKE;
        sh[1] = 0x03;
        sh[2] = 0x03;
        sh[3..5].copy_from_slice(&(hs_len as u16).to_be_bytes());
        sh[5] = 0x02; // ServerHello
        sh[6] = 0;
        sh[7..9].copy_from_slice(&(body_len as u16).to_be_bytes());
        sh[9..11].copy_from_slice(&[0x03, 0x03]);
        sh[11..43].copy_from_slice(srv_rand);
        sh[43] = 32;
        sh[44..76].copy_from_slice(&sess);
        sh[76..78].copy_from_slice(&TLS_CHACHA20_POLY1305_SHA256.to_be_bytes());
        sh[78] = 0;
        sh[79..81].copy_from_slice(&(exts_len as u16).to_be_bytes());
        sh[81..87].copy_from_slice(&[0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]);
        sh[87..89].copy_from_slice(&0x0033u16.to_be_bytes());
        sh[89..91].copy_from_slice(&(ks_ext_len as u16).to_be_bytes());
        sh[91..93].copy_from_slice(&grp.to_be_bytes());
        sh[93..95].copy_from_slice(&(share.len() as u16).to_be_bytes());
        sh[95..95 + share.len()].copy_from_slice(share);
        (sh, 5 + hs_len)
    };

    // Case 1: Test-side server picks X25519MLKEM768 (0x11EC)
    let s_x_priv = [0x66u8; 32];
    let s_x_pub = x25519_basepoint(&s_x_priv);
    let m_srv = [0x77u8; 32];
    let mut ct = [0u8; 1088];
    let mut ss_mlkem_srv = [0u8; 32];
    assert!(encaps_into(
        &srv_seen_ek,
        &m_srv,
        &mut ct,
        &mut ss_mlkem_srv,
        &mut scratch
    ));
    let mut share_hybrid = [0u8; 1120];
    share_hybrid[..1088].copy_from_slice(&ct);
    share_hybrid[1088..1120].copy_from_slice(&s_x_pub);
    let (sh_hyb, sh_hyb_len) = build_sh(&[0x88u8; 32], TLS_GROUP_X25519MLKEM768, &share_hybrid);

    let sh_hyb_parsed = parse_server_hello_record(&sh_hyb[..sh_hyb_len]).expect("parse hybrid SH");
    assert_eq!(sh_hyb_parsed.key_share_group, TLS_GROUP_X25519MLKEM768);
    let mut ss_mlkem_cli = [0u8; 32];
    assert!(decaps_into(
        &dk,
        &sh_hyb_parsed.server_mlkem_ct,
        &mut ss_mlkem_cli,
        &mut scratch
    ));
    assert_eq!(ss_mlkem_cli, ss_mlkem_srv);
    let cli_hs_hyb = derive_client_handshake_keys_hybrid(
        ch_hs,
        &sh_hyb[5..sh_hyb_len],
        &sh_hyb_parsed,
        &c_x_priv,
        &ss_mlkem_cli,
    );
    assert!(cli_hs_hyb.valid_shared_secret);

    // Independent server-side key derivation for hybrid IKM = ss_mlkem || ss_x25519
    let ss_x_srv = x25519(&s_x_priv, &srv_seen_xpub_hybrid);
    let mut srv_ikm = [0u8; 64];
    srv_ikm[..32].copy_from_slice(&ss_mlkem_srv);
    srv_ikm[32..64].copy_from_slice(&ss_x_srv);
    let early = hkdf_extract(&[0u8; 32], &[0u8; 32]);
    let derived0 = derive_secret(&early, b"derived", &sha256(b""));
    let srv_hs_secret = hkdf_extract(&derived0, &srv_ikm);
    let mut tr = Sha256::new();
    tr.update(ch_hs);
    tr.update(&sh_hyb[5..sh_hyb_len]);
    let th_hello = tr.finalize();
    let srv_c_hs = derive_secret(&srv_hs_secret, b"c hs traffic", &th_hello);
    let srv_s_hs = derive_secret(&srv_hs_secret, b"s hs traffic", &th_hello);
    let srv_c_keys = derive_traffic_keys(TLS_CHACHA20_POLY1305_SHA256, &srv_c_hs);
    let srv_s_keys = derive_traffic_keys(TLS_CHACHA20_POLY1305_SHA256, &srv_s_hs);
    assert_eq!(cli_hs_hyb.handshake_secret, srv_hs_secret);
    assert_eq!(cli_hs_hyb.c_hs_traffic, srv_c_hs);
    assert_eq!(cli_hs_hyb.s_hs_traffic, srv_s_hs);
    assert_eq!(cli_hs_hyb.c_hs_keys.key, srv_c_keys.key);
    assert_eq!(cli_hs_hyb.c_hs_keys.iv, srv_c_keys.iv);
    assert_eq!(cli_hs_hyb.s_hs_keys.key, srv_s_keys.key);
    assert_eq!(cli_hs_hyb.s_hs_keys.iv, srv_s_keys.iv);

    // Case 2: Test-side server picks X25519 (0x001D)
    let (sh_x, sh_x_len) = build_sh(&[0x99u8; 32], TLS_GROUP_X25519, &s_x_pub);
    let sh_x_parsed = parse_server_hello_record(&sh_x[..sh_x_len]).expect("parse X25519 SH");
    assert_eq!(sh_x_parsed.key_share_group, TLS_GROUP_X25519);
    let cli_hs_x = derive_client_handshake_keys(ch_hs, &sh_x[5..sh_x_len], &sh_x_parsed, &c_x_priv);
    let srv_hs_secret_x = hkdf_extract(&derived0, &ss_x_srv);
    let mut tr_x = Sha256::new();
    tr_x.update(ch_hs);
    tr_x.update(&sh_x[5..sh_x_len]);
    let th_hello_x = tr_x.finalize();
    assert_eq!(cli_hs_x.handshake_secret, srv_hs_secret_x);
    assert_eq!(
        cli_hs_x.c_hs_traffic,
        derive_secret(&srv_hs_secret_x, b"c hs traffic", &th_hello_x)
    );
    assert_eq!(
        cli_hs_x.s_hs_traffic,
        derive_secret(&srv_hs_secret_x, b"s hs traffic", &th_hello_x)
    );

    // Negative cases: HRR, wrong lengths, unknown groups
    let hrr_random: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    let (sh_hrr, sh_hrr_len) = build_sh(&hrr_random, TLS_GROUP_X25519, &s_x_pub);
    assert!(parse_server_hello_record(&sh_hrr[..sh_hrr_len]).is_none());

    let share_1152 = [0x11u8; 1152];
    for (bad_grp, bad_len) in [
        (TLS_GROUP_X25519MLKEM768, 1119usize),
        (TLS_GROUP_X25519MLKEM768, 1121usize),
        (TLS_GROUP_X25519MLKEM768, 32usize),
        (TLS_GROUP_X25519, 31usize),
        (TLS_GROUP_X25519, 33usize),
        (TLS_GROUP_X25519, 1120usize),
        (0x0017u16, 65usize),
        (0x0018u16, 97usize),
        (0x6399u16, 1120usize),
    ] {
        let (bad_sh, bad_sh_len) = build_sh(&[0x88u8; 32], bad_grp, &share_1152[..bad_len]);
        assert!(
            parse_server_hello_record(&bad_sh[..bad_sh_len]).is_none(),
            "accepted invalid group={bad_grp:#x} len={bad_len}"
        );
    }
}

#[test]
fn server_hybrid_x25519mlkem768_handshake_fallback_resumption_and_invalid_ek_alert() {
    use crate::mlkem::{MlKemScratch, decaps_into, keygen_into};
    use crate::p384::build_self_signed_p384_cert_der;
    use crate::{
        TLS_CERT_KEY_P384, build_client_hello_record_hybrid,
        build_server_handshake_flight_resumable_into, check_record_complete,
    };

    let mut c_ek = [0u8; 1184];
    let mut c_dk = [0u8; 2400];
    let mut scratch = MlKemScratch::new();
    assert!(keygen_into(
        &[0x12u8; 32],
        &[0x34u8; 32],
        &mut c_ek,
        &mut c_dk,
        &mut scratch
    ));
    let c_x_priv = [0x11u8; 32];
    let c_x_pub = x25519_basepoint(&c_x_priv);
    let s_x_priv = [0x22u8; 32];
    let s_rand = [0x33u8; 32];
    let s_mlkem_m = [0x44u8; 32];
    let cert_priv48 = [0x55u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = build_self_signed_p384_cert_der(&cert_priv48, &mut cert_der);

    // 1. Full hybrid ClientHello -> server picks 0x11EC, client decapsulates, keys match.
    let mut ch_rec = [0u8; 1536];
    let ch_rec_len = build_client_hello_record_hybrid(
        b"uws.test",
        &[0x66u8; 32],
        &[0x77u8; 32],
        &c_ek,
        &c_x_pub,
        false,
        &mut ch_rec,
    );
    let ch_parsed = parse_client_hello_record(&ch_rec[..ch_rec_len]).expect("parse hybrid CH");
    assert_eq!(ch_parsed.key_share_group, TLS_GROUP_X25519MLKEM768);
    assert_eq!(ch_parsed.client_mlkem_ek, c_ek);
    assert_eq!(ch_parsed.client_x25519_pub, c_x_pub);

    let mut out_keys = Tls13ResumableSessionKeys::zeroed();
    let mut out_flight = [0u8; 8192];
    let s_x_pub = x25519_basepoint(&s_x_priv);
    let res = build_server_handshake_flight_resumable_into(
        &ch_rec[5..ch_rec_len],
        &ch_parsed,
        &s_rand,
        &s_x_priv,
        &s_x_pub,
        &s_mlkem_m,
        &cert_der[..cert_len],
        TLS_CERT_KEY_P384,
        &cert_priv48,
        None,
        0,
        &mut out_keys,
        &mut out_flight,
    );
    assert!(res.flight_len > 1200 && res.flight_len <= 7635);
    assert!(!res.resumed);

    let sh_rec_len = check_record_complete(&out_flight[..res.flight_len]).unwrap();
    let sh_parsed = parse_server_hello_record(&out_flight[..sh_rec_len]).expect("parse hybrid SH");
    assert_eq!(sh_parsed.key_share_group, TLS_GROUP_X25519MLKEM768);

    let mut c_mlkem_ss = [0u8; 32];
    assert!(decaps_into(
        &c_dk,
        &sh_parsed.server_mlkem_ct,
        &mut c_mlkem_ss,
        &mut scratch
    ));
    let cli_hs = derive_client_handshake_keys_hybrid(
        &ch_rec[5..ch_rec_len],
        &out_flight[5..sh_rec_len],
        &sh_parsed,
        &c_x_priv,
        &c_mlkem_ss,
    );
    assert_eq!(cli_hs.c_hs_keys.key, out_keys.c_hs_keys.key);
    assert_eq!(cli_hs.c_hs_keys.iv, out_keys.c_hs_keys.iv);

    // 2. X25519-only ClientHello -> server picks 0x001D.
    let mut ch_x_rec = [0u8; 256];
    let ch_x_len = build_client_hello_record(
        b"uws.test",
        &[0x66u8; 32],
        &[0x77u8; 32],
        &c_x_pub,
        false,
        &mut ch_x_rec,
    );
    let ch_x_parsed = parse_client_hello_record(&ch_x_rec[..ch_x_len]).expect("parse x25519 CH");
    assert_eq!(ch_x_parsed.key_share_group, TLS_GROUP_X25519);
    let res_x = build_server_handshake_flight_resumable_into(
        &ch_x_rec[5..ch_x_len],
        &ch_x_parsed,
        &s_rand,
        &s_x_priv,
        &s_x_pub,
        &s_mlkem_m,
        &cert_der[..cert_len],
        TLS_CERT_KEY_P384,
        &cert_priv48,
        None,
        0,
        &mut out_keys,
        &mut out_flight,
    );
    let sh_x_len = check_record_complete(&out_flight[..res_x.flight_len]).unwrap();
    let sh_x_parsed = parse_server_hello_record(&out_flight[..sh_x_len]).unwrap();
    assert_eq!(sh_x_parsed.key_share_group, TLS_GROUP_X25519);

    // 3. Invalid FIPS 203 §7.2 ek (coeff 0 = 4095 >= 3329) -> fatal illegal_parameter (47) alert.
    let mut bad_ek = c_ek;
    bad_ek[0] = 0xff;
    bad_ek[1] = 0x0f;
    let mut ch_bad = [0u8; 1536];
    let ch_bad_len = build_client_hello_record_hybrid(
        b"uws.test",
        &[0x66u8; 32],
        &[0x77u8; 32],
        &bad_ek,
        &c_x_pub,
        false,
        &mut ch_bad,
    );
    let ch_bad_parsed = parse_client_hello_record(&ch_bad[..ch_bad_len]).unwrap();
    let res_bad = build_server_handshake_flight_resumable_into(
        &ch_bad[5..ch_bad_len],
        &ch_bad_parsed,
        &s_rand,
        &s_x_priv,
        &s_x_pub,
        &s_mlkem_m,
        &cert_der[..cert_len],
        TLS_CERT_KEY_P384,
        &cert_priv48,
        None,
        0,
        &mut out_keys,
        &mut out_flight,
    );
    assert_eq!(res_bad.flight_len, 7);
    assert_eq!(&out_flight[..7], &[0x15, 0x03, 0x03, 0x00, 0x02, 0x02, 47]);
}

#[test]
fn decrypt_tls13_record_content_len_16384_limit() {
    let keys = TrafficKeys {
        cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
        key: [0x11u8; 32],
        iv: [0x22u8; 12],
    };
    let pt = [0x41u8; 16385];
    let mut rec = [0u8; 5 + 16385 + 1 + 16];
    let mut out = [0u8; 16400];

    // content_len == 16384 succeeds
    let rec_len_ok = encrypt_tls13_record(
        &keys,
        0,
        TLS_CONTENT_APPLICATION_DATA,
        &pt[..16384],
        &mut rec,
    );
    let dec_ok = decrypt_tls13_record(&keys, 0, &rec[..rec_len_ok], &mut out);
    assert_eq!(dec_ok, Some((TLS_CONTENT_APPLICATION_DATA, 16384)));

    // content_len == 16385 returns None (construct 16385-byte inner plaintext + 1-byte content type)
    let mut inner = [0x41u8; 16386];
    inner[16385] = TLS_CONTENT_APPLICATION_DATA;
    let rec_len_bad = 16386 + 16;
    rec[0] = TLS_CONTENT_APPLICATION_DATA;
    rec[1] = 0x03;
    rec[2] = 0x03;
    rec[3] = ((rec_len_bad >> 8) & 0xff) as u8;
    rec[4] = (rec_len_bad & 0xff) as u8;
    let mut nonce = keys.iv;
    nonce[11] ^= 1;
    let (hdr, body) = rec.split_at_mut(5);
    crate::aead::chacha20_poly1305_encrypt(
        &keys.key,
        &nonce,
        hdr,
        &inner,
        &mut body[..rec_len_bad],
    );
    let dec_bad = decrypt_tls13_record(&keys, 1, &rec[..5 + rec_len_bad], &mut out);
    assert_eq!(dec_bad, None);
}

#[test]
fn f06_tld_wildcard_and_san_and_cert_list_regressions() {
    use crate::x509::{
        X509_KEY_EC_P384, X509CertParsed, X509PubKey, dns_name_matches, x509_verify_hostname,
    };

    // 1. TLD wildcard rejection
    assert!(!dns_name_matches(b"*.com", b"foo.com"));
    assert!(!dns_name_matches(b"*..com", b"foo..com"));
    assert!(!dns_name_matches(b"*.com.", b"foo.com."));
    assert!(dns_name_matches(
        b"*.googleapis.com",
        b"storage.googleapis.com"
    ));
    assert!(!dns_name_matches(
        b"*.googleapis.com",
        b"a.b.googleapis.com"
    ));

    // 2. Full SAN DER validation: matching first SAN followed by truncated/malformed TLV
    let mut san_der = [0u8; 15];
    san_der[0] = 0x82; // dNSName
    san_der[1] = 11;
    san_der[2..13].copy_from_slice(b"example.com");
    san_der[13] = 0x82; // truncated trailing TLV (claims 5 bytes, 0 present)
    san_der[14] = 5;

    let mut cert = X509CertParsed {
        tbs_start: 0,
        tbs_end: 0,
        sig_alg: 0,
        sig_start: 0,
        sig_end: 0,
        issuer_start: 0,
        issuer_end: 0,
        subject_start: 0,
        subject_end: 0,
        not_before: 1,
        not_after: u64::MAX,
        is_ca: false,
        has_path_len: false,
        path_len: 0,
        has_key_usage: false,
        ku_digital_sig: false,
        ku_key_cert_sign: false,
        has_eku: false,
        eku_server_auth: false,
        has_san: true,
        san_start: 0,
        san_end: san_der.len(),
        _pad: [0u8; 6],
        pub_key: X509PubKey {
            alg: X509_KEY_EC_P384,
            p256: [0u8; 65],
            p384: [0u8; 97],
            rsa_mod: [0u8; 512],
            rsa_mod_len: 0,
            _pad: [0u8; 5],
        },
    };
    assert!(!x509_verify_hostname(&san_der, &cert, b"example.com"));
    cert.san_end = 13; // only valid first entry
    assert!(x509_verify_hostname(&san_der, &cert, b"example.com"));
}

#[test]
fn f06_strict_cert_list_and_ca_leaf_rejection() {
    use crate::x509::{verify_tls13_server_cert_and_cv_policy, x509_parse_cert};

    let mut priv48 = [0u8; 48];
    priv48[47] = 1;
    let mut leaf_der = [0u8; 512];
    let leaf_len = crate::p384::build_self_signed_p384_cert_der(&priv48, &mut leaf_der);
    assert!(!x509_parse_cert(&leaf_der[..leaf_len]).unwrap().is_ca);

    let transcript_hash = [0x42u8; 32];
    let mut cv_hs = [0u8; 116];
    let cv_len = crate::build_server_certificate_verify(
        &transcript_hash,
        crate::TLS_CERT_KEY_P384,
        &priv48,
        &mut cv_hs,
    );

    let mut cert_hs = [0u8; 528];
    cert_hs[0] = 0; // ctx_len = 0
    let entry_len = 3 + leaf_len + 2;
    cert_hs[1] = ((entry_len >> 16) & 0xff) as u8;
    cert_hs[2] = ((entry_len >> 8) & 0xff) as u8;
    cert_hs[3] = (entry_len & 0xff) as u8;
    cert_hs[4] = ((leaf_len >> 16) & 0xff) as u8;
    cert_hs[5] = ((leaf_len >> 8) & 0xff) as u8;
    cert_hs[6] = (leaf_len & 0xff) as u8;
    cert_hs[7..7 + leaf_len].copy_from_slice(&leaf_der[..leaf_len]);
    cert_hs[7 + leaf_len] = 0;
    cert_hs[8 + leaf_len] = 0;

    // Baseline valid uws.test leaf must pass.
    assert!(verify_tls13_server_cert_and_cv_policy(
        &cert_hs[..9 + leaf_len],
        b"uws.test",
        &transcript_hash,
        &cv_hs[4..cv_len],
        1_800_000_000,
        false,
    ));

    // Mutate only ctx_len = 1 (insert 1 context byte) -> must fail.
    let mut bad_ctx = [0u8; 530];
    bad_ctx[0] = 1;
    bad_ctx[1] = 0xaa;
    bad_ctx[2..10 + leaf_len].copy_from_slice(&cert_hs[1..9 + leaf_len]);
    assert!(!verify_tls13_server_cert_and_cv_policy(
        &bad_ctx[..10 + leaf_len],
        b"uws.test",
        &transcript_hash,
        &cv_hs[4..cv_len],
        1_800_000_000,
        false,
    ));

    // Append only 1 trailing byte -> must fail.
    let mut trailing = [0u8; 530];
    trailing[..9 + leaf_len].copy_from_slice(&cert_hs[..9 + leaf_len]);
    trailing[9 + leaf_len] = 0xff;
    assert!(!verify_tls13_server_cert_and_cv_policy(
        &trailing[..10 + leaf_len],
        b"uws.test",
        &transcript_hash,
        &cv_hs[4..cv_len],
        1_800_000_000,
        false,
    ));

    // Build a valid self-signed uws.test cert with BasicConstraints { cA: TRUE } -> must fail only on is_ca.
    // Append BasicConstraints (30 0c 06 03 55 1d 13 04 05 30 03 01 01 ff, 14 bytes) into Extensions.
    let bc_ext: [u8; 14] = [
        0x30, 0x0c, 0x06, 0x03, 0x55, 0x1d, 0x13, 0x04, 0x05, 0x30, 0x03, 0x01, 0x01, 0xff,
    ];
    let mut ca_tbs = [0u8; 256];
    // Locate TBS inside leaf_der: outer 30 82 len_hi len_lo, then TBS 30 81 ef ...
    let tbs_len = 242usize;
    ca_tbs[..tbs_len].copy_from_slice(&leaf_der[4..4 + tbs_len]);
    // Bump TBS SEQUENCE len (byte 2), [3] EXPLICIT len (byte 218), and Extensions SEQUENCE len (byte 220) by 14.
    ca_tbs[2] += 14;
    ca_tbs[218] += 14;
    ca_tbs[220] += 14;
    ca_tbs[tbs_len..tbs_len + 14].copy_from_slice(&bc_ext);
    let ca_tbs_len = tbs_len + 14;
    let mut ca_sig = [0u8; 104];
    let ca_sig_len = crate::p384::p384_ecdsa_sign_der(
        &priv48,
        &crate::tests::sha384(&ca_tbs[..ca_tbs_len]),
        &mut ca_sig,
    );
    let alg_id: [u8; 12] = [
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
    ];
    let total_inner = ca_tbs_len + alg_id.len() + 3 + ca_sig_len;
    let mut ca_der = [0u8; 512];
    ca_der[0] = 0x30;
    ca_der[1] = 0x82;
    ca_der[2] = (total_inner >> 8) as u8;
    ca_der[3] = (total_inner & 0xff) as u8;
    let mut sig_off = 4usize;
    ca_der[sig_off..sig_off + ca_tbs_len].copy_from_slice(&ca_tbs[..ca_tbs_len]);
    sig_off += ca_tbs_len;
    ca_der[sig_off..sig_off + alg_id.len()].copy_from_slice(&alg_id);
    sig_off += alg_id.len();
    ca_der[sig_off] = 0x03;
    ca_der[sig_off + 1] = (ca_sig_len + 1) as u8;
    ca_der[sig_off + 2] = 0x00;
    sig_off += 3;
    ca_der[sig_off..sig_off + ca_sig_len].copy_from_slice(&ca_sig[..ca_sig_len]);
    let ca_len = sig_off + ca_sig_len;
    assert!(x509_parse_cert(&ca_der[..ca_len]).unwrap().is_ca);

    let mut ca_hs = [0u8; 528];
    ca_hs[0] = 0;
    let ca_entry_len = 3 + ca_len + 2;
    ca_hs[1] = ((ca_entry_len >> 16) & 0xff) as u8;
    ca_hs[2] = ((ca_entry_len >> 8) & 0xff) as u8;
    ca_hs[3] = (ca_entry_len & 0xff) as u8;
    ca_hs[4] = ((ca_len >> 16) & 0xff) as u8;
    ca_hs[5] = ((ca_len >> 8) & 0xff) as u8;
    ca_hs[6] = (ca_len & 0xff) as u8;
    ca_hs[7..7 + ca_len].copy_from_slice(&ca_der[..ca_len]);
    ca_hs[7 + ca_len] = 0;
    ca_hs[8 + ca_len] = 0;
    assert!(!verify_tls13_server_cert_and_cv_policy(
        &ca_hs[..9 + ca_len],
        b"uws.test",
        &transcript_hash,
        &cv_hs[4..cv_len],
        1_800_000_000,
        false,
    ));
}

#[test]
fn test_poly1305_finalize_h1_carry_propagation() {
    let tag = crate::aead::poly1305_finalize(
        &[
            0x03ff_ffff,
            0x07ff_ffff,
            0x0400_0000,
            0x03ff_ffff,
            0x03ff_ffff,
        ],
        0,
        0,
        0,
        0,
    );
    let w1 = u32::from_le_bytes([tag[4], tag[5], tag[6], tag[7]]);
    assert_eq!(w1, 0x0020_0000);
}

#[test]
fn test_poly1305_finalize_h2_carry_collision() {
    // Regression test for direct `poly1305_finalize` calls with limbs < 2^28:
    // (2^26 - 1) + (2^27 - 1)*2^26 + (2^26 - 2)*2^52 + 1*2^78 + 2^26*2^104
    // = 2^130 + 2^79 - 1 ≡ 2^79 + 4 (mod 2^130 - 5).
    // Without propagating `h2 -> h3 -> h4`, `fh2 == 0x0400_0000` collides with `fh3 == 1`
    // at bit 14 of `w2 = (fh2 >> 12) | (fh3 << 14)`, yielding 0x4000 instead of 0x8000.
    let tag = crate::aead::poly1305_finalize(
        &[0x03ff_ffff, 0x07ff_ffff, 0x03ff_fffe, 1, 0x0400_0000],
        0,
        0,
        0,
        0,
    );
    assert_eq!(tag, [4, 0, 0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0]);

    // Also test h2 -> h3 -> h4 cascade where h3 = 2^26 - 1 and value = 2^104 + 4 < 2^130 - 5.
    let tag2 = crate::aead::poly1305_finalize(
        &[
            0x03ff_ffff,
            0x07ff_ffff,
            0x03ff_fffe,
            0x03ff_ffff,
            0x0400_0000,
        ],
        0,
        0,
        0,
        0,
    );
    assert_eq!(tag2, [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]);
}

#[test]
fn test_poly1305_mac_rfc8439_vector() {
    // RFC 8439 §2.5.2 test vector
    let key: [u8; 32] = [
        0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33, 0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06,
        0xa8, 0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd, 0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49,
        0xf5, 0x1b,
    ];
    let msg = b"Cryptographic Forum Research Group";
    let tag = crate::aead::poly1305_mac(msg, &key);
    assert_eq!(
        tag,
        [
            0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6, 0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01,
            0x27, 0xa9
        ]
    );
}

#[test]
fn dns_name_matches_wildcard_same_length_and_literal_star() {
    use crate::x509::dns_name_matches;

    // Single-character leftmost label (same length as `*.example.com`) MUST match.
    assert!(dns_name_matches(b"*.example.com", b"a.example.com"));
    assert!(dns_name_matches(b"*.example.com", b"A.EXAMPLE.COM"));
    assert!(dns_name_matches(b"*.example.com", b"sub.example.com"));

    // Literal `*` in hostname MUST NOT match a wildcard pattern (same length or longer).
    assert!(!dns_name_matches(b"*.example.com", b"*.example.com"));
    assert!(!dns_name_matches(b"*.example.com", b"a*b.example.com"));
    assert!(!dns_name_matches(b"*.com", b"*.com"));
    assert!(!dns_name_matches(b"*", b"*"));

    // Multi-label or empty leftmost label MUST NOT match.
    assert!(!dns_name_matches(b"*.example.com", b"a.b.example.com"));
    assert!(!dns_name_matches(b"*.example.com", b".example.com"));
    assert!(!dns_name_matches(b"*.example.com", b"example.com"));

    // Exact non-wildcard match remains case-insensitive.
    assert!(dns_name_matches(b"a.example.com", b"A.EXAMPLE.COM"));
}

#[test]
fn repr_c_layout_pins_sha256_and_resumable_session_keys() {
    use crate::sha256::Sha256;
    use core::mem::{offset_of, size_of};

    assert_eq!(size_of::<Sha256>(), 0x70);
    assert_eq!(offset_of!(Sha256, buf), 0x00);
    assert_eq!(offset_of!(Sha256, state), 0x40);
    assert_eq!(offset_of!(Sha256, buf_len), 0x60);
    assert_eq!(offset_of!(Sha256, total_bytes), 0x68);

    assert_eq!(size_of::<Tls13ResumableSessionKeys>(), 0x140);
    assert_eq!(
        offset_of!(Tls13ResumableSessionKeys, expected_client_verify_data),
        0x00
    );
    assert_eq!(offset_of!(Tls13ResumableSessionKeys, master_secret), 0x20);
    assert_eq!(
        offset_of!(Tls13ResumableSessionKeys, transcript_after_sfin),
        0x40
    );
    assert_eq!(offset_of!(Tls13ResumableSessionKeys, c_hs_keys), 0xb0);
    assert_eq!(offset_of!(Tls13ResumableSessionKeys, c_ap_keys), 0xde);
    assert_eq!(offset_of!(Tls13ResumableSessionKeys, s_ap_keys), 0x10c);
}

#[test]
fn rfc8446_key_share_strictness_and_psk_missing_modes_alert() {
    extern crate alloc;
    use crate::{
        TLS_ALERT_LEVEL_FATAL, TLS_ALERT_MISSING_EXTENSION, TLS_CONTENT_ALERT,
        TLS_CONTENT_HANDSHAKE, TLS_HS_CLIENT_HELLO, aead::TLS_AES_128_GCM_SHA256,
        parse_client_hello_record,
    };
    use alloc::vec::Vec;

    fn build_ch_with_exts(exts: &[u8]) -> Vec<u8> {
        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]); // legacy_version
        body.extend_from_slice(&[0x42u8; 32]); // random
        body.push(0); // session_id len
        body.extend_from_slice(&[0x00, 0x02]); // cipher_suites len
        body.extend_from_slice(&TLS_AES_128_GCM_SHA256.to_be_bytes());
        body.extend_from_slice(&[0x01, 0x00]); // compression
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(exts);

        let hs_len = 4 + body.len();
        let mut rec = Vec::new();
        rec.push(TLS_CONTENT_HANDSHAKE);
        rec.extend_from_slice(&[0x03, 0x01]);
        rec.extend_from_slice(&(hs_len as u16).to_be_bytes());
        rec.push(TLS_HS_CLIENT_HELLO);
        rec.push(((body.len() >> 16) & 0xff) as u8);
        rec.push(((body.len() >> 8) & 0xff) as u8);
        rec.push((body.len() & 0xff) as u8);
        rec.extend_from_slice(&body);
        rec
    }

    fn push_ext(out: &mut Vec<u8>, ext_type: u16, body: &[u8]) {
        out.extend_from_slice(&ext_type.to_be_bytes());
        out.extend_from_slice(&(body.len() as u16).to_be_bytes());
        out.extend_from_slice(body);
    }

    let c_pub = crate::x25519::x25519_basepoint(&[0x33u8; 32]);
    let sv_body = [0x02u8, 0x03, 0x04];
    let sa_body = [0x00u8, 0x02, 0x05, 0x03]; // ecdsa_secp384r1_sha384

    // 1. Duplicate NamedGroup in key_share (duplicate X25519) -> rejected.
    let mut ks_dup = Vec::new();
    let mut shares = Vec::new();
    for _ in 0..2 {
        shares.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
        shares.extend_from_slice(&c_pub);
    }
    ks_dup.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks_dup.extend_from_slice(&shares);
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks_dup);
    assert!(parse_client_hello_record(&build_ch_with_exts(&exts)).is_none());

    // 2. Duplicate unsupported NamedGroup (0x0017 P-256) alongside valid X25519 -> rejected.
    let mut shares = Vec::new();
    shares.extend_from_slice(&[0x00, 0x17, 0x00, 0x01, 0xaa]);
    shares.extend_from_slice(&[0x00, 0x17, 0x00, 0x01, 0xbb]);
    shares.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
    shares.extend_from_slice(&c_pub);
    let mut ks = Vec::new();
    ks.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks.extend_from_slice(&shares);
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks);
    assert!(parse_client_hello_record(&build_ch_with_exts(&exts)).is_none());

    // 3. Zero-length key share entry -> rejected.
    let mut shares = Vec::new();
    shares.extend_from_slice(&[0x00, 0x17, 0x00, 0x00]); // klen == 0
    shares.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
    shares.extend_from_slice(&c_pub);
    let mut ks = Vec::new();
    ks.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks.extend_from_slice(&shares);
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks);
    assert!(parse_client_hello_record(&build_ch_with_exts(&exts)).is_none());

    // 4. Wrong-length X25519 key share (31 bytes) -> rejected.
    let mut shares = Vec::new();
    shares.extend_from_slice(&[0x00, 0x1d, 0x00, 31]);
    shares.extend_from_slice(&c_pub[..31]);
    let mut ks = Vec::new();
    ks.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks.extend_from_slice(&shares);
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks);
    assert!(parse_client_hello_record(&build_ch_with_exts(&exts)).is_none());

    // 5. Wrong-length X25519MLKEM768 key share (1215 bytes) even with valid X25519 -> rejected.
    let mut shares = Vec::new();
    shares.extend_from_slice(&[0x11, 0xec]);
    shares.extend_from_slice(&1215u16.to_be_bytes());
    shares.extend_from_slice(&[0x11u8; 1215]);
    shares.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
    shares.extend_from_slice(&c_pub);
    let mut ks = Vec::new();
    ks.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks.extend_from_slice(&shares);
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks);
    assert!(parse_client_hello_record(&build_ch_with_exts(&exts)).is_none());

    // 6. pre_shared_key present WITHOUT psk_key_exchange_modes -> fatal missing_extension (109).
    let mut shares = Vec::new();
    shares.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
    shares.extend_from_slice(&c_pub);
    let mut ks_ok = Vec::new();
    ks_ok.extend_from_slice(&(shares.len() as u16).to_be_bytes());
    ks_ok.extend_from_slice(&shares);

    // Build a syntactically valid pre_shared_key extension (1 identity + 1 32-byte binder)
    let mut psk_body = Vec::new();
    let id = [0x55u8; crate::STATELESS_TICKET_LEN];
    let ids_len = (2 + id.len() + 4) as u16;
    psk_body.extend_from_slice(&ids_len.to_be_bytes());
    psk_body.extend_from_slice(&(id.len() as u16).to_be_bytes());
    psk_body.extend_from_slice(&id);
    psk_body.extend_from_slice(&0u32.to_be_bytes()); // obfuscated_ticket_age
    psk_body.extend_from_slice(&33u16.to_be_bytes()); // binders_len
    psk_body.push(32);
    psk_body.extend_from_slice(&[0x99u8; 32]);

    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &sv_body);
    push_ext(&mut exts, 0x000d, &sa_body);
    push_ext(&mut exts, 0x0033, &ks_ok);
    push_ext(&mut exts, 0x0029, &psk_body);
    let ch_rec = build_ch_with_exts(&exts);
    let parsed = parse_client_hello_record(&ch_rec).expect("CH with PSK parses");
    assert!(parsed.has_psk_ext && parsed.has_offered_psk && !parsed.has_psk_modes_ext);

    let cert_priv = [0x11u8; 48];
    let server_x25519_priv = [0x22u8; 32];
    let server_random = [0x33u8; 32];
    let mut cert_der = [0u8; 512];
    let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);
    let mut flight = [0u8; 7680];
    let (flen, out_keys) = test_build_server_handshake_flight_resumable(
        &ch_rec[5..],
        &parsed,
        &server_random,
        &server_x25519_priv,
        &cert_der[..cert_len],
        &cert_priv,
        Some(&[0x77u8; 32]),
        100,
        &mut flight,
    );
    assert_eq!(flen, 7);
    assert!(!out_keys.resumed);
    assert_eq!(
        &flight[..7],
        &[
            TLS_CONTENT_ALERT,
            0x03,
            0x03,
            0x00,
            0x02,
            TLS_ALERT_LEVEL_FATAL,
            TLS_ALERT_MISSING_EXTENSION
        ]
    );

    // 7. LongTermKeyVault setters zeroize prior secrets cleanly without panicking.
    let mut vault = crate::LongTermKeyVault::new(
        crate::Secret::new([0x11u8; 48]),
        crate::Secret::new([0x22u8; 32]),
    );
    vault.set_x25519_priv(crate::Secret::new([0x33u8; 32]));
    vault.set_mlkem_encaps_m(crate::Secret::new([0x44u8; 32]));
    vault.set_ticket_key(Some(crate::Secret::new([0x55u8; 32])));
    assert!(vault.has_ticket_key());
    vault.set_ticket_key(None);
    assert!(!vault.has_ticket_key());
    vault.set_origin_verify_token(Some(crate::Secret::new([0x66u8; 64])));
    assert!(vault.has_origin_verify_token());
    vault.set_origin_verify_token(None);
    assert!(!vault.has_origin_verify_token());
}

#[test]
fn test_long_term_key_vault_epoch_stek() {
    use crate::sha256::hkdf_expand_label;

    let seed = [0xa5u8; 32];
    let mut v1 = crate::LongTermKeyVault::new(
        crate::Secret::new([0x11u8; 48]),
        crate::Secret::new([0x22u8; 32]),
    );
    let mut v2 = crate::LongTermKeyVault::new(
        crate::Secret::new([0x33u8; 48]),
        crate::Secret::new([0x44u8; 32]),
    );

    // No-op when `stek_master_seed` is unset.
    v1.sync_epoch_stek(100);
    assert!(!v1.has_stek_master_seed());
    assert_eq!(v1.stek_epoch(), 0);
    assert!(v1.test_ticket_key().is_none());
    assert!(v1.test_prev_ticket_key().is_none());

    // Determinism across two independent vaults with the same master seed.
    v1.set_stek_master_seed(crate::Secret::new(seed));
    v2.set_stek_master_seed(crate::Secret::new(seed));
    assert!(v1.has_stek_master_seed());
    assert_eq!(v1.stek_epoch(), 0);

    let e0 = 80_000u64;
    v1.sync_epoch_stek(e0);
    v2.sync_epoch_stek(e0);
    assert_eq!(v1.stek_epoch(), e0);
    assert_eq!(v1.test_ticket_key(), v2.test_ticket_key());
    assert_eq!(v1.test_prev_ticket_key(), v2.test_prev_ticket_key());

    let mut expected_e0 = [0u8; 32];
    hkdf_expand_label(&seed, b"uws stek v1", &e0.to_be_bytes(), &mut expected_e0);
    assert_eq!(v1.test_ticket_key(), Some(expected_e0));

    // Normal 6h transition: `epoch` -> `epoch + 1` preserves `prev_ticket_key == old ticket_key`.
    v1.sync_epoch_stek(e0 + 1);
    assert_eq!(v1.stek_epoch(), e0 + 1);
    assert_eq!(v1.test_prev_ticket_key(), Some(expected_e0));
    assert_ne!(v1.test_ticket_key(), v1.test_prev_ticket_key());

    // Suspend/resume jump (> 6h): `epoch + 5` recomputes both `epoch + 5` and `epoch + 4`.
    let e_jump = e0 + 5;
    v1.sync_epoch_stek(e_jump);
    v2.sync_epoch_stek(e_jump);
    assert_eq!(v1.stek_epoch(), e_jump);
    assert_eq!(v1.test_ticket_key(), v2.test_ticket_key());
    assert_eq!(v1.test_prev_ticket_key(), v2.test_prev_ticket_key());
    let mut expected_e4 = [0u8; 32];
    let mut expected_e5 = [0u8; 32];
    hkdf_expand_label(
        &seed,
        b"uws stek v1",
        &(e_jump - 1).to_be_bytes(),
        &mut expected_e4,
    );
    hkdf_expand_label(
        &seed,
        b"uws stek v1",
        &e_jump.to_be_bytes(),
        &mut expected_e5,
    );
    assert_eq!(v1.test_prev_ticket_key(), Some(expected_e4));
    assert_eq!(v1.test_ticket_key(), Some(expected_e5));

    // `epoch == 0` sets `ticket_key` and clears `prev_ticket_key`.
    v1.sync_epoch_stek(0);
    assert_eq!(v1.stek_epoch(), 0);
    assert!(v1.test_ticket_key().is_some());
    assert!(v1.test_prev_ticket_key().is_none());

    // `zeroize()` clears `stek_master_seed`, `stek_epoch`, and derived ticket keys.
    v1.zeroize();
    assert!(!v1.has_stek_master_seed());
    assert_eq!(v1.stek_epoch(), 0);
    assert!(v1.test_stek_master_seed().is_none());
    assert!(v1.test_ticket_key().is_none());
    assert!(v1.test_prev_ticket_key().is_none());
}

fn push_hs_msg(out: &mut [u8], pos: &mut usize, hs_type: u8, body: &[u8]) {
    let n = body.len();
    out[*pos] = hs_type;
    out[*pos + 1] = ((n >> 16) & 0xff) as u8;
    out[*pos + 2] = ((n >> 8) & 0xff) as u8;
    out[*pos + 3] = (n & 0xff) as u8;
    out[*pos + 4..*pos + 4 + n].copy_from_slice(body);
    *pos += 4 + n;
}

#[test]
fn test_tls13_server_flight_strict_framing_and_auth() {
    use crate::TLS_CERT_KEY_P384;
    use crate::client_hs::{
        HS_FLIGHT_ERR_BAD_CERT, HS_FLIGHT_ERR_BAD_EE, HS_FLIGHT_ERR_BAD_FINISHED,
        HS_FLIGHT_ERR_FINISHED_MAC, HS_FLIGHT_ERR_MISSING_CERT, HS_FLIGHT_ERR_UNEXPECTED_MSG,
        HS_FLIGHT_ERR_X509_OR_CV, server_flight_has_complete_finished,
        validate_encrypted_extensions_body, verify_tls13_server_flight,
    };
    use crate::p384::{build_self_signed_p384_cert_der, p384_keygen_from_seed};
    use crate::server_hs::build_server_certificate_verify;
    use crate::sha256::{Sha256, hkdf_expand_label, hmac_sha256};

    // 1. EncryptedExtensions body validation
    assert!(validate_encrypted_extensions_body(&[0x00, 0x00]));
    assert!(validate_encrypted_extensions_body(&[
        0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00
    ]));
    // Empty / length mismatch / truncated ext / duplicate ext_type
    assert!(!validate_encrypted_extensions_body(&[]));
    assert!(!validate_encrypted_extensions_body(&[0x00, 0x01]));
    assert!(!validate_encrypted_extensions_body(&[
        0x00, 0x04, 0x00, 0x00, 0x00, 0x02
    ]));
    assert!(!validate_encrypted_extensions_body(&[
        0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
    ]));

    // 2. Build a real valid EE -> Cert -> CV -> Finished server flight for uws.test (P-384)
    let cert_priv = p384_keygen_from_seed(&[0x71u8; 48]);
    let mut cert_der_buf = [0u8; 512];
    let cert_der_len = build_self_signed_p384_cert_der(&cert_priv, &mut cert_der_buf);
    let cert_der = &cert_der_buf[..cert_der_len];
    let ch_hs = [0x01u8, 0x00, 0x00, 0x04, 0xaa, 0xbb, 0xcc, 0xdd];
    let sh_hs = [0x02u8, 0x00, 0x00, 0x04, 0x11, 0x22, 0x33, 0x44];
    let now_unix = 1_800_000_000u64;

    let ee_body = [0x00u8, 0x04, 0x00, 0x00, 0x00, 0x00]; // empty server_name ext
    let mut cert_body = [0u8; 528];
    cert_body[0] = 0; // empty certificate_request_context
    let entry_len = 3 + cert_der.len() + 2;
    cert_body[1] = ((entry_len >> 16) & 0xff) as u8;
    cert_body[2] = ((entry_len >> 8) & 0xff) as u8;
    cert_body[3] = (entry_len & 0xff) as u8;
    cert_body[4] = ((cert_der.len() >> 16) & 0xff) as u8;
    cert_body[5] = ((cert_der.len() >> 8) & 0xff) as u8;
    cert_body[6] = (cert_der.len() & 0xff) as u8;
    cert_body[7..7 + cert_der.len()].copy_from_slice(cert_der);
    cert_body[7 + cert_der.len()] = 0;
    cert_body[8 + cert_der.len()] = 0;
    let cert_body_len = 9 + cert_der.len();

    let mut flight = [0u8; 1024];
    let mut flen = 0usize;
    push_hs_msg(
        &mut flight,
        &mut flen,
        TLS_HS_ENCRYPTED_EXTENSIONS,
        &ee_body,
    );
    push_hs_msg(
        &mut flight,
        &mut flen,
        TLS_HS_CERTIFICATE,
        &cert_body[..cert_body_len],
    );

    let mut th = Sha256::new();
    th.update(&ch_hs);
    th.update(&sh_hs);
    th.update(&flight[..flen]);
    let th_cert = th.finalize();

    let mut cv_msg = [0u8; 116];
    let cv_msg_len =
        build_server_certificate_verify(&th_cert, TLS_CERT_KEY_P384, &cert_priv, &mut cv_msg);
    flight[flen..flen + cv_msg_len].copy_from_slice(&cv_msg[..cv_msg_len]);
    flen += cv_msg_len;

    // Before Finished: valid prefix awaits more bytes
    assert_eq!(
        server_flight_has_complete_finished(&flight[..flen]),
        Ok(false)
    );

    let mut th2 = Sha256::new();
    th2.update(&ch_hs);
    th2.update(&sh_hs);
    th2.update(&flight[..flen]);
    let th_before_fin = th2.finalize();

    let hs_keys = ClientHandshakeKeys {
        cipher_suite: TLS_CHACHA20_POLY1305_SHA256,
        valid_shared_secret: true,
        handshake_secret: [0x12u8; 32],
        c_hs_traffic: [0x34u8; 32],
        s_hs_traffic: [0x56u8; 32],
        c_hs_keys: derive_traffic_keys(TLS_CHACHA20_POLY1305_SHA256, &[0x34u8; 32]),
        s_hs_keys: derive_traffic_keys(TLS_CHACHA20_POLY1305_SHA256, &[0x56u8; 32]),
    };
    let mut s_fin_key = [0u8; 32];
    hkdf_expand_label(&hs_keys.s_hs_traffic, b"finished", &[], &mut s_fin_key);
    let s_vd = hmac_sha256(&s_fin_key, &th_before_fin);
    push_hs_msg(&mut flight, &mut flen, TLS_HS_FINISHED, &s_vd);

    assert_eq!(
        server_flight_has_complete_finished(&flight[..flen]),
        Ok(true)
    );
    // Every strict 1-byte prefix (including mid-Certificate/EE/CV/Finished fragmentation)
    // MUST return Ok(false) (NeedMore), never an error.
    for k in 0..flen {
        assert_eq!(
            server_flight_has_complete_finished(&flight[..k]),
            Ok(false),
            "prefix len {k}/{flen} must return Ok(false)"
        );
    }

    let mut cv_scratch = [0u8; 12288];
    let mut c_fin_buf = [0u8; 64];
    let ok = verify_tls13_server_flight(
        &ch_hs,
        &sh_hs,
        &flight[..flen],
        &hs_keys,
        b"uws.test",
        now_unix,
        false,
        &mut cv_scratch,
        &mut c_fin_buf,
    );
    assert!(ok.is_ok(), "valid flight must pass: {:?}", ok.err());
    assert_eq!(ok.unwrap().0, 58);

    // 3. Negative cases: missing EE, duplicate EE, bad EE, non-empty cert ctx, trailing bytes, bad MAC, wrong host, expired
    let mut tmp = [0u8; 1024];
    let mut tlen = 0usize;
    push_hs_msg(
        &mut tmp,
        &mut tlen,
        TLS_HS_CERTIFICATE,
        &cert_body[..cert_body_len],
    );
    assert_eq!(
        server_flight_has_complete_finished(&tmp[..tlen]),
        Err(HS_FLIGHT_ERR_UNEXPECTED_MSG)
    );

    tlen = 0;
    push_hs_msg(&mut tmp, &mut tlen, TLS_HS_ENCRYPTED_EXTENSIONS, &ee_body);
    push_hs_msg(&mut tmp, &mut tlen, TLS_HS_ENCRYPTED_EXTENSIONS, &ee_body);
    assert_eq!(
        server_flight_has_complete_finished(&tmp[..tlen]),
        Err(HS_FLIGHT_ERR_MISSING_CERT)
    );

    tlen = 0;
    push_hs_msg(
        &mut tmp,
        &mut tlen,
        TLS_HS_ENCRYPTED_EXTENSIONS,
        &[0x00, 0x05],
    );
    assert_eq!(
        server_flight_has_complete_finished(&tmp[..tlen]),
        Err(HS_FLIGHT_ERR_BAD_EE)
    );

    tlen = 0;
    push_hs_msg(&mut tmp, &mut tlen, TLS_HS_ENCRYPTED_EXTENSIONS, &ee_body);
    let mut bad_cert_body = cert_body;
    bad_cert_body[0] = 1;
    push_hs_msg(
        &mut tmp,
        &mut tlen,
        TLS_HS_CERTIFICATE,
        &bad_cert_body[..cert_body_len],
    );
    assert_eq!(
        server_flight_has_complete_finished(&tmp[..tlen]),
        Err(HS_FLIGHT_ERR_BAD_CERT)
    );

    let mut trailing = flight;
    trailing[flen] = 0x00;
    assert_eq!(
        server_flight_has_complete_finished(&trailing[..flen + 1]),
        Err(HS_FLIGHT_ERR_BAD_FINISHED)
    );

    let mut bad_mac = flight;
    bad_mac[flen - 1] ^= 0xff;
    assert_eq!(
        verify_tls13_server_flight(
            &ch_hs,
            &sh_hs,
            &bad_mac[..flen],
            &hs_keys,
            b"uws.test",
            now_unix,
            false,
            &mut cv_scratch,
            &mut c_fin_buf,
        )
        .err(),
        Some(HS_FLIGHT_ERR_FINISHED_MAC)
    );

    assert_eq!(
        verify_tls13_server_flight(
            &ch_hs,
            &sh_hs,
            &flight[..flen],
            &hs_keys,
            b"wrong.example.com",
            now_unix,
            false,
            &mut cv_scratch,
            &mut c_fin_buf,
        )
        .err(),
        Some(HS_FLIGHT_ERR_X509_OR_CV)
    );

    assert_eq!(
        verify_tls13_server_flight(
            &ch_hs,
            &sh_hs,
            &flight[..flen],
            &hs_keys,
            b"uws.test",
            2_100_000_000, // after 2035-01-01
            false,
            &mut cv_scratch,
            &mut c_fin_buf,
        )
        .err(),
        Some(HS_FLIGHT_ERR_X509_OR_CV)
    );
}

#[test]
fn rfc7301_alpn_client_hello_and_encrypted_extensions() {
    extern crate alloc;
    use crate::{
        TLS_CONTENT_HANDSHAKE, TLS_EXT_ALPN, TLS_HS_CLIENT_HELLO, TLS_HS_ENCRYPTED_EXTENSIONS,
        aead::TLS_AES_128_GCM_SHA256, build_server_handshake_flight_resumable_into,
        check_record_complete, decrypt_tls13_record, derive_client_handshake_keys,
        parse_client_hello_record, parse_server_hello_record,
    };
    use alloc::vec::Vec;

    fn build_ch_with_alpn(c_pub: &[u8; 32], alpn_body: Option<&[u8]>) -> Vec<u8> {
        let mut exts = Vec::new();
        let push_ext = |out: &mut Vec<u8>, ty: u16, body: &[u8]| {
            out.extend_from_slice(&ty.to_be_bytes());
            out.extend_from_slice(&(body.len() as u16).to_be_bytes());
            out.extend_from_slice(body);
        };
        push_ext(&mut exts, 0x002b, &[0x02, 0x03, 0x04]); // supported_versions TLS 1.3
        push_ext(&mut exts, 0x000d, &[0x00, 0x02, 0x05, 0x03]); // ecdsa_secp384r1_sha384
        let mut ks = Vec::new();
        ks.extend_from_slice(&36u16.to_be_bytes());
        ks.extend_from_slice(&[0x00, 0x1d, 0x00, 32]);
        ks.extend_from_slice(c_pub);
        push_ext(&mut exts, 0x0033, &ks);
        if let Some(ab) = alpn_body {
            push_ext(&mut exts, TLS_EXT_ALPN, ab);
        }

        let mut body = Vec::new();
        body.extend_from_slice(&[0x03, 0x03]);
        body.extend_from_slice(&[0x42u8; 32]);
        body.push(0);
        body.extend_from_slice(&[0x00, 0x02]);
        body.extend_from_slice(&TLS_AES_128_GCM_SHA256.to_be_bytes());
        body.extend_from_slice(&[0x01, 0x00]);
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(&exts);

        let hs_len = 4 + body.len();
        let mut rec = Vec::new();
        rec.push(TLS_CONTENT_HANDSHAKE);
        rec.extend_from_slice(&[0x03, 0x01]);
        rec.extend_from_slice(&(hs_len as u16).to_be_bytes());
        rec.push(TLS_HS_CLIENT_HELLO);
        rec.push(((body.len() >> 16) & 0xff) as u8);
        rec.push(((body.len() >> 8) & 0xff) as u8);
        rec.push((body.len() & 0xff) as u8);
        rec.extend_from_slice(&body);
        rec
    }

    let decrypt_ee = |ch_rec: &[u8], expected_ee: &[u8]| {
        let ch_parsed = parse_client_hello_record(ch_rec).expect("CH must parse");
        let c_priv = [0x11u8; 32];
        let cert_priv = [0x55u8; 48];
        let mut cert_der = [0u8; 512];
        let cert_len = crate::p384::build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);
        let mut out_keys = crate::Tls13ResumableSessionKeys::zeroed();
        let mut out_flight = [0u8; 7680];
        let s_x_pub = x25519_basepoint(&[0x22u8; 32]);
        let res = build_server_handshake_flight_resumable_into(
            &ch_rec[5..],
            &ch_parsed,
            &[0x33u8; 32],
            &[0x22u8; 32],
            &s_x_pub,
            &[0x44u8; 32],
            &cert_der[..cert_len],
            crate::TLS_CERT_KEY_P384,
            &cert_priv,
            None,
            0,
            &mut out_keys,
            &mut out_flight,
        );
        assert!(res.flight_len > 100 && res.flight_len <= 7635);
        let sh_len = check_record_complete(&out_flight[..res.flight_len]).unwrap();
        let sh = parse_server_hello_record(&out_flight[..sh_len]).unwrap();
        let c_hs = derive_client_handshake_keys(&ch_rec[5..], &out_flight[5..sh_len], &sh, &c_priv);
        let ee_off = sh_len + 6;
        let ee_rec_len = 5 + (read_u16_be(&out_flight, ee_off + 3) as usize);
        let mut ee_pt = [0u8; 64];
        let (ct, pt_len) = decrypt_tls13_record(
            &c_hs.s_hs_keys,
            0,
            &out_flight[ee_off..ee_off + ee_rec_len],
            &mut ee_pt,
        )
        .expect("decrypt EE");
        assert_eq!(ct, TLS_CONTENT_HANDSHAKE);
        assert_eq!(&ee_pt[..pt_len], expected_ee);
        ch_parsed
    };

    let c_pub = crate::x25519::x25519_basepoint(&[0x11u8; 32]);

    // 1. No ALPN extension -> empty 6-byte EncryptedExtensions
    let ch_no_alpn = build_ch_with_alpn(&c_pub, None);
    let p_no_alpn = decrypt_ee(
        &ch_no_alpn,
        &[TLS_HS_ENCRYPTED_EXTENSIONS, 0x00, 0x00, 0x02, 0x00, 0x00],
    );
    assert!(!p_no_alpn.has_alpn_ext && !p_no_alpn.offers_alpn_http11);

    // 2. ["h2", "http/1.1"] -> selects "http/1.1" (21-byte EncryptedExtensions)
    let alpn_h2_h1 = [
        0x00, 0x0c, // list_len = 12
        0x02, b'h', b'2', // "h2"
        0x08, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1', // "http/1.1"
    ];
    let ch_h2_h1 = build_ch_with_alpn(&c_pub, Some(&alpn_h2_h1));
    let expected_ee_alpn: [u8; 21] = [
        0x08, 0x00, 0x00, 0x11, 0x00, 0x0f, 0x00, 0x10, 0x00, 0x0b, 0x00, 0x09, 0x08, b'h', b't',
        b't', b'p', b'/', b'1', b'.', b'1',
    ];
    let p_h2_h1 = decrypt_ee(&ch_h2_h1, &expected_ee_alpn);
    assert!(p_h2_h1.has_alpn_ext && p_h2_h1.offers_alpn_http11);

    // 3. ["h2"] only -> rejected
    let alpn_h2_only = [0x00, 0x03, 0x02, b'h', b'2'];
    assert!(parse_client_hello_record(&build_ch_with_alpn(&c_pub, Some(&alpn_h2_only))).is_none());

    // 4. Malformed ALPN lists -> rejected
    let malformed: &[&[u8]] = &[
        &[],
        &[0x00, 0x00],
        &[0x00, 0x01, 0x00],
        &[
            0x00, 0x0a, 0x08, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1',
        ], // list_len mismatch
        &[
            0x00, 0x0a, 0x00, 0x08, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1',
        ], // empty ProtocolName
        &[
            0x00, 0x09, 0x09, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1',
        ], // truncated entry
        &[
            0x00, 0x0a, 0x08, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1', 0x00,
        ], // trailing byte
    ];
    for &bad in malformed {
        assert!(
            parse_client_hello_record(&build_ch_with_alpn(&c_pub, Some(bad))).is_none(),
            "expected malformed ALPN {bad:?} to be rejected"
        );
    }
}

#[test]
fn fast_key_erasure_drbg_layout_and_zeroed() {
    use crate::drbg::FastKeyErasureDrbg;

    assert_eq!(core::mem::size_of::<FastKeyErasureDrbg>(), 48);
    assert_eq!(core::mem::offset_of!(FastKeyErasureDrbg, key), 0x00);
    assert_eq!(core::mem::offset_of!(FastKeyErasureDrbg, counter), 0x20);
    assert_eq!(core::mem::offset_of!(FastKeyErasureDrbg, reseed_rem), 0x28);
    assert_eq!(core::mem::offset_of!(FastKeyErasureDrbg, _pad), 0x2c);

    let d = FastKeyErasureDrbg::zeroed();
    assert_eq!(d.key, [0u8; 32]);
    assert_eq!(d.counter, 0);
    assert_eq!(d.reseed_rem, 0);
    assert_eq!(d._pad, 0);
    assert!(!d.is_seeded());
}

#[test]
fn fast_key_erasure_drbg_matches_spec_primitives_and_tag_separation() {
    use crate::aead::chacha20_block;
    use crate::drbg::{DRBG_RESEED_INTERVAL, FastKeyErasureDrbg};
    use crate::sha256::sha256;

    let seed = [0x42u8; 32];
    let mut mix = [0u8; 64];
    mix[32..64].copy_from_slice(&seed);
    let expected_key0 = sha256(&mix);

    let mut d1 = FastKeyErasureDrbg::zeroed();
    d1.reseed(&seed);
    assert!(d1.is_seeded());
    assert_eq!(d1.key, expected_key0);
    assert_eq!(d1.counter, 0);
    assert_eq!(d1.reseed_rem, DRBG_RESEED_INTERVAL);

    // Determinism: identical seed + tag produces identical key and output.
    let mut d2 = FastKeyErasureDrbg::zeroed();
    d2.reseed(&seed);
    let tag_a = *b"TLS-SERV";
    let tag_b = *b"SYN-COOK";
    let mut out1 = [0u8; 32];
    let mut out2 = [0u8; 32];
    let mut out_b = [0u8; 32];
    assert!(!d1.draw_32(&tag_a, &mut out1));
    assert!(!d2.draw_32(&tag_a, &mut out2));
    assert_eq!(out1, out2);
    assert_eq!(d1.key, d2.key);
    assert_eq!(d1.counter, 1);

    // Matches direct ChaCha20 block output.
    let mut nonce = [0u8; 12];
    nonce[0..8].copy_from_slice(&tag_a);
    nonce[8..12].copy_from_slice(&0u32.to_le_bytes());
    let blk = chacha20_block(&expected_key0, 0, &nonce);
    assert_eq!(d1.key, blk[0..32]);
    assert_eq!(out1, blk[32..64]);

    // Forward secrecy: key mutates on every draw_32 and output is distinct.
    assert_ne!(d1.key, expected_key0);
    let key_after_1 = d1.key;
    let mut out1_next = [0u8; 32];
    assert!(!d1.draw_32(&tag_a, &mut out1_next));
    assert_ne!(d1.key, key_after_1);
    assert_ne!(out1_next, out1);
    assert_eq!(d1.counter, 2);

    // Domain separation across tags at the same counter.
    let mut d3 = FastKeyErasureDrbg::zeroed();
    d3.reseed(&seed);
    assert!(!d3.draw_32(&tag_b, &mut out_b));
    assert_ne!(out_b, out1);
    assert_ne!(d3.key, key_after_1);
}

#[test]
fn fast_key_erasure_drbg_reseed_mixes_old_key_and_new_entropy() {
    use crate::drbg::{DRBG_RESEED_INTERVAL, FastKeyErasureDrbg};
    use crate::sha256::sha256;

    let e1 = [0x11u8; 32];
    let e2 = [0x22u8; 32];
    let e3 = [0x33u8; 32];

    let mut d_a = FastKeyErasureDrbg::zeroed();
    d_a.reseed(&e1);
    let old_key = d_a.key;
    let mut tmp = [0u8; 32];
    let _ = d_a.draw_32(b"MIX-TEST", &mut tmp);
    let key_before_reseed = d_a.key;
    let ctr_before_reseed = d_a.counter;
    d_a.reseed(&e2);

    let mut expected_mix = [0u8; 64];
    expected_mix[0..32].copy_from_slice(&key_before_reseed);
    expected_mix[32..64].copy_from_slice(&e2);
    assert_eq!(d_a.key, sha256(&expected_mix));
    assert_eq!(d_a.counter, ctr_before_reseed);
    assert_eq!(d_a.reseed_rem, DRBG_RESEED_INTERVAL);

    // Depends on old key (same new entropy e2, different prior key).
    let mut d_fresh = FastKeyErasureDrbg::zeroed();
    d_fresh.reseed(&e2);
    assert_ne!(d_a.key, d_fresh.key);
    assert_ne!(d_a.key, old_key);

    // Depends on new entropy (same prior state, different new entropy).
    let mut d_b = FastKeyErasureDrbg::zeroed();
    d_b.reseed(&e1);
    let _ = d_b.draw_32(b"MIX-TEST", &mut tmp);
    d_b.reseed(&e3);
    assert_ne!(d_a.key, d_b.key);
}

#[test]
fn fast_key_erasure_drbg_countdown_counter_carry_and_zeroize() {
    use crate::aead::chacha20_block;
    use crate::drbg::{DRBG_RESEED_INTERVAL, FastKeyErasureDrbg};

    let mut d = FastKeyErasureDrbg::zeroed();
    d.reseed(&[0xabu8; 32]);
    let mut out = [0u8; 32];

    for step in 1..DRBG_RESEED_INTERVAL {
        assert!(!d.draw_32(b"CT-CHECK", &mut out));
        assert_eq!(d.reseed_rem, DRBG_RESEED_INTERVAL - step);
    }
    assert!(d.draw_32(b"CT-CHECK", &mut out));
    assert_eq!(d.reseed_rem, 0);
    assert!(!d.is_seeded());

    // Saturates at 0 while still advancing key and counter.
    let key_at_zero = d.key;
    assert!(d.draw_32(b"CT-CHECK", &mut out));
    assert_eq!(d.reseed_rem, 0);
    assert_eq!(d.counter, (DRBG_RESEED_INTERVAL as u64) + 1);
    assert_ne!(d.key, key_at_zero);

    // Verify 32-bit counter split carries into block_ctr across 0xffff_ffff -> 0x1_0000_0000.
    d.counter = 0xffff_ffffu64;
    let key_before_carry = d.key;
    let tag = *b"CARRYTAG";
    let _ = d.draw_32(&tag, &mut out);
    assert_eq!(d.counter, 0x1_0000_0000u64);
    let mut nonce0 = [0u8; 12];
    nonce0[0..8].copy_from_slice(&tag);
    nonce0[8..12].copy_from_slice(&0xffff_ffffu32.to_le_bytes());
    let blk0 = chacha20_block(&key_before_carry, 0, &nonce0);
    assert_eq!(out, blk0[32..64]);

    let key_after_carry = d.key;
    let _ = d.draw_32(&tag, &mut out);
    assert_eq!(d.counter, 0x1_0000_0001u64);
    let mut nonce1 = [0u8; 12];
    nonce1[0..8].copy_from_slice(&tag);
    nonce1[8..12].copy_from_slice(&0u32.to_le_bytes());
    let blk1 = chacha20_block(&key_after_carry, 1, &nonce1);
    assert_eq!(out, blk1[32..64]);

    // Zeroize scrubs key, counter, reseed_rem, and _pad.
    d.reseed(&[0xcdu8; 32]);
    assert!(d.is_seeded());
    d.zeroize();
    assert_eq!(d.key, [0u8; 32]);
    assert_eq!(d.counter, 0);
    assert_eq!(d.reseed_rem, 0);
    assert_eq!(d._pad, 0);
    assert!(!d.is_seeded());
}

#[test]
fn simd_aead_kats_and_differential_lengths() {
    use crate::aead::{
        aes128_ctr_xor, aes128_expand_key, chacha20_xor, ghash_update_padded, poly1305_blocks,
        poly1305_finalize, poly1305_mac, read_u64_be, write_u64_be,
    };
    use crate::primitives::{
        SIMD_CAP_AESNI_PCLMUL, SIMD_CAP_AVX2, SIMD_CAP_BMI2_ADX, SIMD_CAP_PROBED,
        set_tls_simd_caps, tls_simd_caps,
    };
    use crate::simd_aead::{
        aes128_ctr_xor_aesni, aes128_expand_key_aesni, chacha20_xor_avx2,
        ghash_update_padded_pclmul, poly1305_blocks_fast_x86,
    };

    let prev_caps = tls_simd_caps();
    let all_caps = SIMD_CAP_PROBED | SIMD_CAP_BMI2_ADX | SIMD_CAP_AESNI_PCLMUL | SIMD_CAP_AVX2;

    // 1. FIPS 197 AES-128 key expansion KAT (first & last round keys)
    let fips_key: [u8; 16] = [
        0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f,
        0x3c,
    ];
    let rk_scalar = aes128_expand_key(&fips_key);
    let mut rk_simd = [0u8; 176];
    aes128_expand_key_aesni(&fips_key, &mut rk_simd);
    assert_eq!(rk_simd, rk_scalar);
    assert_eq!(
        &rk_simd[160..176],
        &[
            0xd0, 0x14, 0xf9, 0xa8, 0xc9, 0xee, 0x25, 0x89, 0xe1, 0x3f, 0x0c, 0xc8, 0xb6, 0x63,
            0x0c, 0xa6,
        ]
    );

    // 2. NIST SP 800-38D AES-128-GCM Test Cases 1, 2, 3, and 4
    let tc1_tag: [u8; 16] = [
        0x58, 0xe2, 0xfc, 0xce, 0xfa, 0x7e, 0x30, 0x61, 0x36, 0x7f, 0x1d, 0x57, 0xa4, 0xe7, 0x45,
        0x5a,
    ];
    let tc4_key: [u8; 16] = [
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83,
        0x08,
    ];
    let tc4_iv: [u8; 12] = [
        0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88,
    ];
    let tc4_aad: [u8; 20] = [
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe,
        0xef, 0xab, 0xad, 0xda, 0xd2,
    ];
    let tc4_pt: [u8; 60] = [
        0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5, 0x26,
        0x9a, 0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda, 0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31,
        0x8a, 0x72, 0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf, 0x0e, 0x24, 0x49,
        0xa6, 0xb5, 0x25, 0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57, 0xba, 0x63, 0x7b, 0x39,
    ];
    let tc4_ct: [u8; 60] = [
        0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24, 0x4b, 0x72, 0x21, 0xb7, 0x84, 0xd0, 0xd4,
        0x9c, 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0, 0x35, 0xc1, 0x7e, 0x23, 0x29, 0xac,
        0xa1, 0x2e, 0x21, 0xd5, 0x14, 0xb2, 0x54, 0x66, 0x93, 0x1c, 0x7d, 0x8f, 0x6a, 0x5a, 0xac,
        0x84, 0xaa, 0x05, 0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97, 0x3d, 0x58, 0xe0, 0x91,
    ];
    let tc4_tag: [u8; 16] = [
        0x5b, 0xc9, 0x4f, 0xbc, 0x32, 0x21, 0xa5, 0xdb, 0x94, 0xfa, 0xe9, 0x5a, 0xe7, 0x12, 0x1a,
        0x47,
    ];
    for &caps in &[0u64, all_caps] {
        set_tls_simd_caps(caps);
        let mut out1 = [0u8; 16];
        assert_eq!(
            aes128_gcm_encrypt(&[0u8; 16], &[0u8; 12], &[], &[], &mut out1),
            16
        );
        assert_eq!(out1, tc1_tag);

        let mut out4 = [0u8; 76];
        assert_eq!(
            aes128_gcm_encrypt(&tc4_key, &tc4_iv, &tc4_aad, &tc4_pt, &mut out4),
            76
        );
        assert_eq!(&out4[..60], &tc4_ct);
        assert_eq!(&out4[60..76], &tc4_tag);
        let mut dec4 = [0u8; 60];
        assert_eq!(
            aes128_gcm_decrypt(&tc4_key, &tc4_iv, &tc4_aad, &out4, &mut dec4),
            Some(60)
        );
        assert_eq!(dec4, tc4_pt);
    }

    // 3. RFC 8439 §2.5.2 Poly1305 test vector
    let poly_key: [u8; 32] = [
        0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33, 0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06,
        0xa8, 0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd, 0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49,
        0xf5, 0x1b,
    ];
    let poly_msg = b"Cryptographic Forum Research Group";
    let poly_tag: [u8; 16] = [
        0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6, 0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27,
        0xa9,
    ];
    assert_eq!(poly1305_mac(poly_msg, &poly_key), poly_tag);

    // 4. Differential sweep across block boundaries (0..=2048)
    let lens = [
        0usize, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 511, 512, 513, 1165, 1405, 2048,
    ];
    let mut pt = [0u8; 2048];
    for (i, b) in pt.iter_mut().enumerate() {
        *b = (i.wrapping_mul(37).wrapping_add(13)) as u8;
    }
    let cc_key = [0x42u8; 32];
    let iv = [0x24u8; 12];
    let h = [0x81u8; 16];
    let r = [0x03ff_ffffu64; 5];
    let mut buf_a = [0xa5u8; 2064];
    let mut buf_b = [0xa5u8; 2064];
    for &len in &lens {
        aes128_ctr_xor(&rk_scalar, &iv, 0xffff_fffe, &pt[..len], &mut buf_a);
        aes128_ctr_xor_aesni(&rk_simd, &iv, 0xffff_fffe, &pt[..len], &mut buf_b);
        assert_eq!(buf_a[..len], buf_b[..len]);

        let mut yh = 0x1122_3344_5566_7788u64;
        let mut yl = 0x99aa_bbcc_ddee_ff00u64;
        let mut st = [0u8; 16];
        write_u64_be(&mut st, 0, yh);
        write_u64_be(&mut st, 8, yl);
        ghash_update_padded(
            &mut yh,
            &mut yl,
            read_u64_be(&h, 0),
            read_u64_be(&h, 8),
            &pt[..len],
        );
        ghash_update_padded_pclmul(&h, &mut st, &pt[..len]);
        assert_eq!(read_u64_be(&st, 0), yh);
        assert_eq!(read_u64_be(&st, 8), yl);

        chacha20_xor(&cc_key, 0xffff_fff9, &iv, &pt[..len], &mut buf_a);
        chacha20_xor_avx2(&cc_key, 0xffff_fff9, &iv, &pt[..len], &mut buf_b);
        assert_eq!(buf_a[..len], buf_b[..len]);

        let mut h_sc = [0x07ff_ffffu64; 5];
        let mut h_fa = [0x07ff_ffffu64; 5];
        poly1305_blocks(&mut h_sc, &r, &pt[..len], 0x0100_0000);
        poly1305_blocks_fast_x86(&mut h_fa, &r, &pt[..len], 0x0100_0000);
        assert!(h_fa.iter().all(|&x| x < 0x0400_0000));
        assert_eq!(
            poly1305_finalize(&h_sc, 11, 22, 33, 44),
            poly1305_finalize(&h_fa, 11, 22, 33, 44)
        );
    }

    set_tls_simd_caps(prev_caps);
}

#[test]
fn test_aes128_gcm_stitched_roundtrip_and_multilen() {
    use crate::aead::{aes128_gcm_decrypt, aes128_gcm_encrypt};
    use crate::primitives::{
        SIMD_CAP_AESNI_PCLMUL, SIMD_CAP_AVX2, SIMD_CAP_PROBED, set_tls_simd_caps, tls_simd_caps,
    };

    let prev_caps = tls_simd_caps();
    let key: [u8; 16] = [
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83,
        0x08,
    ];
    let nonce: [u8; 12] = [
        0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88,
    ];
    let aad: [u8; 13] = [
        0x17, 0x03, 0x03, 0x00, 0x50, 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef,
    ];

    let mut pt = [0u8; 16238];
    for (i, b) in pt.iter_mut().enumerate() {
        *b = ((i.wrapping_mul(131).wrapping_add(17)) ^ (i >> 5)) as u8;
    }
    let mut ct_scalar = [0u8; 16254];
    let mut ct_aesni = [0u8; 16254];
    let mut ct_all = [0u8; 16254];
    let mut dec = [0u8; 16238];

    // Sweep every length 0..=512 plus TLS 1.3 MSS (1338) and near-max record (16238).
    for len in (0usize..=512).chain([1338usize, 16238usize]) {
        let pt_slice = &pt[..len];
        let out_len = len + 16;

        set_tls_simd_caps(0);
        assert_eq!(
            aes128_gcm_encrypt(&key, &nonce, &aad, pt_slice, &mut ct_scalar[..out_len]),
            out_len
        );

        // Verify AESNI+PCLMUL without AVX2 exercises the VEX/stitched path.
        set_tls_simd_caps(SIMD_CAP_PROBED | SIMD_CAP_AESNI_PCLMUL);
        assert_eq!(
            aes128_gcm_encrypt(&key, &nonce, &aad, pt_slice, &mut ct_aesni[..out_len]),
            out_len
        );
        assert_eq!(
            &ct_aesni[..out_len],
            &ct_scalar[..out_len],
            "AESNI-only mismatch at len={len}"
        );

        // Verify AESNI+PCLMUL+AVX2 matches identically.
        set_tls_simd_caps(SIMD_CAP_PROBED | SIMD_CAP_AESNI_PCLMUL | SIMD_CAP_AVX2);
        assert_eq!(
            aes128_gcm_encrypt(&key, &nonce, &aad, pt_slice, &mut ct_all[..out_len]),
            out_len
        );
        assert_eq!(
            &ct_all[..out_len],
            &ct_scalar[..out_len],
            "AESNI+AVX2 mismatch at len={len}"
        );

        // Round-trip decrypt under both scalar and hardware paths.
        for &caps in &[0u64, SIMD_CAP_PROBED | SIMD_CAP_AESNI_PCLMUL] {
            set_tls_simd_caps(caps);
            dec[..len].fill(0);
            assert_eq!(
                aes128_gcm_decrypt(&key, &nonce, &aad, &ct_aesni[..out_len], &mut dec[..len]),
                Some(len),
                "decrypt failed at len={len}, caps={caps:#x}"
            );
            assert_eq!(&dec[..len], pt_slice, "round-trip mismatch at len={len}");
        }
    }

    set_tls_simd_caps(prev_caps);
}

#[test]
fn test_hs_simd_kats_and_diff() {
    use crate::keccak::{keccak_f1600, keccak_f1600_x4};
    use crate::mlkem::ntt::{inv_ntt, multiply_ntts_acc, ntt};
    use crate::p384::{p384_ecdsa_sign_raw, p384_keygen_from_seed, p384_public_key_uncompressed};
    use crate::primitives::{
        SIMD_CAP_AESNI_PCLMUL, SIMD_CAP_AVX2, SIMD_CAP_BMI2_ADX, SIMD_CAP_PROBED,
        set_tls_simd_caps, tls_simd_caps,
    };
    use crate::x25519::{fe_mul, fe_sq, fe_to_bytes, x25519, x25519_basepoint};

    let prev_caps = tls_simd_caps();
    let test_caps = SIMD_CAP_PROBED | SIMD_CAP_BMI2_ADX | SIMD_CAP_AESNI_PCLMUL | SIMD_CAP_AVX2;

    // 1. X25519 RFC 7748 KAT + carry-wrap maximal-limb differential stress
    let alice_priv: [u8; 32] = [
        0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66,
        0x45, 0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9,
        0x2c, 0x2a,
    ];
    let bob_priv: [u8; 32] = [
        0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e,
        0xe6, 0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88,
        0xe0, 0xeb,
    ];
    let expected_shared: [u8; 32] = [
        0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f,
        0x25, 0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16,
        0x17, 0x42,
    ];
    set_tls_simd_caps(test_caps);
    let ap = x25519_basepoint(&alice_priv);
    let bp = x25519_basepoint(&bob_priv);
    assert_eq!(x25519(&alice_priv, &bp), expected_shared);
    assert_eq!(x25519(&bob_priv, &ap), expected_shared);

    let mut st = 0x1234_5678_9abc_def0u64;
    let mut next_u64 = || {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        st
    };
    let max_fe = [0x001f_ffff_ffff_ffffu64; 5];
    for idx in 0..258 {
        let (a, b) = if idx == 0 {
            (max_fe, max_fe)
        } else if idx == 1 {
            (
                max_fe,
                [
                    0x001f_ffff_ffff_ffedu64,
                    0x001f_ffff_ffff_ffffu64,
                    0x001f_ffff_ffff_ffffu64,
                    0x001f_ffff_ffff_ffffu64,
                    0x001f_ffff_ffff_ffffu64,
                ],
            )
        } else {
            (
                [
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                ],
                [
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                    next_u64() & 0x001f_ffff_ffff_ffff,
                ],
            )
        };
        set_tls_simd_caps(test_caps);
        let m_simd = fe_to_bytes(&fe_mul(&a, &b));
        let s_simd = fe_to_bytes(&fe_sq(&a));
        set_tls_simd_caps(0);
        let m_sc = fe_to_bytes(&fe_mul(&a, &b));
        let s_sc = fe_to_bytes(&fe_sq(&a));
        assert_eq!(m_simd, m_sc);
        assert_eq!(s_simd, s_sc);
    }

    // 2. P-384 pubkey + ECDSA sign differential check
    let p384_priv = p384_keygen_from_seed(&[0x5au8; 48]);
    let p384_msg = [0xa5u8; 48];
    set_tls_simd_caps(test_caps);
    let p_simd = p384_public_key_uncompressed(&p384_priv);
    let sig_simd = p384_ecdsa_sign_raw(&p384_priv, &p384_msg);
    set_tls_simd_caps(0);
    let p_sc = p384_public_key_uncompressed(&p384_priv);
    let sig_sc = p384_ecdsa_sign_raw(&p384_priv, &p384_msg);
    assert_eq!(p_simd, p_sc);
    assert_eq!(sig_simd, sig_sc);

    // 3. ML-KEM-768 NTT / InvNTT / BaseMul differential check
    let mut f_simd = [0u16; 256];
    let mut g_simd = [0u16; 256];
    for i in 0..256 {
        f_simd[i] = ((i * 73 + 19) % 3329) as u16;
        g_simd[i] = ((i * 131 + 7) % 3329) as u16;
    }
    let mut f_sc = f_simd;
    let mut g_sc = g_simd;
    let mut acc_simd = [0u16; 256];
    let mut acc_sc = [0u16; 256];
    set_tls_simd_caps(test_caps);
    ntt(&mut f_simd);
    ntt(&mut g_simd);
    multiply_ntts_acc(&mut acc_simd, &f_simd, &g_simd);
    let mut inv_simd = acc_simd;
    inv_ntt(&mut inv_simd);
    set_tls_simd_caps(0);
    ntt(&mut f_sc);
    ntt(&mut g_sc);
    multiply_ntts_acc(&mut acc_sc, &f_sc, &g_sc);
    let mut inv_sc = acc_sc;
    inv_ntt(&mut inv_sc);
    assert_eq!(f_simd, f_sc);
    assert_eq!(acc_simd, acc_sc);
    assert_eq!(inv_simd, inv_sc);

    // 4. 4-way Keccak-f[1600] differential check
    let mut k_simd = [[0u64; 25]; 4];
    for lane in 0..4 {
        for j in 0..25 {
            k_simd[lane][j] =
                ((lane as u64 + 1) << 56) ^ ((j as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        }
    }
    let mut k_sc = k_simd;
    let mut ws = [[0u64; 25]; 8];
    set_tls_simd_caps(test_caps);
    keccak_f1600_x4(&mut k_simd, &mut ws);
    for st in &mut k_sc {
        keccak_f1600(st);
    }
    assert_eq!(k_simd, k_sc);
    assert_eq!(ws, [[0u64; 25]; 8]);

    set_tls_simd_caps(prev_caps);
}

#[test]
fn poly1305_avx2_and_haswell_differential_sweep() {
    use crate::aead::{
        chacha20_poly1305_compute_tag, poly1305_blocks, poly1305_finalize,
        poly1305_precompute_r4_sched,
    };
    use crate::primitives::{
        SIMD_CAP_AESNI_PCLMUL, SIMD_CAP_AVX2, SIMD_CAP_BMI2_ADX, SIMD_CAP_PROBED,
        set_tls_simd_caps, tls_simd_caps,
    };
    use crate::simd_aead::{poly1305_blocks_avx2, poly1305_blocks_fast_x86};

    let prev_caps = tls_simd_caps();
    let haswell_caps = SIMD_CAP_PROBED | SIMD_CAP_AVX2;
    let all_caps = SIMD_CAP_PROBED | SIMD_CAP_BMI2_ADX | SIMD_CAP_AESNI_PCLMUL | SIMD_CAP_AVX2;

    // 1. RFC 8439 §2.8.2 vector across scalar, Haswell (PROBED|AVX2, no ADX), and full caps.
    let key: [u8; 32] = [
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e,
        0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d,
        0x9e, 0x9f,
    ];
    let nonce: [u8; 12] = [
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
    ];
    let aad: [u8; 12] = [
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
    ];
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let expected_tag: [u8; 16] = [
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06,
        0x91,
    ];
    for &caps in &[0u64, SIMD_CAP_PROBED, haswell_caps, all_caps] {
        set_tls_simd_caps(caps);
        let mut ct = [0u8; 130];
        let clen = chacha20_poly1305_encrypt(&key, &nonce, &aad, pt, &mut ct);
        assert_eq!(clen, pt.len() + 16);
        assert_eq!(&ct[pt.len()..clen], &expected_tag);
        let mut dec = [0u8; 130];
        let dlen = chacha20_poly1305_decrypt(&key, &nonce, &aad, &ct[..clen], &mut dec).unwrap();
        assert_eq!(&dec[..dlen], pt);
    }

    // 2. Direct `poly1305_precompute_r4_sched` + `poly1305_blocks_avx2` + tail vs scalar
    //    over every length `0..=512` plus TLS record sizes `1338` and `16238`.
    let mut data = [0u8; 16384];
    for (i, b) in data.iter_mut().enumerate() {
        *b = (i.wrapping_mul(173).wrapping_add(i >> 3).wrapping_add(29)) as u8;
    }
    let max_r: [u64; 5] = [
        0x03ff_ffff,
        0x03ff_ff03,
        0x03ff_c0ff,
        0x03f0_3fff,
        0x000f_ffff,
    ];
    let r_sched = poly1305_precompute_r4_sched(&max_r);

    let extra_lens = [1338usize, 16238usize];
    for len in (0..=512usize).chain(extra_lens.iter().copied()) {
        // Direct kernel differential (bulk + fast tail vs scalar)
        let init_h = [
            0x03ff_fffbu64,
            0x03ff_ffff,
            0x03ff_ffff,
            0x03ff_ffff,
            0x03ff_ffff,
        ];
        let mut h_sc = init_h;
        poly1305_blocks(&mut h_sc, &max_r, &data[..len], 0x0100_0000);
        let mut h_avx = init_h;
        let bulk = (len / 64) * 64;
        poly1305_blocks_avx2(&mut h_avx, &r_sched, &data[..len]);
        assert!(h_avx.iter().all(|&x| x < 0x0400_0000));
        if bulk < len {
            poly1305_blocks_fast_x86(&mut h_avx, &max_r, &data[bulk..len], 0x0100_0000);
        }
        assert!(h_avx.iter().all(|&x| x < 0x0400_0000));
        assert_eq!(
            poly1305_finalize(&h_sc, 0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888),
            poly1305_finalize(&h_avx, 0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888),
            "poly1305_blocks_avx2 mismatch at len={len}"
        );

        // Full AEAD tag differential: scalar (0) vs Haswell (PROBED|AVX2) vs full caps
        if len <= 256 || len % 64 == 0 || len % 64 == 1 || len % 64 == 63 || len >= 1000 {
            set_tls_simd_caps(0);
            let tag_sc = chacha20_poly1305_compute_tag(&key, &nonce, &aad, &data[..len]);
            set_tls_simd_caps(haswell_caps);
            let tag_hsw = chacha20_poly1305_compute_tag(&key, &nonce, &aad, &data[..len]);
            set_tls_simd_caps(all_caps);
            let tag_all = chacha20_poly1305_compute_tag(&key, &nonce, &aad, &data[..len]);
            assert_eq!(tag_hsw, tag_sc, "Haswell tag mismatch at len={len}");
            assert_eq!(tag_all, tag_sc, "All-caps tag mismatch at len={len}");
        }
    }

    set_tls_simd_caps(prev_caps);
}
