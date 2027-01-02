use crate::Result;
use crate::util::alloc_boxed_net_state;

// ---------------------------------------------------------------------------
// Release-Mode Single-Core Cryptographic & Unikernel Throughput Benchmarks
// ---------------------------------------------------------------------------

fn run_bench<F: FnMut()>(name: &str, iters: u32, mut f: F) -> f64 {
    for _ in 0..5.min(iters) {
        f();
    }
    let t0 = std::time::Instant::now();
    for _ in 0..iters {
        f();
    }
    let secs = t0.elapsed().as_secs_f64();
    let us_per_op = (secs * 1e6) / (iters as f64);
    let ops_per_sec = (iters as f64) / secs;
    println!("{name:<48} {us_per_op:>8.2} us/op  ({ops_per_sec:>10.0} ops/s)");
    us_per_op
}

fn run_aead_throughput_bench<F: FnMut()>(name: &str, iters: u32, pt_len: usize, mut f: F) -> f64 {
    let us_per_op = run_bench(name, iters, &mut f);
    let mib_s = ((pt_len as f64) / (1024.0 * 1024.0)) / (us_per_op * 1e-6);
    let gbps = ((pt_len as f64) * 8.0) / (us_per_op * 1e3);
    println!("  -> throughput: {mib_s:>10.1} MiB/s  ({gbps:>6.2} Gbps)");
    us_per_op
}

fn init_host_simd_caps() -> u64 {
    #[cfg(target_arch = "x86_64")]
    {
        use uws_tls::primitives::{
            SIMD_CAP_AESNI_PCLMUL, SIMD_CAP_AVX2, SIMD_CAP_BMI2_ADX, SIMD_CAP_PROBED,
        };
        let mut caps = SIMD_CAP_PROBED;
        if std::is_x86_feature_detected!("bmi2") && std::is_x86_feature_detected!("adx") {
            caps |= SIMD_CAP_BMI2_ADX;
        }
        if std::is_x86_feature_detected!("ssse3")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("aes")
            && std::is_x86_feature_detected!("pclmulqdq")
        {
            caps |= SIMD_CAP_AESNI_PCLMUL;
        }
        if std::is_x86_feature_detected!("ssse3")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("avx")
            && std::is_x86_feature_detected!("avx2")
        {
            caps |= SIMD_CAP_AVX2;
        }
        uws_tls::set_tls_simd_caps(caps);
        caps
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        uws_tls::set_tls_simd_caps(0);
        0
    }
}

pub(crate) fn bench() -> Result {
    use std::hint::black_box;
    use uws_content_format::{Content, EncodeEntry, encode};
    use uws_net::{
        EthFrame, Ipv4Packet, PHASE_BOUND, TCP_ACK, TCP_PSH, TCP_SYN, TcpSegment, TlsServerConfig,
        write_tcp_ipv4_frame,
    };
    use uws_tls::aead::{
        TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256, aes128_gcm_encrypt,
        chacha20_poly1305_encrypt,
    };
    use uws_tls::p256::p256_ecdsa_verify_der;
    use uws_tls::p384::{build_self_signed_p384_cert_der, p384_ecdsa_sign_der};
    use uws_tls::record::derive_traffic_keys;
    use uws_tls::sha256::{Sha256, sha256};
    use uws_tls::x25519::{x25519, x25519_basepoint};
    use uws_tls::{
        STATELESS_TICKET_LEN, TLS_CERT_KEY_P384, TLS_CONTENT_APPLICATION_DATA,
        TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE, TLS_EXT_PRE_SHARED_KEY,
        TLS_EXT_PSK_KEY_EXCHANGE_MODES, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519,
        TLS_HS_CLIENT_HELLO, TLS_HS_FINISHED, TLS_PSK_DHE_KE, Tls13ResumableSessionKeys,
        build_client_hello_record, build_server_handshake_flight_resumable_into,
        check_record_complete, compute_psk_binder, decrypt_tls13_record,
        derive_client_handshake_keys, encrypt_tls13_record, parse_client_hello_record,
        parse_server_hello_record, seal_resumption_ticket,
        verify_server_finished_and_derive_app_keys, write_u16_be,
    };

    if cfg!(debug_assertions) {
        eprintln!(
            "warning: running `xtask bench` in debug profile; re-run with `cargo run --release -p xtask -- bench` for release numbers!"
        );
    }

    // Known-good static P-256 verification vector (priv = [0x33; 32], msg_hash = [0xaa; 32]).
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
    if !p256_ecdsa_verify_der(&pub_key, &msg_hash, &sig_der) {
        return Err("bench self-check failed: p256_ecdsa_verify_der".into());
    }

    let priv_scalar = [0x42u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = build_self_signed_p384_cert_der(&priv_scalar, &mut cert_der);

    let client_x25519_priv = [0x11u8; 32];
    let client_x25519_pub = x25519_basepoint(&client_x25519_priv);
    let server_x25519_priv = [0x22u8; 32];
    let server_random = [0x33u8; 32];
    let ticket_key = [0x7au8; 32];
    let cur_epoch = 1_792_000_000u32;

    let mut ch_rec = [0u8; 256];
    let ch_rec_len = build_client_hello_record(
        b"example.com",
        &[0x55u8; 32],
        &[0x66u8; 32],
        &client_x25519_pub,
        true,
        &mut ch_rec,
    );
    let ch_parsed =
        parse_client_hello_record(&ch_rec[..ch_rec_len]).ok_or("parse full ClientHello")?;
    let ch_hs = &ch_rec[5..ch_rec_len];

    // Build a valid stateless PSK+DHE ClientHello for resumption benchmarking.
    let resumption_psk = [0xa5u8; 32];
    let mut ticket = [0u8; STATELESS_TICKET_LEN];
    seal_resumption_ticket(
        &ticket_key,
        &[0x19u8; 12],
        &resumption_psk,
        &mut ticket,
        TLS_CHACHA20_POLY1305_SHA256,
        cur_epoch - 10,
    );
    let mut ch_psk = [0u8; 512];
    let mut pos = 9usize;
    ch_psk[pos] = 0x03;
    ch_psk[pos + 1] = 0x03;
    pos += 2;
    ch_psk[pos..pos + 32].copy_from_slice(&[0x99u8; 32]);
    pos += 32;
    ch_psk[pos] = 32;
    pos += 1;
    ch_psk[pos..pos + 32].copy_from_slice(&[0xaau8; 32]);
    pos += 32;
    write_u16_be(&mut ch_psk, pos, 2);
    write_u16_be(&mut ch_psk, pos + 2, TLS_CHACHA20_POLY1305_SHA256);
    pos += 4;
    ch_psk[pos] = 1;
    ch_psk[pos + 1] = 0;
    pos += 2;
    let exts_len_off = pos;
    pos += 2;
    let exts_start = pos;
    write_u16_be(&mut ch_psk, pos, TLS_EXT_SUPPORTED_VERSIONS);
    write_u16_be(&mut ch_psk, pos + 2, 3);
    ch_psk[pos + 4] = 2;
    write_u16_be(&mut ch_psk, pos + 5, 0x0304);
    pos += 7;
    write_u16_be(&mut ch_psk, pos, TLS_EXT_KEY_SHARE);
    write_u16_be(&mut ch_psk, pos + 2, 38);
    write_u16_be(&mut ch_psk, pos + 4, 36);
    write_u16_be(&mut ch_psk, pos + 6, TLS_GROUP_X25519);
    write_u16_be(&mut ch_psk, pos + 8, 32);
    ch_psk[pos + 10..pos + 42].copy_from_slice(&client_x25519_pub);
    pos += 42;
    write_u16_be(&mut ch_psk, pos, TLS_EXT_PSK_KEY_EXCHANGE_MODES);
    write_u16_be(&mut ch_psk, pos + 2, 2);
    ch_psk[pos + 4] = 1;
    ch_psk[pos + 5] = TLS_PSK_DHE_KE;
    pos += 6;
    write_u16_be(&mut ch_psk, pos, TLS_EXT_PRE_SHARED_KEY);
    write_u16_be(&mut ch_psk, pos + 2, 113);
    pos += 4;
    write_u16_be(&mut ch_psk, pos, 76);
    write_u16_be(&mut ch_psk, pos + 2, STATELESS_TICKET_LEN as u16);
    ch_psk[pos + 4..pos + 4 + STATELESS_TICKET_LEN].copy_from_slice(&ticket);
    pos += 2 + 76;
    let binders_off = pos;
    write_u16_be(&mut ch_psk, pos, 33);
    ch_psk[pos + 2] = 32;
    let binder_val_off = pos + 3;
    pos += 2 + 33;
    let exts_len = pos - exts_start;
    write_u16_be(&mut ch_psk, exts_len_off, exts_len as u16);
    let hs_psk_len = pos - 5;
    let body_psk_len = hs_psk_len - 4;
    ch_psk[0] = TLS_CONTENT_HANDSHAKE;
    ch_psk[1] = 0x03;
    ch_psk[2] = 0x01;
    write_u16_be(&mut ch_psk, 3, hs_psk_len as u16);
    ch_psk[5] = TLS_HS_CLIENT_HELLO;
    ch_psk[6] = 0x00;
    ch_psk[7] = ((body_psk_len >> 8) & 0xff) as u8;
    ch_psk[8] = (body_psk_len & 0xff) as u8;
    let trunc_hash = sha256(&ch_psk[5..binders_off]);
    let binder = compute_psk_binder(&resumption_psk, &trunc_hash);
    ch_psk[binder_val_off..binder_val_off + 32].copy_from_slice(&binder);
    let ch_psk_len = pos;
    let ch_psk_parsed =
        parse_client_hello_record(&ch_psk[..ch_psk_len]).ok_or("parse PSK ClientHello")?;
    let ch_psk_hs = &ch_psk[5..ch_psk_len];

    let host_simd_caps = init_host_simd_caps();
    println!("=== uws Release Single-Core Cryptographic & Unikernel Benchmarks ===");
    println!(
        "active tls_simd_caps = {host_simd_caps:#x} ({})",
        if host_simd_caps == 0 {
            "pure-Rust scalar fallback"
        } else {
            "x86_64 SIMD/BMI2/ADX/AES-NI/PCLMULQDQ/AVX2"
        }
    );

    run_bench("p384_ecdsa_sign_der (64-bit Mont + comb)", 5_000, || {
        let mut out = [0u8; 104];
        let n = p384_ecdsa_sign_der(black_box(&priv_scalar), black_box(&[0x99u8; 48]), &mut out);
        black_box((n, out[0]));
    });

    run_bench("p256_ecdsa_verify_der (64-bit Mont + 4-bit)", 2_000, || {
        let ok = p256_ecdsa_verify_der(
            black_box(&pub_key),
            black_box(&msg_hash),
            black_box(&sig_der),
        );
        assert!(ok);
    });

    run_bench("x25519 (shared secret)", 5_000, || {
        let ss = x25519(
            black_box(&server_x25519_priv),
            black_box(&client_x25519_pub),
        );
        black_box(ss);
    });

    run_bench("x25519_basepoint", 5_000, || {
        let pk = x25519_basepoint(black_box(&server_x25519_priv));
        black_box(pk);
    });

    let key32 = [0x77u8; 32];
    let key16 = [0x77u8; 16];
    let nonce = [0x88u8; 12];
    let aad_mss = [0x17, 0x03, 0x03, 0x05, 0x4b];
    let aad_gso = [0x17, 0x03, 0x03, 0x3f, 0x7f];
    let pt_mss = [0xaau8; 1338];
    let pt_gso = [0xaau8; 16_238];
    let mut ct_mss = [0u8; 1400];
    let mut ct_gso = [0u8; 16_300];
    let tk_chacha = derive_traffic_keys(TLS_CHACHA20_POLY1305_SHA256, &key32);
    let tk_aesgcm = derive_traffic_keys(TLS_AES_128_GCM_SHA256, &key32);
    let gcm_simd = (host_simd_caps & uws_tls::primitives::SIMD_CAP_AESNI_PCLMUL) != 0;
    let chacha_simd = (host_simd_caps & uws_tls::primitives::SIMD_CAP_AVX2) != 0;
    let gcm_iters_gso: u32 = if gcm_simd { 2_000 } else { 200 };
    let gcm_iters_mss: u32 = if gcm_simd { 20_000 } else { 2_000 };
    println!(
        "--- Bulk AEAD (TLS_AES_128_GCM_SHA256 path: {}) ---",
        if gcm_simd {
            "4x stitched single-pass AES-NI CTR + PCLMULQDQ GHASH"
        } else {
            "16-lane bitsliced scalar AES + scalar GHASH"
        }
    );
    println!(
        "--- Bulk AEAD (TLS_CHACHA20_POLY1305_SHA256 path: {}) ---",
        if chacha_simd {
            "AVX2 8-block ChaCha20 + 4-way AVX2 Poly1305"
        } else {
            "scalar ChaCha20 + Poly1305"
        }
    );

    run_aead_throughput_bench(
        "chacha20_poly1305_encrypt (1338 B MSS record)",
        20_000,
        pt_mss.len(),
        || {
            let n = chacha20_poly1305_encrypt(
                black_box(&key32),
                black_box(&nonce),
                black_box(&aad_mss),
                black_box(&pt_mss),
                &mut ct_mss,
            );
            black_box((n, ct_mss[0]));
        },
    );
    run_aead_throughput_bench(
        "aes128_gcm_encrypt (1338 B MSS record)",
        gcm_iters_mss,
        pt_mss.len(),
        || {
            let n = aes128_gcm_encrypt(
                black_box(&key16),
                black_box(&nonce),
                black_box(&aad_mss),
                black_box(&pt_mss),
                &mut ct_mss,
            );
            black_box((n, ct_mss[0]));
        },
    );
    run_aead_throughput_bench(
        "TLS 1.3 rec CHACHA20_POLY1305 (1338 B MSS)",
        20_000,
        pt_mss.len(),
        || {
            let n = encrypt_tls13_record(
                black_box(&tk_chacha),
                black_box(1),
                TLS_CONTENT_APPLICATION_DATA,
                black_box(&pt_mss),
                &mut ct_mss,
            );
            black_box((n, ct_mss[0]));
        },
    );
    run_aead_throughput_bench(
        "TLS 1.3 rec AES_128_GCM (1338 B MSS)",
        gcm_iters_mss,
        pt_mss.len(),
        || {
            let n = encrypt_tls13_record(
                black_box(&tk_aesgcm),
                black_box(1),
                TLS_CONTENT_APPLICATION_DATA,
                black_box(&pt_mss),
                &mut ct_mss,
            );
            black_box((n, ct_mss[0]));
        },
    );

    run_aead_throughput_bench(
        "chacha20_poly1305_encrypt (16238 B GSO record)",
        2_000,
        pt_gso.len(),
        || {
            let n = chacha20_poly1305_encrypt(
                black_box(&key32),
                black_box(&nonce),
                black_box(&aad_gso),
                black_box(&pt_gso),
                &mut ct_gso,
            );
            black_box((n, ct_gso[0]));
        },
    );
    run_aead_throughput_bench(
        "aes128_gcm_encrypt (16238 B GSO record)",
        gcm_iters_gso,
        pt_gso.len(),
        || {
            let n = aes128_gcm_encrypt(
                black_box(&key16),
                black_box(&nonce),
                black_box(&aad_gso),
                black_box(&pt_gso),
                &mut ct_gso,
            );
            black_box((n, ct_gso[0]));
        },
    );
    run_aead_throughput_bench(
        "TLS 1.3 rec CHACHA20_POLY1305 (16238 B GSO)",
        2_000,
        pt_gso.len(),
        || {
            let n = encrypt_tls13_record(
                black_box(&tk_chacha),
                black_box(1),
                TLS_CONTENT_APPLICATION_DATA,
                black_box(&pt_gso),
                &mut ct_gso,
            );
            black_box((n, ct_gso[0]));
        },
    );
    run_aead_throughput_bench(
        "TLS 1.3 rec AES_128_GCM (16238 B GSO)",
        gcm_iters_gso,
        pt_gso.len(),
        || {
            let n = encrypt_tls13_record(
                black_box(&tk_aesgcm),
                black_box(1),
                TLS_CONTENT_APPLICATION_DATA,
                black_box(&pt_gso),
                &mut ct_gso,
            );
            black_box((n, ct_gso[0]));
        },
    );

    let mlkem_m = [0x44u8; 32];
    let server_x25519_pub = x25519_basepoint(&server_x25519_priv);
    let full_hs_us = run_bench(
        "TLS 1.3 full server handshake (ECDSA + X25519)",
        3_000,
        || {
            let mut flight = [0u8; 8192];
            let mut keys = Tls13ResumableSessionKeys::zeroed();
            let res = build_server_handshake_flight_resumable_into(
                black_box(ch_hs),
                black_box(&ch_parsed),
                black_box(&server_random),
                black_box(&server_x25519_priv),
                black_box(&server_x25519_pub),
                black_box(&mlkem_m),
                black_box(&cert_der[..cert_len]),
                TLS_CERT_KEY_P384,
                black_box(&priv_scalar),
                Some(black_box(&ticket_key)),
                black_box(cur_epoch),
                &mut keys,
                &mut flight,
            );
            assert!(!res.resumed && res.flight_len > 500);
            black_box((res.flight_len, keys.expected_client_verify_data[0]));
        },
    );
    let full_conn_s = 1e6 / full_hs_us;
    println!(
        "  -> Full TLS 1.3 capacity (1 core / e2-micro):  {:>8.0} conn/s  ({:>6.0} conn/s @ 0.25 core)",
        full_conn_s,
        full_conn_s * 0.25
    );

    {
        use uws_tls::build_client_hello_record_hybrid;
        use uws_tls::mlkem::{MlKemScratch, encaps_into, keygen_into};
        let mut ek = [0u8; 1184];
        let mut dk = [0u8; 2400];
        let mut scratch = MlKemScratch::new();
        keygen_into(&[0x12u8; 32], &[0x34u8; 32], &mut ek, &mut dk, &mut scratch);
        let mlkem_m = [0x44u8; 32];
        run_bench("mlkem768_encaps_into", 1_000, || {
            let mut ct = [0u8; 1088];
            let mut ss = [0u8; 32];
            let mut s = MlKemScratch::new();
            let ok = encaps_into(
                black_box(&ek),
                black_box(&mlkem_m),
                &mut ct,
                &mut ss,
                &mut s,
            );
            assert!(ok);
            black_box((ct[0], ss[0]));
        });
        let mut ch_hyb = [0u8; 1536];
        let ch_hyb_len = build_client_hello_record_hybrid(
            b"example.com",
            &[0x55u8; 32],
            &[0x66u8; 32],
            &ek,
            &client_x25519_pub,
            true,
            &mut ch_hyb,
        );
        let ch_hyb_parsed =
            parse_client_hello_record(&ch_hyb[..ch_hyb_len]).ok_or("parse hybrid ClientHello")?;
        let ch_hyb_hs = &ch_hyb[5..ch_hyb_len];
        let hyb_hs_us = run_bench(
            "TLS 1.3 full server handshake (ECDSA + X25519MLKEM768)",
            1_000,
            || {
                let mut flight = [0u8; 8192];
                let mut keys = Tls13ResumableSessionKeys::zeroed();
                let res = build_server_handshake_flight_resumable_into(
                    black_box(ch_hyb_hs),
                    black_box(&ch_hyb_parsed),
                    black_box(&server_random),
                    black_box(&server_x25519_priv),
                    black_box(&server_x25519_pub),
                    black_box(&mlkem_m),
                    black_box(&cert_der[..cert_len]),
                    TLS_CERT_KEY_P384,
                    black_box(&priv_scalar),
                    Some(black_box(&ticket_key)),
                    black_box(cur_epoch),
                    &mut keys,
                    &mut flight,
                );
                assert!(!res.resumed && res.flight_len > 1500);
                black_box((res.flight_len, keys.expected_client_verify_data[0]));
            },
        );
        let hyb_conn_s = 1e6 / hyb_hs_us;
        println!(
            "  -> Hybrid TLS 1.3 capacity (1 core / e2-micro):{:>8.0} conn/s  ({:>6.0} conn/s @ 0.25 core)",
            hyb_conn_s,
            hyb_conn_s * 0.25
        );
    }

    let psk_hs_us = run_bench(
        "TLS 1.3 resumed handshake (stateless PSK+DHE)",
        5_000,
        || {
            let mut flight = [0u8; 8192];
            let mut keys = Tls13ResumableSessionKeys::zeroed();
            let res = build_server_handshake_flight_resumable_into(
                black_box(ch_psk_hs),
                black_box(&ch_psk_parsed),
                black_box(&server_random),
                black_box(&server_x25519_priv),
                black_box(&server_x25519_pub),
                black_box(&mlkem_m),
                black_box(&cert_der[..cert_len]),
                TLS_CERT_KEY_P384,
                black_box(&priv_scalar),
                Some(black_box(&ticket_key)),
                black_box(cur_epoch),
                &mut keys,
                &mut flight,
            );
            assert!(res.resumed && res.flight_len <= 225);
            black_box((res.flight_len, keys.expected_client_verify_data[0]));
        },
    );
    let psk_conn_s = 1e6 / psk_hs_us;
    println!(
        "  -> Resumed PSK+DHE capacity (1 core / e2-micro): {:>6.0} conn/s  ({:>6.0} conn/s @ 0.25 core)",
        psk_conn_s,
        psk_conn_s * 0.25
    );

    // End-to-end `NetState::handle_frame_https` HTTP/1.1 Keep-Alive request benchmark
    // (Ethernet -> IPv4 -> TCP -> TLS 1.3 decrypt -> HTTP/1.1 parse -> Content::find -> TLS 1.3 encrypt -> TCP/IPv4/Eth).
    let page_body = [b'x'; 1024];
    let entries = [EncodeEntry {
        path: b"/index.html",
        headers: b"Content-Type: text/html; charset=utf-8\r\n",
        identity: &page_body,
        gzip: None,
        br: None,
    }];
    let blob = encode(&entries).map_err(|e| format!("encode content: {e:?}"))?;
    let content = Content::parse(&blob).ok_or("parse content")?;
    let mut tls_cfg =
        TlsServerConfig::new_self_signed_p384(priv_scalar, server_x25519_priv, server_random)
            .with_ticket_key(Some(ticket_key));
    tls_cfg
        .vault
        .set_mlkem_encaps_m(uws_tls::Secret::new(mlkem_m));

    let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
    let my_ip = [10, 0, 2, 15];
    let peer_ip = [10, 0, 2, 2];

    let mut state = alloc_boxed_net_state();
    state.reset_in_place(my_mac, 0x1111_2222);
    state.phase = PHASE_BOUND;
    state.ip = my_ip;
    state.router = peer_ip;
    state.router_mac = peer_mac;
    state.router_mac_known = true;
    state.set_syn_cookie_epoch(28_000_000);

    let mut rx = [0u8; 1514];
    let mut tx = [0u8; 1514];
    let c_isn = 100_000u32;
    let syn_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        1,
        52001,
        443,
        c_isn,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let sa_len = state
        .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
        .ok_or("SYN+ACK")?;
    let s_isn = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .seq;

    let ch_frame_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        2,
        52001,
        443,
        c_isn + 1,
        s_isn.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &ch_rec[..ch_rec_len],
    );
    let mut server_flight = Vec::new();
    let rf1 = state
        .handle_frame_https(&content, &tls_cfg, &rx[..ch_frame_len], &mut tx)
        .ok_or("ServerHello flight")?;
    server_flight.extend_from_slice(
        TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload,
    );
    while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
        server_flight.extend_from_slice(
            TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload,
        );
    }

    let sh = parse_server_hello_record(&server_flight).ok_or("parse ServerHello")?;
    let mut tr = Sha256::new();
    tr.update(&ch_rec[5..ch_rec_len]);
    tr.update(&server_flight[5..sh.record_len]);
    let c_hs = derive_client_handshake_keys(
        &ch_rec[5..ch_rec_len],
        &server_flight[5..sh.record_len],
        &sh,
        &client_x25519_priv,
    );
    let mut fpos = sh.record_len + 6;
    let mut hs_seq = 0u64;
    let mut hs_stream = Vec::new();
    while fpos < server_flight.len() {
        let rlen = check_record_complete(&server_flight[fpos..]).ok_or("hs record")?;
        let mut hpt = [0u8; 2048];
        let (_, plen) = decrypt_tls13_record(
            &c_hs.s_hs_keys,
            hs_seq,
            &server_flight[fpos..fpos + rlen],
            &mut hpt,
        )
        .ok_or("decrypt hs")?;
        hs_stream.extend_from_slice(&hpt[..plen]);
        hs_seq += 1;
        fpos += rlen;
    }
    let mut m_off = 0usize;
    let mut c_fin_rec = [0u8; 64];
    let mut c_fin_len = 0usize;
    let mut c_ap_opt = None;
    while m_off + 4 <= hs_stream.len() {
        let htype = hs_stream[m_off];
        let blen = uws_tls::read_u24_be(&hs_stream, m_off + 1);
        let mlen = 4 + blen;
        if htype == TLS_HS_FINISHED {
            let th_before = tr.clone().finalize();
            let mut svd = [0u8; 32];
            svd.copy_from_slice(&hs_stream[m_off + 4..m_off + 36]);
            tr.update(&hs_stream[m_off..m_off + 36]);
            let th_after = tr.clone().finalize();
            let (fl, cap, _sap) = verify_server_finished_and_derive_app_keys(
                &c_hs,
                &th_before,
                &svd,
                &th_after,
                &mut c_fin_rec,
            )
            .ok_or("verify ServerFinished")?;
            c_fin_len = fl;
            c_ap_opt = Some(cap);
            break;
        }
        tr.update(&hs_stream[m_off..m_off + mlen]);
        m_off += mlen;
    }
    let c_ap = c_ap_opt.ok_or("missing ServerFinished")?;

    let req_bytes = b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n";
    let mut req0_enc = [0u8; 128];
    let req0_enc_len = encrypt_tls13_record(
        &c_ap,
        0,
        TLS_CONTENT_APPLICATION_DATA,
        req_bytes,
        &mut req0_enc,
    );
    let mut flight2_in = Vec::new();
    flight2_in.extend_from_slice(&c_fin_rec[..c_fin_len]);
    flight2_in.extend_from_slice(&req0_enc[..req0_enc_len]);
    let mut c_seq = c_isn + 1 + (ch_rec_len as u32);
    let mut s_ack = s_isn
        .wrapping_add(1)
        .wrapping_add(server_flight.len() as u32);
    let f2_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        3,
        52001,
        443,
        c_seq,
        s_ack,
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &flight2_in,
    );
    c_seq = c_seq.wrapping_add(flight2_in.len() as u32);
    let mut s_post_len = 0usize;
    let rp0 = state
        .handle_frame_https(&content, &tls_cfg, &rx[..f2_len], &mut tx)
        .ok_or("initial HTTP response")?;
    s_post_len += rp0 - 54;
    while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
        s_post_len += rn - 54;
    }
    s_ack = s_ack.wrapping_add(s_post_len as u32);

    // Warmup keep-alive request (`c_ap_seq = 1`) to measure exact single-segment response length.
    let mut req1_enc = [0u8; 128];
    let req1_enc_len = encrypt_tls13_record(
        &c_ap,
        1,
        TLS_CONTENT_APPLICATION_DATA,
        req_bytes,
        &mut req1_enc,
    );
    let f_warm = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        4,
        52001,
        443,
        c_seq,
        s_ack,
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &req1_enc[..req1_enc_len],
    );
    c_seq = c_seq.wrapping_add(req1_enc_len as u32);
    let r_warm = state
        .handle_frame_https(&content, &tls_cfg, &rx[..f_warm], &mut tx)
        .ok_or("warmup keep-alive response")?;
    assert!(state.poll_tcp_tx(&content, &mut tx).is_none());
    let resp_tcp_len = (r_warm - 54) as u32;
    s_ack = s_ack.wrapping_add(resp_tcp_len);

    // Pre-generate 10,000 sequential TLS 1.3 keep-alive Ethernet frames so the timed loop
    // measures 100% server-side `NetState::handle_frame_https` packet processing.
    let ka_iters: usize = 10_000;
    let mut ka_frames: Vec<Vec<u8>> = Vec::with_capacity(ka_iters);
    for idx in 0..ka_iters {
        let seq_no = 2 + (idx as u64);
        let mut enc_buf = [0u8; 128];
        let enc_len = encrypt_tls13_record(
            &c_ap,
            seq_no,
            TLS_CONTENT_APPLICATION_DATA,
            req_bytes,
            &mut enc_buf,
        );
        let flen = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            5 + ((idx & 0x7fff) as u16),
            52001,
            443,
            c_seq,
            s_ack,
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &enc_buf[..enc_len],
        );
        ka_frames.push(rx[..flen].to_vec());
        c_seq = c_seq.wrapping_add(enc_len as u32);
        s_ack = s_ack.wrapping_add(resp_tcp_len);
    }

    let served_before = state.https_requests_served;
    let t_ka = std::time::Instant::now();
    for frame in &ka_frames {
        let out_len = state
            .handle_frame_https(&content, &tls_cfg, black_box(frame), &mut tx)
            .expect("keep-alive 200 OK frame");
        black_box((out_len, tx[54]));
    }
    let ka_secs = t_ka.elapsed().as_secs_f64();
    assert_eq!(
        state.https_requests_served,
        served_before + (ka_iters as u64)
    );
    let ka_us = (ka_secs * 1e6) / (ka_iters as f64);
    let ka_rps = (ka_iters as f64) / ka_secs;
    println!(
        "{:<48} {:>8.2} us/op  ({:>10.0} req/s)",
        "HTTPS/1.1 Keep-Alive GET / (1 KiB, full TCP+TLS)", ka_us, ka_rps
    );

    Ok(())
}
