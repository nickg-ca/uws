use super::{run_big_stack, std};
use uws_content_format::{Content, EncodeEntry, encode};
use uws_http::{parse_request, plan_cached_response};
use uws_tls::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256};
use uws_tls::record::decrypt_tls13_record_ct;
use uws_tls::{TLS_CONTENT_APPLICATION_DATA, TrafficKeys};

use crate::*;

#[test]
fn buddy_zone_layouts_and_offsets() {
    assert!(core::mem::size_of::<BuddyReqPub>() <= 512);
    assert_eq!(core::mem::size_of::<BuddyReqPub>(), 512);
    assert_eq!(core::mem::size_of::<BuddyRespPub>(), 64);
    assert_eq!(core::mem::size_of::<BuddyAckPub>(), 64);
    assert!(core::mem::size_of::<BuddyPubZone>() <= BUDDY_PUB_ZONE_MAX_BYTES);
    assert_eq!(core::mem::size_of::<BuddyAeadKeyIv>(), 64);
    assert_eq!(core::mem::size_of::<BuddyHsSecrets>(), 384);
    assert_eq!(
        core::mem::size_of::<BuddyNstReqSecrets>(),
        BUDDY_NST_SECRET_BYTES
    );
    assert_eq!(core::mem::size_of::<BuddySecZone>(), 2_304);
    assert!(core::mem::size_of::<BuddySecZone>() <= BUDDY_SEC_ZONE_MAX_BYTES);
    assert_eq!(core::mem::size_of::<BuddyCtZone>(), 64 * 4096);
    assert_eq!(BUDDY_PUB_OFFSET, 0x00000);
    assert_eq!(BUDDY_SEC_OFFSET, 0x04000);
    assert_eq!(BUDDY_CT_OFFSET, 0x06000);

    // Verify 4 KiB-aligned 3-page TlsServerConfig layout.
    assert_eq!(core::mem::size_of::<TlsServerConfig>(), 0x3000);
    assert_eq!(core::mem::align_of::<TlsServerConfig>(), 4096);
    assert_eq!(core::mem::offset_of!(TlsServerConfig, vault), 0x2000);
    assert_eq!(core::mem::size_of::<TrafficKeys>(), 46);
    assert_eq!(core::mem::size_of::<TlsTcpConn>(), 0xa2e8);
}

#[test]
fn buddy_seal_app_record_roundtrip_aes_and_chacha_and_rejects_bad_reqs() {
    run_big_stack(|| {
        let mut body = std::vec::Vec::with_capacity(20_000);
        for i in 0..20_000usize {
            body.push(((i * 37 + 13) & 0xff) as u8);
        }
        let blob = encode(&[EncodeEntry {
            path: b"/asset.bin",
            headers: b"Content-Type: application/octet-stream\r\n",
            identity: &body,
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let parsed = parse_request(b"GET /asset.bin HTTP/1.1\r\nHost: example.com\r\n\r\n");
        let resp = plan_cached_response(&content, &parsed);
        assert!(resp.check_wf_exec(&content));

        let mut expected_wire = std::vec![0u8; resp.len()];
        let copied = resp.copy_range(&content, 0, &mut expected_wire);
        assert_eq!(copied, expected_wire.len());

        let key_iv = BuddyAeadKeyIv {
            key: [0x42u8; 32],
            iv: [0x99u8; 12],
            _pad: [0u8; 20],
        };

        for &suite in &[TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256] {
            let tk = TrafficKeys {
                cipher_suite: suite,
                key: key_iv.key,
                iv: key_iv.iv,
            };
            let mut recovered = std::vec::Vec::new();
            let mut pt_off = 0u32;
            let mut rec_seq = 7u64;
            let mut ct_buf = [0u8; BUDDY_CT_SLOT_BYTES];
            let mut pt_buf = [0u8; BUDDY_CT_SLOT_BYTES];

            while (pt_off as usize) < expected_wire.len() {
                let mut req = BuddyReqPub::zeroed();
                req.req_seq = rec_seq;
                req.req_kind = REQ_KIND_SEAL_APP_RECORD;
                req.cipher_suite = suite;
                req.max_pt = TLS_APP_RECORD_MAX_PT as u32;
                req.pt_off = pt_off;
                req.record_seq = rec_seq;
                req.resp = resp;

                let rec_len = buddy_seal_app_record(&content, &req, &key_iv, &mut ct_buf)
                    .expect("seal succeeds");
                assert!(rec_len >= 23 && rec_len <= TLS_APP_RECORD_MAX_ENC);

                let dec = decrypt_tls13_record_ct(&tk, rec_seq, &ct_buf[..rec_len], &mut pt_buf);
                assert_eq!(dec.ok, 1);
                assert_eq!(dec.content_type, TLS_CONTENT_APPLICATION_DATA as u64);
                let clen = dec.content_len as usize;
                recovered.extend_from_slice(&pt_buf[..clen]);
                pt_off += clen as u32;
                rec_seq += 1;
            }
            assert_eq!(recovered, expected_wire);
        }

        // Invalid request rejections.
        let mut ct_buf = [0u8; BUDDY_CT_SLOT_BYTES];
        let mut req = BuddyReqPub::zeroed();
        req.req_kind = REQ_KIND_SEAL_APP_RECORD;
        req.cipher_suite = TLS_AES_128_GCM_SHA256;
        req.max_pt = 128;
        req.pt_off = 0;
        req.resp = resp;

        // Bad req_kind.
        let mut bad = req;
        bad.req_kind = REQ_KIND_TLS13_HS;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Bad cipher suite.
        let mut bad = req;
        bad.cipher_suite = 0x1302;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Zero or oversized max_pt.
        let mut bad = req;
        bad.max_pt = 0;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );
        let mut bad = req;
        bad.max_pt = (TLS_APP_RECORD_MAX_PT as u32) + 1;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // OOB pt_off.
        let mut bad = req;
        bad.pt_off = resp.len() as u32;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );

        // Corrupted CachedResponse inside untrusted BuddyReqPub.
        let mut bad = req;
        bad.resp.entry_idx = content.len() + 5;
        assert_eq!(
            buddy_seal_app_record(&content, &bad, &key_iv, &mut ct_buf),
            None
        );
    });
}

#[test]
fn buddy_tls13_handshake_offload_and_cached_x25519_pub_roundtrip() {
    run_big_stack(|| {
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            build_client_hello_record, check_record_complete, derive_client_handshake_keys,
            parse_server_hello_record,
        };

        let cert_priv = [0x51u8; 48];
        let x_priv1 = [0x22u8; 32];
        let x_priv2 = [0x77u8; 32];
        let mut tls_cfg = TlsServerConfig::new_self_signed_p384(cert_priv, x_priv1, [0x33u8; 32]);
        assert_eq!(tls_cfg.cached_x25519_pub, x25519_basepoint(&x_priv1));

        tls_cfg.set_x25519_priv_and_cache_pub(uws_tls::Secret::new(x_priv2));
        let expected_pub2 = x25519_basepoint(&x_priv2);
        assert_eq!(tls_cfg.cached_x25519_pub, expected_pub2);

        let c_priv = [0x11u8; 32];
        let c_pub = x25519_basepoint(&c_priv);
        let mut ch_small = [0u8; 256];
        let ch_len = build_client_hello_record(
            b"uws.test",
            &[0x44u8; 32],
            &[0x55u8; 32],
            &c_pub,
            false,
            &mut ch_small,
        );
        let mut ch_rec = [0u8; 4352];
        ch_rec[..ch_len].copy_from_slice(&ch_small[..ch_len]);

        let mut flight = [0u8; TLS_HS_CAP];
        let mut sec = BuddyHsSecrets::zeroed();
        let mut hs_res = BuddyHsResult::zeroed();
        assert!(buddy_process_tls13_client_hello(
            &tls_cfg,
            &ch_rec,
            ch_len,
            0,
            &mut flight,
            &mut sec,
            &mut hs_res,
        ));
        assert!(hs_res.out_len > 100 && hs_res.out_len <= TLS_HS_CAP);
        assert_eq!(hs_res.cipher_suite, TLS_CHACHA20_POLY1305_SHA256);
        assert_eq!(hs_res.resumed, 0);

        let sh_len = check_record_complete(&flight[..hs_res.out_len]).unwrap();
        let sh = parse_server_hello_record(&flight[..sh_len]).unwrap();
        assert_eq!(sh.server_x25519_pub, expected_pub2);
        let cli_hs =
            derive_client_handshake_keys(&ch_rec[5..ch_len], &flight[5..sh_len], &sh, &c_priv);
        assert_eq!(sec.c_hs_key, cli_hs.c_hs_keys.key);
        assert_eq!(sec.c_hs_iv, cli_hs.c_hs_keys.iv);

        // Install into TlsTcpConn and verify client Finished succeeds end-to-end.
        let mut conn = TlsTcpConn::new();
        conn.state = TCP_ESTABLISHED;
        conn.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        conn.rx_buf[..ch_len].copy_from_slice(&ch_rec[..ch_len]);
        conn.rx_len = ch_len;
        let ok = conn.install_buddy_hs_result(
            &tls_cfg,
            ch_len,
            hs_res.out_len,
            &flight[..hs_res.out_len],
            hs_res.cipher_suite,
            hs_res.transcript_buf_len as usize,
            hs_res.transcript_total_bytes,
            hs_res.resumed != 0,
            &sec,
        );
        assert!(ok);
        assert_eq!(conn.tls_stage, TLS_STAGE_WAIT_CLIENT_FINISHED);
        assert_eq!(conn.hs_len, hs_res.out_len);
        assert_eq!(conn.tx_len, hs_res.out_len);
        assert_eq!(conn.rx_len, 0);

        // Feed client Finished and confirm transition to TLS_STAGE_APP_DATA.
        let mut c_fin = [0u8; 64];
        let c_fin_len = conn.keys.seal_client_finished_for_selftest(&mut c_fin);
        conn.rx_buf[..c_fin_len].copy_from_slice(&c_fin[..c_fin_len]);
        conn.rx_len = c_fin_len;
        let blob = encode(&[EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"ok",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let (proc_ok, _, _, _) = conn.process_rx_records(&content, &tls_cfg, 0);
        assert!(proc_ok);
        assert_eq!(conn.tls_stage, TLS_STAGE_APP_DATA);

        // Reject invalid ch_len.
        assert!(!buddy_process_tls13_client_hello(
            &tls_cfg,
            &ch_rec,
            3,
            0,
            &mut flight,
            &mut sec,
            &mut hs_res,
        ));
        assert!(!buddy_process_tls13_client_hello(
            &tls_cfg,
            &ch_rec,
            BUDDY_CH_WIRE_CAP + 1,
            0,
            &mut flight,
            &mut sec,
            &mut hs_res,
        ));
    });
}

#[test]
fn buddy_aead_nonce_equivalence_rewind_and_slot_reuse_diff_test() {
    run_big_stack(|| {
        // Multi-record body (> 34 KiB => 3 TLS 1.3 application-data records: rec_idx 0, 1, 2).
        let mut body = std::vec::Vec::with_capacity(36_000);
        for i in 0..36_000usize {
            body.push(((i * 53 + 29) & 0xff) as u8);
        }
        let blob = encode(&[EncodeEntry {
            path: b"/large.bin",
            headers: b"Content-Type: application/octet-stream\r\n",
            identity: &body,
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let parsed = parse_request(b"GET /large.bin HTTP/1.1\r\nHost: example.com\r\n\r\n");
        let resp = plan_cached_response(&content, &parsed);
        assert!(resp.check_wf_exec(&content));
        let num_recs = resp.len().div_ceil(TLS_APP_RECORD_MAX_PT);
        assert_eq!(num_recs, 3);

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        for &suite in &[TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256] {
            let key_a = [0x3au8; 32];
            let iv_a = [0x7bu8; 12];
            let seq_base_a = 17u64;

            let mut net = NetState::new(my_mac, 0x1122_3344);
            net.phase = PHASE_BOUND;
            net.ip = my_ip;
            net.router = peer_ip;
            net.router_mac = peer_mac;
            net.router_mac_known = true;
            net.tx_offload_flags = TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4;

            let slot = 3usize;
            {
                let c = &mut net.tls[slot];
                c.state = TCP_ESTABLISHED;
                c.tls_stage = TLS_STAGE_APP_DATA;
                c.peer_mac = peer_mac;
                c.peer_ip = peer_ip;
                c.local_port = 443;
                c.peer_port = 51000;
                c.tx_base_seq = 1000;
                c.rcv_nxt = 2000;
                c.peer_wnd = 65535;
                c.cwnd = 262_144;
                c.hs_len = 0;
                c.cached_resp = resp;
                c.resp_ready = true;
                c.resp_keep_alive = true;
                c.num_http_recs = num_recs;
                c.http_enc_len = resp.len() + num_recs * 22;
                c.tx_len = c.http_enc_len;
                c.tx_sent = 0;
                c.tx_max_sent = 0;
                c.s_ap_seq_base = seq_base_a;
                c.s_ap_seq = seq_base_a;
                let mut sk = uws_tls::Tls13ResumableSessionKeys::zeroed();
                sk.s_ap_keys = TrafficKeys {
                    cipher_suite: suite,
                    key: key_a,
                    iv: iv_a,
                };
                c.keys.install_handshake_keys(&sk, suite, 0, 0, false);
            }
            let mut local_conn = net.tls[slot];

            let mut key_iv = BuddyAeadKeyIv::zeroed();
            assert!(net.copy_slot_s_ap_key_iv(slot, &mut key_iv));
            assert_eq!(key_iv.key, key_a);
            assert_eq!(key_iv.iv, iv_a);

            let mut first_pass_ct: std::vec::Vec<std::vec::Vec<u8>> = std::vec::Vec::new();
            let mut tx_buf = [0u8; MAX_TX_FRAME_LEN + 128];
            let mut meta = TxMeta::plain();

            // 1. Differential equivalence: every record sealed locally via `TlsTcpConn::poll_tx`
            //    MUST be byte-for-byte identical to `buddy_seal_app_record` (proving fallback or
            //    duplicate seal never causes GCM/ChaCha nonce reuse with differing ciphertext).
            for rec_idx in 0..num_recs {
                let mut req = BuddyReqPub::zeroed();
                assert!(net.fill_buddy_app_req(slot, rec_idx, 1, (rec_idx + 1) as u64, &mut req));
                assert_eq!(req.record_seq, seq_base_a + rec_idx as u64);

                let mut buddy_ct = [0u8; BUDDY_CT_SLOT_BYTES];
                let buddy_n = buddy_seal_app_record(&content, &req, &key_iv, &mut buddy_ct)
                    .expect("buddy seal succeeds");

                let frame_n = local_conn
                    .poll_tx_ex(
                        &content,
                        &my_mac,
                        &my_ip,
                        100 + rec_idx as u16,
                        &mut tx_buf,
                        TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4,
                        &mut meta,
                    )
                    .expect("local poll_tx emits full TLS record via TSO4");
                let eth = EthFrame::parse(&tx_buf[..frame_n]).unwrap();
                let ip = Ipv4Packet::parse(eth.payload).unwrap();
                let tcp = TcpSegment::parse(ip.payload).unwrap();
                assert_eq!(
                    tcp.payload,
                    &buddy_ct[..buddy_n],
                    "suite {suite:#x} rec_idx {rec_idx}: local vs buddy ciphertext mismatch"
                );
                first_pass_ct.push(tcp.payload.to_vec());
            }

            // 2. Go-Back-N rewind: rewind `tx_sent` back to `rec_idx = 1` (simulating 3-dup-ACK
            //    fast retransmit / RTO rewind) and verify BOTH local re-seal and buddy re-seal +
            //    `commit_presealed_app_record_copy` reproduce byte-identical ciphertext.
            let rec1_off = TLS_APP_RECORD_MAX_ENC;
            let snap_before_rewind = net.slot_conn_snapshot(slot);
            local_conn.tx_sent = rec1_off;
            net.tls[slot].tx_sent = rec1_off;
            let snap_after_rewind = net.slot_conn_snapshot(slot);
            assert_eq!(snap_before_rewind.0, snap_after_rewind.0);
            assert_eq!(snap_before_rewind.2, snap_after_rewind.2);

            let mut req_retx = BuddyReqPub::zeroed();
            assert!(net.fill_buddy_app_req(slot, 1, 2, 10, &mut req_retx));
            let mut retx_buddy_ct = [0u8; BUDDY_CT_SLOT_BYTES];
            let retx_buddy_n =
                buddy_seal_app_record(&content, &req_retx, &key_iv, &mut retx_buddy_ct)
                    .expect("buddy re-seal on Go-Back-N rewind");
            assert_eq!(&retx_buddy_ct[..retx_buddy_n], first_pass_ct[1].as_slice());

            let retx_frame_n = local_conn
                .poll_tx_ex(
                    &content,
                    &my_mac,
                    &my_ip,
                    200,
                    &mut tx_buf,
                    TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4,
                    &mut meta,
                )
                .expect("local poll_tx after rewind");
            let retx_tcp = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx_buf[..retx_frame_n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(retx_tcp.payload, first_pass_ct[1].as_slice());

            let mut hdr_buf = [0u8; 128];
            let (hdr_n, in_rec, send_len) = net
                .commit_presealed_app_record_copy(
                    slot,
                    1,
                    retx_buddy_n,
                    &mut hdr_buf,
                    MAX_TX_FRAME_LEN + 128,
                    &mut meta,
                )
                .expect("commit_presealed_app_record_copy after rewind");
            assert!(hdr_n == 54 && in_rec == 0 && send_len == retx_buddy_n);
            assert_eq!(net.tls[slot].tx_sent, rec1_off + retx_buddy_n);

            // 3. `conn_gen` bump + slot reuse: closing and reopening the same slot with fresh
            //    `s_ap_keys` and `s_ap_seq_base` changes `slot_conn_snapshot` (bumping `conn_gen`
            //    so stale completions tagged with old `conn_gen` are rejected), and the new
            //    connection produces fresh ciphertext matching its own local `poll_tx`.
            let old_gen = 2u16;
            let snap_old = net.slot_conn_snapshot(slot);
            net.tls[slot].close_and_zeroize();
            let snap_closed = net.slot_conn_snapshot(slot);
            assert_eq!(snap_closed.0, TCP_CLOSED);
            assert_ne!(snap_closed, snap_old);
            let new_gen = old_gen.wrapping_add(1);
            assert_ne!(req_retx.conn_gen, new_gen);

            let key_b = [0xc5u8; 32];
            let iv_b = [0x1eu8; 12];
            let seq_base_b = 42u64;
            {
                let c = &mut net.tls[slot];
                c.state = TCP_ESTABLISHED;
                c.tls_stage = TLS_STAGE_APP_DATA;
                c.peer_mac = peer_mac;
                c.peer_ip = peer_ip;
                c.local_port = 443;
                c.peer_port = 52000;
                c.tx_base_seq = 9000;
                c.rcv_nxt = 3000;
                c.peer_wnd = 65535;
                c.cwnd = 262_144;
                c.hs_len = 0;
                c.cached_resp = resp;
                c.resp_ready = true;
                c.resp_keep_alive = true;
                c.num_http_recs = num_recs;
                c.http_enc_len = resp.len() + num_recs * 22;
                c.tx_len = c.http_enc_len;
                c.tx_sent = 0;
                c.tx_max_sent = 0;
                c.s_ap_seq_base = seq_base_b;
                c.s_ap_seq = seq_base_b;
                let mut sk_b = uws_tls::Tls13ResumableSessionKeys::zeroed();
                sk_b.s_ap_keys = TrafficKeys {
                    cipher_suite: suite,
                    key: key_b,
                    iv: iv_b,
                };
                c.keys.install_handshake_keys(&sk_b, suite, 0, 0, false);
            }
            let snap_reused = net.slot_conn_snapshot(slot);
            assert_eq!(snap_reused.2, seq_base_b);
            assert_ne!(snap_reused.2, snap_old.2);

            let mut key_iv_b = BuddyAeadKeyIv::zeroed();
            assert!(net.copy_slot_s_ap_key_iv(slot, &mut key_iv_b));
            let mut req_b = BuddyReqPub::zeroed();
            assert!(net.fill_buddy_app_req(slot, 0, new_gen, 20, &mut req_b));
            let mut buddy_ct_b = [0u8; BUDDY_CT_SLOT_BYTES];
            let buddy_n_b = buddy_seal_app_record(&content, &req_b, &key_iv_b, &mut buddy_ct_b)
                .expect("buddy seal on reused slot");
            assert_ne!(&buddy_ct_b[..buddy_n_b], first_pass_ct[0].as_slice());

            let mut local_conn_b = net.tls[slot];
            let frame_n_b = local_conn_b
                .poll_tx_ex(
                    &content,
                    &my_mac,
                    &my_ip,
                    300,
                    &mut tx_buf,
                    TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4,
                    &mut meta,
                )
                .expect("local poll_tx on reused slot");
            let tcp_b = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx_buf[..frame_n_b]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(tcp_b.payload, &buddy_ct_b[..buddy_n_b]);
        }
    });
}

#[test]
fn pod_vault_end_to_end_hs_nst_origin_verify_and_resumption_no_vault() {
    run_big_stack(|| {
        let blob = encode(&[EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"pod-vault-ok",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();

        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let origin_tok = [0x41u8; 64]; // 64 'A's (valid visible ASCII token)
        let stek = [0x7bu8; 32];
        let mut vault_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32])
                .with_origin_verify_token(Some(origin_tok))
                .with_ticket_key(Some(stek))
                .with_mlkem_encaps_m([0x55u8; 32]);
        vault_cfg.set_x25519_priv_and_cache_pub(uws_tls::Secret::new([0x22u8; 32]));

        // Frontend NetState NEVER receives `vault_cfg`!
        let mut net = std::boxed::Box::new(NetState::zeroed());
        net.reset_in_place(my_mac, 0x1234_5678);
        net.phase = PHASE_BOUND;
        net.ip = my_ip;
        net.router = peer_ip;
        net.router_mac = peer_mac;
        net.router_mac_known = true;
        net.set_allow_plaintext_http(false);

        let mut tx = [0u8; 16352];
        let mut rx = [0u8; 2048];
        let client_port = 41000u16;
        let client_isn = 1000u32;

        // 1. TCP SYN -> stateless SYN-ACK via `handle_frame_https_no_vault`
        let syn_n = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            client_port,
            HTTPS_PORT,
            client_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa_n = net
            .handle_frame_https_no_vault(&content, &rx[..syn_n], &mut tx)
            .expect("SYN-ACK");
        let sa_tcp = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa_n]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let server_iss = sa_tcp.seq;

        // 2. ClientHello record (built via minimal TLS 1.3 X25519 ClientHello)
        let client_priv = [0x66u8; 32];
        let client_pub = uws_tls::x25519::x25519_basepoint(&client_priv);
        let mut ch_rec = [0u8; 512];
        let ch_len = {
            let mut hs = [0u8; 256];
            let mut p = 4usize;
            hs[p] = 0x03;
            hs[p + 1] = 0x03;
            p += 2;
            p += 32; // random
            hs[p] = 0;
            p += 1; // legacy_session_id
            hs[p] = 0;
            hs[p + 1] = 2;
            hs[p + 2] = 0x13;
            hs[p + 3] = 0x01; // TLS_AES_128_GCM_SHA256
            p += 4;
            hs[p] = 1;
            hs[p + 1] = 0;
            p += 2;
            let exts_len_off = p;
            p += 2;
            // supported_versions (0x002b): 0x0304
            hs[p..p + 7].copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
            p += 7;
            // signature_algorithms (0x000d): ecdsa_secp384r1_sha384 (0x0503)
            hs[p..p + 8].copy_from_slice(&[0x00, 0x0d, 0x00, 0x04, 0x00, 0x02, 0x05, 0x03]);
            p += 8;
            // supported_groups (0x000a): x25519 (0x001d)
            hs[p..p + 8].copy_from_slice(&[0x00, 0x0a, 0x00, 0x04, 0x00, 0x02, 0x00, 0x1d]);
            p += 8;
            // key_share (0x0033): x25519 (32 B)
            hs[p..p + 10]
                .copy_from_slice(&[0x00, 0x33, 0x00, 0x26, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20]);
            p += 10;
            hs[p..p + 32].copy_from_slice(&client_pub);
            p += 32;
            let exts_len = p - exts_len_off - 2;
            hs[exts_len_off] = (exts_len >> 8) as u8;
            hs[exts_len_off + 1] = exts_len as u8;
            let body_len = p - 4;
            hs[0] = 0x01;
            hs[1] = 0;
            hs[2] = (body_len >> 8) as u8;
            hs[3] = body_len as u8;
            ch_rec[0] = 0x16;
            ch_rec[1] = 0x03;
            ch_rec[2] = 0x01;
            ch_rec[3] = (p >> 8) as u8;
            ch_rec[4] = p as u8;
            ch_rec[5..5 + p].copy_from_slice(&hs[..p]);
            5 + p
        };

        // Send completing ACK carrying ClientHello -> buffered by Frontend (NO local handshake!)
        let ch_pkt_n = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            client_port,
            HTTPS_PORT,
            client_isn + 1,
            server_iss + 1,
            TCP_ACK | TCP_PSH,
            65535,
            false,
            &ch_rec[..ch_len],
        );
        let _ = net.handle_frame_https_no_vault(&content, &rx[..ch_pkt_n], &mut tx);
        let slot = net
            .find_matching_tls_slot(&peer_ip, client_port, HTTPS_PORT)
            .expect("slot allocated");
        assert_eq!(net.tls[slot].tls_stage, TLS_STAGE_WAIT_CLIENT_HELLO);
        assert_eq!(
            net.peek_slot_pending_vault_req(slot),
            (REQ_KIND_TLS13_HS, ch_len)
        );

        // 3. Dispatch `REQ_KIND_TLS13_HS` to Vault Core -> install result on Frontend (NO `vault_cfg`)
        let mut ch_wire = [0u8; BUDDY_CH_WIRE_CAP];
        assert!(net.stage_slot_vault_ch_req(slot, ch_len, &mut ch_wire));
        let mut ch_padded = [0u8; 4352];
        ch_padded[..ch_len].copy_from_slice(&ch_wire[..ch_len]);
        let mut flight_buf = [0u8; TLS_HS_CAP];
        let mut hs_sec = BuddyHsSecrets::zeroed();
        let mut hs_res = BuddyHsResult::zeroed();
        assert!(buddy_process_tls13_client_hello(
            &vault_cfg,
            &ch_padded,
            ch_len,
            0,
            &mut flight_buf,
            &mut hs_sec,
            &mut hs_res,
        ));
        assert_eq!(hs_res.has_origin_verify, 1);
        assert_eq!(hs_sec.origin_verify_token, origin_tok);
        assert!(net.install_buddy_hs_result_no_vault(
            slot,
            ch_len,
            hs_res.out_len,
            &flight_buf[..hs_res.out_len],
            hs_res.cipher_suite,
            hs_res.transcript_buf_len as usize,
            hs_res.transcript_total_bytes,
            hs_res.resumed != 0,
            hs_res.has_origin_verify != 0,
            &hs_sec,
        ));
        assert_eq!(net.tls[slot].tls_stage, TLS_STAGE_WAIT_CLIENT_FINISHED);
        assert!(net.tls[slot].has_origin_verify_token);
        assert_eq!(net.tls[slot].origin_verify_token_buf, origin_tok);

        // Drain server flight
        while net.poll_tcp_tx(&content, &mut tx).is_some() {}
        let srv_flight_len = hs_res.out_len as u32;

        // 4. Send ClientFinished + pipelined encrypted HTTP GET with valid `X-Origin-Verify`!
        let mut c_fin_rec = [0u8; 64];
        let c_fin_n = net.tls[slot]
            .keys
            .seal_client_finished_for_selftest(&mut c_fin_rec);
        let mut http_req = std::vec::Vec::new();
        http_req.extend_from_slice(b"GET / HTTP/1.1\r\nHost: uws.test\r\nX-Origin-Verify: ");
        http_req.extend_from_slice(&origin_tok);
        http_req.extend_from_slice(b"\r\nConnection: close\r\n\r\n");
        let mut app_rec = [0u8; 512];
        let app_n = net.tls[slot]
            .keys
            .seal_client_app_for_selftest(0, &http_req, &mut app_rec);
        let mut combined = std::vec::Vec::new();
        combined.extend_from_slice(&c_fin_rec[..c_fin_n]);
        combined.extend_from_slice(&app_rec[..app_n]);

        let fin_pkt_n = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            3,
            client_port,
            HTTPS_PORT,
            client_isn + 1 + ch_len as u32,
            server_iss + 1 + srv_flight_len,
            TCP_ACK | TCP_PSH,
            65535,
            false,
            &combined,
        );
        let _ = net.handle_frame_https_no_vault(&content, &rx[..fin_pkt_n], &mut tx);
        assert_eq!(net.tls[slot].tls_stage, TLS_STAGE_WAIT_CLIENT_FINISHED);
        assert_eq!(
            net.peek_slot_pending_vault_req(slot),
            (REQ_KIND_SEAL_NST, c_fin_n)
        );

        // 5. Dispatch `REQ_KIND_SEAL_NST` to Vault Core -> returns 117 B NewSessionTicket!
        let mut nst_req = BuddyReqPub::zeroed();
        let mut nst_wire = [0u8; BUDDY_CH_WIRE_CAP];
        let mut nst_sec = BuddyNstReqSecrets::zeroed();
        assert!(net.stage_slot_vault_nst_req(
            slot,
            c_fin_n,
            1,
            0,
            &mut nst_req,
            &mut nst_wire,
            &mut nst_sec,
        ));
        let mut nst_out = [0u8; 128];
        let nst_len = buddy_verify_client_finished_and_seal_nst(
            &vault_cfg,
            &nst_wire[..nst_req.ch_len as usize],
            nst_req.cipher_suite,
            nst_req.max_pt as usize,
            nst_req.record_seq,
            nst_req.pt_off != 0,
            nst_req.now_unix as u32,
            &nst_sec,
            &mut nst_out,
        )
        .expect("Vault Core verifies ClientFinished and seals NST");
        assert_eq!(nst_len, 117);

        // 6. Install NST result on Frontend -> transitions to APP_DATA and immediately plans pipelined HTTP 200!
        let nst_arr: [u8; 117] = nst_out[..117].try_into().unwrap();
        assert!(net.install_buddy_nst_result(slot, &content, c_fin_n, true, true, &nst_arr));
        assert_eq!(net.tls[slot].tls_stage, TLS_STAGE_APP_DATA);
        assert!(net.tls[slot].resp_ready);
        assert_eq!(net.tls[slot].resp_status, 200);
        assert_eq!(net.https_requests_served, 1);
    });
}
