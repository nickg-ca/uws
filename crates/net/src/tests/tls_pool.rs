use super::std;
use uws_content_format::Content;
use uws_tls::{Tls13ResumableSessionKeys, check_record_complete};

use super::{run_big_stack, test_build_server_handshake_flight};
use crate::*;

#[test]
fn tcp_https_tls13_end_to_end() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE,
            TLS_EXT_KEY_SHARE, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519, TLS_HS_CLIENT_HELLO,
            TLS_HS_FINISHED, check_record_complete, decrypt_tls13_record, encrypt_tls13_record,
            parse_client_hello_record,
        };

        let mut large_html = std::vec::Vec::from(&b"<!doctype html><html>"[..]);
        large_html.extend(core::iter::repeat_n(b'A', 10_000));
        large_html.extend_from_slice(b"https ok</html>");
        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"idxetag\"\r\n",
            identity: &large_html,
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let cert_priv = [0x33u8; 48];
        let server_x25519_priv = [0x22u8; 32];
        let server_random = [0xbbu8; 32];
        let base_self =
            TlsServerConfig::new_self_signed_p384(cert_priv, server_x25519_priv, server_random);
        // Pack a 4-certificate (~4.1 KiB) Generation Y-sized chain so server flight spans 4 TCP segments.
        let leaf_raw = &base_self.cert_der[3..base_self.cert_len - 2];
        let fake_inter_a = [0x30u8; 1150];
        let fake_inter_b = [0x30u8; 1200];
        let fake_cross_root = [0x30u8; 1380];
        let mut chain_entries = [0u8; 6144];
        let mut chain_len = 0usize;
        for cert in [
            leaf_raw,
            &fake_inter_a[..],
            &fake_inter_b[..],
            &fake_cross_root[..],
        ] {
            let clen = cert.len();
            chain_entries[chain_len] = 0x00;
            chain_entries[chain_len + 1] = ((clen >> 8) & 0xff) as u8;
            chain_entries[chain_len + 2] = (clen & 0xff) as u8;
            chain_entries[chain_len + 3..chain_len + 3 + clen].copy_from_slice(cert);
            chain_entries[chain_len + 3 + clen] = 0x00;
            chain_entries[chain_len + 4 + clen] = 0x00;
            chain_len += 5 + clen;
        }
        assert!(chain_len > 4000);
        let tls_cfg = TlsServerConfig::from_cert_chain_p384(
            &chain_entries[..chain_len],
            cert_priv,
            server_x25519_priv,
            server_random,
        )
        .unwrap();

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::new(my_mac, 0x1234_5678);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // 1. Client SYN to port 443.
        let c_isn = 5000u32;
        let syn_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            10,
            50000,
            443,
            c_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let r = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
            .expect("SYN|ACK 443");
        let syn_ack = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(syn_ack.flags, TCP_SYN | TCP_ACK);
        let s_isn = syn_ack.seq;

        // 2. Client builds TLS 1.3 ClientHello with X25519 key_share.
        let client_x25519_priv = [0x11u8; 32];
        let client_x25519_pub = x25519_basepoint(&client_x25519_priv);
        let suite = TLS_CHACHA20_POLY1305_SHA256;
        let mut ch_rec = [0u8; 111];
        ch_rec[0] = TLS_CONTENT_HANDSHAKE;
        ch_rec[1] = 0x03;
        ch_rec[2] = 0x01;
        ch_rec[3] = 0x00;
        ch_rec[4] = 106;
        ch_rec[5] = TLS_HS_CLIENT_HELLO;
        ch_rec[6] = 0x00;
        ch_rec[7] = 0x00;
        ch_rec[8] = 102;
        ch_rec[9] = 0x03;
        ch_rec[10] = 0x03;
        ch_rec[11..43].fill(0xaa);
        ch_rec[43] = 0;
        ch_rec[44] = 0x00;
        ch_rec[45] = 0x02;
        ch_rec[46] = (suite >> 8) as u8;
        ch_rec[47] = (suite & 0xff) as u8;
        ch_rec[48] = 1;
        ch_rec[49] = 0;
        ch_rec[50] = 0x00;
        ch_rec[51] = 59;
        ch_rec[52] = (TLS_EXT_SUPPORTED_VERSIONS >> 8) as u8;
        ch_rec[53] = (TLS_EXT_SUPPORTED_VERSIONS & 0xff) as u8;
        ch_rec[54] = 0x00;
        ch_rec[55] = 0x03;
        ch_rec[56] = 0x02;
        ch_rec[57] = 0x03;
        ch_rec[58] = 0x04;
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
        ch_rec[101..111]
            .copy_from_slice(&[0x00, 0x0d, 0x00, 0x06, 0x00, 0x04, 0x04, 0x03, 0x05, 0x03]);

        let parsed = parse_client_hello_record(&ch_rec).unwrap();
        let mut ref_flight = [0u8; 8192];
        let (ref_flight_len, keys) = test_build_server_handshake_flight(
            &ch_rec[5..],
            &parsed,
            &tls_cfg.server_random,
            tls_cfg.vault.test_x25519_priv(),
            &tls_cfg.cert_der[..tls_cfg.cert_len],
            tls_cfg.vault.test_cert_priv(),
            &mut ref_flight,
        );

        let ch_frame_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            11,
            50000,
            443,
            c_isn + 1,
            s_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch_rec,
        );
        let mut server_flight = std::vec::Vec::new();
        let r_sh = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch_frame_len], &mut tx)
            .expect("server hello flight");
        let seg_sh = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_sh]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        server_flight.extend_from_slice(seg_sh.payload);
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            server_flight.extend_from_slice(seg.payload);
        }
        assert_eq!(server_flight.as_slice(), &ref_flight[..ref_flight_len]);

        // 3. Client sends encrypted Finished + encrypted HTTP GET / HTTP/1.1.
        let mut c_fin_msg = [0u8; 36];
        c_fin_msg[0] = TLS_HS_FINISHED;
        c_fin_msg[3] = 32;
        c_fin_msg[4..36].copy_from_slice(&keys.expected_client_verify_data);

        let mut client_stream = [0u8; 256];
        let c_fin_rec_len = encrypt_tls13_record(
            &keys.c_hs_keys,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c_fin_msg,
            &mut client_stream,
        );
        let http_req = b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n";
        let req_rec_len = encrypt_tls13_record(
            &keys.c_ap_keys,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            http_req,
            &mut client_stream[c_fin_rec_len..],
        );

        let req_frame_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            12,
            50000,
            443,
            c_isn + 1 + (ch_rec.len() as u32),
            s_isn
                .wrapping_add(1)
                .wrapping_add(server_flight.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &client_stream[..c_fin_rec_len + req_rec_len],
        );

        assert_eq!(TLS_APP_RECORD_MAX_PT, 16_238);
        assert_eq!(TLS_APP_RECORD_MAX_ENC, 16_260);
        assert_eq!(TCP_MSS, 1220);
        assert_eq!(TCP_MSS_V4, 1420);
        assert_eq!(TCP_INIT_CWND as usize, TLS_APP_RECORD_MAX_ENC);
        assert_eq!(TCP_SEND_WND, 16 * TLS_APP_RECORD_MAX_ENC);
        assert_eq!(TCP_ADV_WND, 65535);
        assert_eq!(state.tls_handshakes_started, 1);

        let mut app_flight = std::vec::Vec::new();
        let mut app_seg_lens = std::vec::Vec::new();
        let r_app = state
            .handle_frame_https(&content, &tls_cfg, &rx[..req_frame_len], &mut tx)
            .expect("encrypted http response");
        let seg_app = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_app]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_app.window, 65535);
        // With a 1514 B `tx` buffer, IPv4 segment payload clamps to `TCP_MSS_V4` (1420 B).
        assert_eq!(seg_app.payload.len(), TCP_MSS_V4);
        app_seg_lens.push(seg_app.payload.len());
        app_flight.extend_from_slice(seg_app.payload);
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg.window, 65535);
            app_seg_lens.push(seg.payload.len());
            app_flight.extend_from_slice(seg.payload);
        }
        for &slen in &app_seg_lens[..app_seg_lens.len() - 1] {
            assert_eq!(slen, TCP_MSS_V4);
        }
        // Streaming and keep-alive requests do NOT increment `tls_handshakes_started`.
        assert_eq!(state.tls_handshakes_started, 1);

        let mut pos = 0usize;
        let mut s_seq = 0u64;
        let mut plain_resp = std::vec::Vec::new();
        while pos < app_flight.len() {
            let rlen = check_record_complete(&app_flight[pos..]).unwrap();
            let mut pt = [0u8; 16640];
            let (ct, pt_len) = decrypt_tls13_record(
                &keys.s_ap_keys,
                s_seq,
                &app_flight[pos..pos + rlen],
                &mut pt,
            )
            .unwrap();
            s_seq += 1;
            pos += rlen;
            assert_eq!(ct, TLS_CONTENT_APPLICATION_DATA);
            plain_resp.extend_from_slice(&pt[..pt_len]);
        }
        assert!(plain_resp.starts_with(b"HTTP/1.1 200 OK\r\n"));
        assert!(plain_resp.ends_with(&large_html));
        assert!(
            s_seq >= 1,
            "expected >= 1 app record on keep-alive response 1"
        );
        assert_eq!(state.https_requests_served, 1);
        assert_eq!(state.last_https_status, 200);

        // 4. Send a second HTTP/1.1 request (`Connection: close`) over the SAME TLS 1.3 session!
        let http_req_2 = b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n";
        let mut req2_stream = [0u8; 256];
        let req2_rec_len = encrypt_tls13_record(
            &keys.c_ap_keys,
            1,
            TLS_CONTENT_APPLICATION_DATA,
            http_req_2,
            &mut req2_stream,
        );
        let c_seq_req2 = c_isn + 1 + (ch_rec.len() as u32) + ((c_fin_rec_len + req_rec_len) as u32);
        let s_ack_req2 = s_isn
            .wrapping_add(1)
            .wrapping_add(server_flight.len() as u32)
            .wrapping_add(app_flight.len() as u32);
        let req2_frame_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            13,
            50000,
            443,
            c_seq_req2,
            s_ack_req2,
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &req2_stream[..req2_rec_len],
        );
        let mut app_flight_2 = std::vec::Vec::new();
        let r_app2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..req2_frame_len], &mut tx)
            .expect("encrypted keep-alive http response 2");
        let seg_app2 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_app2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        app_flight_2.extend_from_slice(seg_app2.payload);
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            app_flight_2.extend_from_slice(seg.payload);
        }

        let mut pos2 = 0usize;
        let mut plain_resp_2 = std::vec::Vec::new();
        let mut saw_close_notify = false;
        while pos2 < app_flight_2.len() {
            let rlen = check_record_complete(&app_flight_2[pos2..]).unwrap();
            let mut pt = [0u8; 16640];
            let (ct, pt_len) = decrypt_tls13_record(
                &keys.s_ap_keys,
                s_seq,
                &app_flight_2[pos2..pos2 + rlen],
                &mut pt,
            )
            .unwrap();
            s_seq += 1;
            pos2 += rlen;
            if ct == TLS_CONTENT_APPLICATION_DATA {
                plain_resp_2.extend_from_slice(&pt[..pt_len]);
            } else {
                assert_eq!(ct, TLS_CONTENT_ALERT);
                assert_eq!(&pt[..pt_len], &[0x01, 0x00]);
                saw_close_notify = true;
            }
        }
        assert!(plain_resp_2.starts_with(b"HTTP/1.1 200 OK\r\n"));
        assert!(plain_resp_2.ends_with(&large_html));
        assert!(
            saw_close_notify,
            "Connection: close must emit TLS close_notify"
        );
        assert_eq!(state.https_requests_served, 2);
    });
}

#[test]
fn stateless_psk_resumption_over_tcp_netstate() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::sha256::{
            Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, sha256,
        };
        use uws_tls::x25519::{x25519, x25519_basepoint};
        use uws_tls::{
            STATELESS_TICKET_LEN, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE,
            TLS_EXT_KEY_SHARE, TLS_EXT_PRE_SHARED_KEY, TLS_EXT_PSK_KEY_EXCHANGE_MODES,
            TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519, TLS_HS_CLIENT_HELLO, TLS_HS_FINISHED,
            TLS_HS_NEW_SESSION_TICKET, TLS_PSK_DHE_KE, check_record_complete, compute_psk_binder,
            decrypt_tls13_record, derive_client_handshake_keys, encrypt_tls13_record,
            parse_server_hello_record, verify_server_finished_and_derive_app_keys,
        };

        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/plain; charset=utf-8\r\n",
            identity: b"resumed hello!",
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let ticket_key = [0x7au8; 32];
        let mut tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x44u8; 48], [0x55u8; 32], [0x66u8; 32])
                .with_ticket_key(Some(ticket_key));

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::zeroed();
        state.reset_in_place(my_mac, 0x1111_2222);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_syn_cookie_epoch(28_000_000); // ~1.792e9 unix secs

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // --- Connection 1: Full TLS 1.3 handshake -> receives NewSessionTicket + 200 OK ---
        let c1_isn = 100_000u32;
        let syn1 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            52001,
            443,
            c1_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let r_sa1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn1], &mut tx)
            .unwrap();
        let s1_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_sa1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        let c1_priv = [0x21u8; 32];
        let c1_pub = x25519_basepoint(&c1_priv);
        let mut ch1 = [0u8; 256];
        let ch1_len = uws_tls::build_client_hello_record(
            b"example.com",
            &[0x11u8; 32],
            &[0x22u8; 32],
            &c1_pub,
            true,
            &mut ch1,
        );

        let ch1_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            52001,
            443,
            c1_isn + 1,
            s1_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch1[..ch1_len],
        );
        let mut flight1 = std::vec::Vec::new();
        let rf1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch1_frame], &mut tx)
            .unwrap();
        flight1.extend_from_slice(
            TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rf1]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload,
        );
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            flight1.extend_from_slice(
                TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload,
            );
        }
        assert!(
            flight1.len() > 500,
            "full handshake flight includes cert + P-256 signature"
        );
        assert_eq!(state.tls_resumptions_served, 0);

        // Client 1 processes server flight
        let sh1 = parse_server_hello_record(&flight1).unwrap();
        assert_eq!(sh1.cipher_suite, TLS_CHACHA20_POLY1305_SHA256);
        let mut tr1 = Sha256::new();
        tr1.update(&ch1[5..ch1_len]);
        tr1.update(&flight1[5..sh1.record_len]);
        let c1_hs = derive_client_handshake_keys(
            &ch1[5..ch1_len],
            &flight1[5..sh1.record_len],
            &sh1,
            &c1_priv,
        );

        // Decrypt EE, Cert, CV, Finished from flight1
        let mut fpos = sh1.record_len + 6; // skip ServerHello + CCS
        let mut hs_seq = 0u64;
        let mut hs_stream = std::vec::Vec::new();
        while fpos < flight1.len() {
            let rlen = check_record_complete(&flight1[fpos..]).unwrap();
            let mut pt = [0u8; 2048];
            let (ct, plen) = decrypt_tls13_record(
                &c1_hs.s_hs_keys,
                hs_seq,
                &flight1[fpos..fpos + rlen],
                &mut pt,
            )
            .unwrap();
            assert_eq!(ct, TLS_CONTENT_HANDSHAKE);
            hs_stream.extend_from_slice(&pt[..plen]);
            hs_seq += 1;
            fpos += rlen;
        }
        let mut m_off = 0usize;
        let mut c1_fin_rec = [0u8; 64];
        let mut c1_fin_len = 0usize;
        let mut c1_ap_keys = None;
        let mut s1_ap_keys = None;
        while m_off + 4 <= hs_stream.len() {
            let htype = hs_stream[m_off];
            let blen = uws_tls::read_u24_be(&hs_stream, m_off + 1);
            let mlen = 4 + blen;
            if htype == TLS_HS_FINISHED {
                let th_before = tr1.clone().finalize();
                let mut svd = [0u8; 32];
                svd.copy_from_slice(&hs_stream[m_off + 4..m_off + 36]);
                tr1.update(&hs_stream[m_off..m_off + 36]);
                let th_after_sfin1 = tr1.clone().finalize();
                let (fl, cap, sap) = verify_server_finished_and_derive_app_keys(
                    &c1_hs,
                    &th_before,
                    &svd,
                    &th_after_sfin1,
                    &mut c1_fin_rec,
                )
                .unwrap();
                c1_fin_len = fl;
                c1_ap_keys = Some(cap);
                s1_ap_keys = Some(sap);
                break;
            }
            tr1.update(&hs_stream[m_off..m_off + mlen]);
            m_off += mlen;
        }
        let c1_ap = c1_ap_keys.unwrap();
        let s1_ap = s1_ap_keys.unwrap();

        // Update client transcript with ClientFinished plaintext (c1_fin_rec decrypted or reconstructed)
        let mut cfin_pt = [0u8; 64];
        let (_, cfin_pt_len) =
            decrypt_tls13_record(&c1_hs.c_hs_keys, 0, &c1_fin_rec[..c1_fin_len], &mut cfin_pt)
                .unwrap();
        tr1.update(&cfin_pt[..cfin_pt_len]);
        let th_cfin1 = tr1.finalize();

        // Derive client-side resumption_master_secret
        let empty_hash = sha256(&[]);
        let derived_1 = derive_secret(&c1_hs.handshake_secret, b"derived", &empty_hash);
        let master_secret1 = hkdf_extract(&derived_1, &[0u8; 32]);
        let res_master1 = derive_secret(&master_secret1, b"res master", &th_cfin1);

        // Send ClientFinished + HTTP GET /
        let req_bytes = b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n";
        let mut req1_enc = [0u8; 128];
        let req1_enc_len = encrypt_tls13_record(
            &c1_ap,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            req_bytes,
            &mut req1_enc,
        );
        let mut c1_flight2 = std::vec::Vec::new();
        c1_flight2.extend_from_slice(&c1_fin_rec[..c1_fin_len]);
        c1_flight2.extend_from_slice(&req1_enc[..req1_enc_len]);

        let c1_f2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            3,
            52001,
            443,
            c1_isn + 1 + (ch1_len as u32),
            s1_isn.wrapping_add(1).wrapping_add(flight1.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c1_flight2,
        );
        let mut s1_post = std::vec::Vec::new();
        let rp1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..c1_f2_frame], &mut tx)
            .unwrap();
        s1_post.extend_from_slice(
            TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rp1]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload,
        );
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            s1_post.extend_from_slice(
                TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload,
            );
        }

        // Record 0 of `s1_post` is encrypted `NewSessionTicket` (`s_ap_seq = 0`); Record 1 is HTTP `200 OK` (`s_ap_seq = 1`)!
        let nst_rlen = check_record_complete(&s1_post).unwrap();
        let mut nst_pt = [0u8; 256];
        let (nst_ct, nst_plen) =
            decrypt_tls13_record(&s1_ap, 0, &s1_post[..nst_rlen], &mut nst_pt).unwrap();
        assert_eq!(nst_ct, TLS_CONTENT_HANDSHAKE);
        assert_eq!(nst_pt[0], TLS_HS_NEW_SESSION_TICKET);
        let ticket_nonce_len = nst_pt[12] as usize;
        let ticket_nonce = &nst_pt[13..13 + ticket_nonce_len];
        let tlen_off = 13 + ticket_nonce_len;
        let ticket_len = uws_tls::read_u16_be(&nst_pt, tlen_off) as usize;
        assert_eq!(ticket_len, STATELESS_TICKET_LEN);
        let mut ticket = [0u8; STATELESS_TICKET_LEN];
        ticket.copy_from_slice(&nst_pt[tlen_off + 2..tlen_off + 2 + STATELESS_TICKET_LEN]);
        let mut resumption_psk = [0u8; 32];
        hkdf_expand_label(
            &res_master1,
            b"resumption",
            ticket_nonce,
            &mut resumption_psk,
        );
        let _ = nst_plen;

        let app1_rlen = check_record_complete(&s1_post[nst_rlen..]).unwrap();
        let mut app1_pt = [0u8; 512];
        let (app1_ct, app1_plen) = decrypt_tls13_record(
            &s1_ap,
            1,
            &s1_post[nst_rlen..nst_rlen + app1_rlen],
            &mut app1_pt,
        )
        .unwrap();
        assert_eq!(app1_ct, TLS_CONTENT_APPLICATION_DATA);
        assert!(app1_pt[..app1_plen].ends_with(b"resumed hello!"));

        // --- Connection 2: Rotate server ephemeral X25519 + random, connect with PSK+DHE ticket! ---
        tls_cfg
            .vault
            .set_x25519_priv(uws_tls::Secret::new([0x77u8; 32]));
        tls_cfg.server_random = [0x88u8; 32];

        let c2_isn = 200_000u32;
        let syn2 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            10,
            52002,
            443,
            c2_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let r_sa2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn2], &mut tx)
            .unwrap();
        let s2_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_sa2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        // Build PSK+DHE ClientHello
        let c2_priv = [0x31u8; 32];
        let c2_pub = x25519_basepoint(&c2_priv);
        let mut ch2 = [0u8; 512];
        let mut pos = 9usize;
        ch2[pos] = 0x03;
        ch2[pos + 1] = 0x03;
        pos += 2;
        ch2[pos..pos + 32].copy_from_slice(&[0x99u8; 32]);
        pos += 32;
        ch2[pos] = 32;
        pos += 1;
        ch2[pos..pos + 32].copy_from_slice(&[0xaau8; 32]);
        pos += 32;
        uws_tls::write_u16_be(&mut ch2, pos, 2);
        uws_tls::write_u16_be(&mut ch2, pos + 2, TLS_CHACHA20_POLY1305_SHA256);
        pos += 4;
        ch2[pos] = 1;
        ch2[pos + 1] = 0;
        pos += 2;
        let exts_len_off = pos;
        pos += 2;
        let exts_start = pos;
        // supported_versions
        uws_tls::write_u16_be(&mut ch2, pos, TLS_EXT_SUPPORTED_VERSIONS);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 3);
        ch2[pos + 4] = 2;
        uws_tls::write_u16_be(&mut ch2, pos + 5, 0x0304);
        pos += 7;
        // key_share
        uws_tls::write_u16_be(&mut ch2, pos, TLS_EXT_KEY_SHARE);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 38);
        uws_tls::write_u16_be(&mut ch2, pos + 4, 36);
        uws_tls::write_u16_be(&mut ch2, pos + 6, TLS_GROUP_X25519);
        uws_tls::write_u16_be(&mut ch2, pos + 8, 32);
        ch2[pos + 10..pos + 42].copy_from_slice(&c2_pub);
        pos += 42;
        // psk_key_exchange_modes
        uws_tls::write_u16_be(&mut ch2, pos, TLS_EXT_PSK_KEY_EXCHANGE_MODES);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 2);
        ch2[pos + 4] = 1;
        ch2[pos + 5] = TLS_PSK_DHE_KE;
        pos += 6;
        // pre_shared_key (last extension)
        uws_tls::write_u16_be(&mut ch2, pos, TLS_EXT_PRE_SHARED_KEY);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 113);
        pos += 4;
        uws_tls::write_u16_be(&mut ch2, pos, 76);
        uws_tls::write_u16_be(&mut ch2, pos + 2, STATELESS_TICKET_LEN as u16);
        ch2[pos + 4..pos + 4 + STATELESS_TICKET_LEN].copy_from_slice(&ticket);
        pos += 2 + 76;
        let binders_off = pos;
        uws_tls::write_u16_be(&mut ch2, pos, 33);
        ch2[pos + 2] = 32;
        let binder_val_off = pos + 3;
        pos += 2 + 33;

        let exts_len = pos - exts_start;
        uws_tls::write_u16_be(&mut ch2, exts_len_off, exts_len as u16);
        let hs2_len = pos - 5;
        let ch2_body_len = hs2_len - 4;
        ch2[0] = TLS_CONTENT_HANDSHAKE;
        ch2[1] = 0x03;
        ch2[2] = 0x01;
        uws_tls::write_u16_be(&mut ch2, 3, hs2_len as u16);
        ch2[5] = TLS_HS_CLIENT_HELLO;
        ch2[6] = 0x00;
        ch2[7] = ((ch2_body_len >> 8) & 0xff) as u8;
        ch2[8] = (ch2_body_len & 0xff) as u8;
        let trunc_hash2 = sha256(&ch2[5..binders_off]);
        let binder2 = compute_psk_binder(&resumption_psk, &trunc_hash2);
        ch2[binder_val_off..binder_val_off + 32].copy_from_slice(&binder2);
        let ch2_len = pos;

        let ch2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            11,
            52002,
            443,
            c2_isn + 1,
            s2_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch2[..ch2_len],
        );
        let rf2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch2_frame], &mut tx)
            .unwrap();
        let flight2 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        assert!(state.poll_tcp_tx(&content, &mut tx).is_none());

        // Resumed server flight fits in a SINGLE 225-byte TCP segment with ZERO P-256 signature!
        assert_eq!(state.tls_resumptions_served, 1);
        assert!(
            flight2.len() <= 225,
            "expected compact resumed flight <= 225B, got {}",
            flight2.len()
        );

        // Client 2 derives PSK+DHE keys, sends Finished + GET /, and decrypts 200 OK!
        let sh2 = parse_server_hello_record(&flight2).unwrap();
        let mut tr2 = Sha256::new();
        tr2.update(&ch2[5..ch2_len]);
        tr2.update(&flight2[5..sh2.record_len]);
        let th_ch_sh2 = tr2.clone().finalize();

        let early2 = hkdf_extract(&[0u8; 32], &resumption_psk);
        let derived0_2 = derive_secret(&early2, b"derived", &empty_hash);
        let dhe2 = x25519(&c2_priv, &sh2.server_x25519_pub);
        let hs_sec2 = hkdf_extract(&derived0_2, &dhe2);
        let c2_hs_tr = derive_secret(&hs_sec2, b"c hs traffic", &th_ch_sh2);
        let s2_hs_tr = derive_secret(&hs_sec2, b"s hs traffic", &th_ch_sh2);
        let c2_hs_keys = uws_tls::derive_traffic_keys(sh2.cipher_suite, &c2_hs_tr);
        let s2_hs_keys = uws_tls::derive_traffic_keys(sh2.cipher_suite, &s2_hs_tr);

        let mut p2 = sh2.record_len + 6;
        let r_ee = check_record_complete(&flight2[p2..]).unwrap();
        let mut pt_ee = [0u8; 64];
        let (_, ee_len) =
            decrypt_tls13_record(&s2_hs_keys, 0, &flight2[p2..p2 + r_ee], &mut pt_ee).unwrap();
        tr2.update(&pt_ee[..ee_len]);
        p2 += r_ee;

        let r_fin = check_record_complete(&flight2[p2..]).unwrap();
        let mut pt_fin = [0u8; 64];
        let (_, fin_len) =
            decrypt_tls13_record(&s2_hs_keys, 1, &flight2[p2..p2 + r_fin], &mut pt_fin).unwrap();
        assert_eq!(pt_fin[0], TLS_HS_FINISHED);
        tr2.update(&pt_fin[..fin_len]);
        let th_sfin2 = tr2.finalize();

        let derived1_2 = derive_secret(&hs_sec2, b"derived", &empty_hash);
        let master2 = hkdf_extract(&derived1_2, &[0u8; 32]);
        let c2_ap_tr = derive_secret(&master2, b"c ap traffic", &th_sfin2);
        let s2_ap_tr = derive_secret(&master2, b"s ap traffic", &th_sfin2);
        let c2_ap = uws_tls::derive_traffic_keys(sh2.cipher_suite, &c2_ap_tr);
        let s2_ap = uws_tls::derive_traffic_keys(sh2.cipher_suite, &s2_ap_tr);

        let mut c2_fin_key = [0u8; 32];
        hkdf_expand_label(&c2_hs_tr, b"finished", &[], &mut c2_fin_key);
        let c2_vd = hmac_sha256(&c2_fin_key, &th_sfin2);
        let mut c2_fin_hs = [0u8; 36];
        c2_fin_hs[0] = TLS_HS_FINISHED;
        c2_fin_hs[3] = 32;
        c2_fin_hs[4..36].copy_from_slice(&c2_vd);
        let mut c2_fin_rec = [0u8; 64];
        let c2_fin_rec_len = encrypt_tls13_record(
            &c2_hs_keys,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c2_fin_hs,
            &mut c2_fin_rec,
        );

        let mut req2_enc = [0u8; 128];
        let req2_enc_len = encrypt_tls13_record(
            &c2_ap,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            req_bytes,
            &mut req2_enc,
        );
        let mut c2_flight2 = std::vec::Vec::new();
        c2_flight2.extend_from_slice(&c2_fin_rec[..c2_fin_rec_len]);
        c2_flight2.extend_from_slice(&req2_enc[..req2_enc_len]);

        let c2_f2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            12,
            52002,
            443,
            c2_isn + 1 + (ch2_len as u32),
            s2_isn.wrapping_add(1).wrapping_add(flight2.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c2_flight2,
        );
        let rp2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..c2_f2_frame], &mut tx)
            .unwrap();
        let app2_wire = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rp2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        let mut app2_pt = [0u8; 512];
        let (app2_ct, app2_plen) =
            decrypt_tls13_record(&s2_ap, 0, &app2_wire, &mut app2_pt).unwrap();
        assert_eq!(app2_ct, TLS_CONTENT_APPLICATION_DATA);
        assert!(app2_pt[..app2_plen].ends_with(b"resumed hello!"));
        assert_eq!(state.https_requests_served, 2);
    });
}

#[test]
fn test_ticket_key_rotation_dual_stek_overlap_and_eviction() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::sha256::{
            Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, sha256,
        };
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            STATELESS_TICKET_LEN, TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE, TLS_EXT_PRE_SHARED_KEY,
            TLS_EXT_PSK_KEY_EXCHANGE_MODES, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519,
            TLS_HS_CLIENT_HELLO, TLS_HS_FINISHED, TLS_HS_NEW_SESSION_TICKET, TLS_PSK_DHE_KE,
            check_record_complete, compute_psk_binder, decrypt_tls13_record,
            derive_client_handshake_keys, encrypt_tls13_record, parse_server_hello_record,
            verify_server_finished_and_derive_app_keys,
        };

        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"stek rotation ok",
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let k1 = [0x11u8; 32];
        let k2 = [0x22u8; 32];
        let k3 = [0x33u8; 32];
        let mut tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x44u8; 48], [0x55u8; 32], [0x66u8; 32])
                .with_ticket_key(Some(k1));
        assert_eq!(tls_cfg.vault.test_ticket_key(), Some(k1));
        assert_eq!(tls_cfg.vault.test_prev_ticket_key(), None);

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::zeroed();
        state.reset_in_place(my_mac, 0x7777_8888);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_syn_cookie_epoch(28_000_000);

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // Helper closure to build a PSK+DHE ClientHello record offering `(ticket, psk)`
        let build_psk_ch = |c_pub: &[u8; 32],
                            ticket: &[u8; STATELESS_TICKET_LEN],
                            psk: &[u8; 32],
                            rand_byte: u8|
         -> std::vec::Vec<u8> {
            let mut ch = [0u8; 512];
            let mut pos = 9usize;
            ch[pos] = 0x03;
            ch[pos + 1] = 0x03;
            pos += 2;
            ch[pos..pos + 32].copy_from_slice(&[rand_byte; 32]);
            pos += 32;
            ch[pos] = 32;
            pos += 1;
            ch[pos..pos + 32].copy_from_slice(&[0xaau8; 32]);
            pos += 32;
            uws_tls::write_u16_be(&mut ch, pos, 2);
            uws_tls::write_u16_be(&mut ch, pos + 2, TLS_CHACHA20_POLY1305_SHA256);
            pos += 4;
            ch[pos] = 1;
            ch[pos + 1] = 0;
            pos += 2;
            let exts_len_off = pos;
            pos += 2;
            let exts_start = pos;
            uws_tls::write_u16_be(&mut ch, pos, TLS_EXT_SUPPORTED_VERSIONS);
            uws_tls::write_u16_be(&mut ch, pos + 2, 3);
            ch[pos + 4] = 2;
            uws_tls::write_u16_be(&mut ch, pos + 5, 0x0304);
            pos += 7;
            uws_tls::write_u16_be(&mut ch, pos, TLS_EXT_KEY_SHARE);
            uws_tls::write_u16_be(&mut ch, pos + 2, 38);
            uws_tls::write_u16_be(&mut ch, pos + 4, 36);
            uws_tls::write_u16_be(&mut ch, pos + 6, TLS_GROUP_X25519);
            uws_tls::write_u16_be(&mut ch, pos + 8, 32);
            ch[pos + 10..pos + 42].copy_from_slice(c_pub);
            pos += 42;
            uws_tls::write_u16_be(&mut ch, pos, TLS_EXT_PSK_KEY_EXCHANGE_MODES);
            uws_tls::write_u16_be(&mut ch, pos + 2, 2);
            ch[pos + 4] = 1;
            ch[pos + 5] = TLS_PSK_DHE_KE;
            pos += 6;
            // signature_algorithms (0x000d): 0x0403, 0x0503
            ch[pos..pos + 10]
                .copy_from_slice(&[0x00, 0x0d, 0x00, 0x06, 0x00, 0x04, 0x04, 0x03, 0x05, 0x03]);
            pos += 10;
            uws_tls::write_u16_be(&mut ch, pos, TLS_EXT_PRE_SHARED_KEY);
            uws_tls::write_u16_be(&mut ch, pos + 2, 113);
            pos += 4;
            uws_tls::write_u16_be(&mut ch, pos, 76);
            uws_tls::write_u16_be(&mut ch, pos + 2, STATELESS_TICKET_LEN as u16);
            ch[pos + 4..pos + 4 + STATELESS_TICKET_LEN].copy_from_slice(ticket);
            pos += 2 + 76;
            let binders_off = pos;
            uws_tls::write_u16_be(&mut ch, pos, 33);
            ch[pos + 2] = 32;
            let binder_val_off = pos + 3;
            pos += 2 + 33;

            let exts_len = pos - exts_start;
            uws_tls::write_u16_be(&mut ch, exts_len_off, exts_len as u16);
            let hs_len = pos - 5;
            let body_len = hs_len - 4;
            ch[0] = TLS_CONTENT_HANDSHAKE;
            ch[1] = 0x03;
            ch[2] = 0x01;
            uws_tls::write_u16_be(&mut ch, 3, hs_len as u16);
            ch[5] = TLS_HS_CLIENT_HELLO;
            ch[6] = 0x00;
            ch[7] = ((body_len >> 8) & 0xff) as u8;
            ch[8] = (body_len & 0xff) as u8;
            let trunc_hash = sha256(&ch[5..binders_off]);
            let binder = compute_psk_binder(psk, &trunc_hash);
            ch[binder_val_off..binder_val_off + 32].copy_from_slice(&binder);
            ch[..pos].to_vec()
        };

        // 1. Full handshake under K1 -> obtain `ticket_k1` and `psk_k1`
        let c1_isn = 10_000u32;
        let syn1 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            54001,
            443,
            c1_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn1], &mut tx)
            .unwrap();
        let s1_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        let c1_priv = [0x41u8; 32];
        let c1_pub = x25519_basepoint(&c1_priv);
        let mut ch1 = [0u8; 256];
        let ch1_len = uws_tls::build_client_hello_record(
            b"uws.test",
            &[0x12u8; 32],
            &[0x23u8; 32],
            &c1_pub,
            true,
            &mut ch1,
        );
        let ch1_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            54001,
            443,
            c1_isn + 1,
            s1_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch1[..ch1_len],
        );
        let rf1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch1_frame], &mut tx)
            .unwrap();
        let mut flight1 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            flight1.extend_from_slice(
                TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload,
            );
        }

        let sh1 = parse_server_hello_record(&flight1).unwrap();
        let mut tr1 = Sha256::new();
        tr1.update(&ch1[5..ch1_len]);
        tr1.update(&flight1[5..sh1.record_len]);
        let c1_hs = derive_client_handshake_keys(
            &ch1[5..ch1_len],
            &flight1[5..sh1.record_len],
            &sh1,
            &c1_priv,
        );
        let mut fpos = sh1.record_len + 6;
        let mut hs_seq = 0u64;
        let mut hs_stream = std::vec::Vec::new();
        while fpos < flight1.len() {
            let rlen = check_record_complete(&flight1[fpos..]).unwrap();
            let mut pt = [0u8; 2048];
            let (_, plen) = decrypt_tls13_record(
                &c1_hs.s_hs_keys,
                hs_seq,
                &flight1[fpos..fpos + rlen],
                &mut pt,
            )
            .unwrap();
            hs_stream.extend_from_slice(&pt[..plen]);
            hs_seq += 1;
            fpos += rlen;
        }
        let mut m_off = 0usize;
        let mut c1_fin_rec = [0u8; 64];
        let mut c1_fin_len = 0usize;
        let mut s1_ap_keys = None;
        while m_off + 4 <= hs_stream.len() {
            let htype = hs_stream[m_off];
            let blen = uws_tls::read_u24_be(&hs_stream, m_off + 1);
            let mlen = 4 + blen;
            if htype == TLS_HS_FINISHED {
                let th_before = tr1.clone().finalize();
                let mut svd = [0u8; 32];
                svd.copy_from_slice(&hs_stream[m_off + 4..m_off + 36]);
                tr1.update(&hs_stream[m_off..m_off + 36]);
                let th_after_sfin1 = tr1.clone().finalize();
                let (fl, _cap, sap) = verify_server_finished_and_derive_app_keys(
                    &c1_hs,
                    &th_before,
                    &svd,
                    &th_after_sfin1,
                    &mut c1_fin_rec,
                )
                .unwrap();
                c1_fin_len = fl;
                s1_ap_keys = Some(sap);
                break;
            }
            tr1.update(&hs_stream[m_off..m_off + mlen]);
            m_off += mlen;
        }
        let s1_ap = s1_ap_keys.unwrap();
        let mut cfin_plain = [0u8; 64];
        let (_, cfin_plen) = decrypt_tls13_record(
            &c1_hs.c_hs_keys,
            0,
            &c1_fin_rec[..c1_fin_len],
            &mut cfin_plain,
        )
        .unwrap();
        tr1.update(&cfin_plain[..cfin_plen]);
        let empty_hash = sha256(&[]);
        let d1 = derive_secret(&c1_hs.handshake_secret, b"derived", &empty_hash);
        let ms1 = hkdf_extract(&d1, &[0u8; 32]);
        let res_ms1 = derive_secret(&ms1, b"res master", &tr1.finalize());

        let cf1_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            3,
            54001,
            443,
            c1_isn + 1 + (ch1_len as u32),
            s1_isn.wrapping_add(1).wrapping_add(flight1.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c1_fin_rec[..c1_fin_len],
        );
        let r_nst1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..cf1_frame], &mut tx)
            .unwrap();
        let nst1_wire = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_nst1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload;
        let mut nst1_pt = [0u8; 256];
        let (_, _) = decrypt_tls13_record(&s1_ap, 0, nst1_wire, &mut nst1_pt).unwrap();
        assert_eq!(nst1_pt[0], TLS_HS_NEW_SESSION_TICKET);
        let tn1_len = nst1_pt[12] as usize;
        let mut ticket_k1 = [0u8; STATELESS_TICKET_LEN];
        ticket_k1.copy_from_slice(&nst1_pt[15 + tn1_len..15 + tn1_len + STATELESS_TICKET_LEN]);
        let mut psk_k1 = [0u8; 32];
        hkdf_expand_label(
            &res_ms1,
            b"resumption",
            &nst1_pt[13..13 + tn1_len],
            &mut psk_k1,
        );

        // 2. Rotate STEK `K1 -> K2`: `ticket_k1` MUST still resume via `prev_ticket_key == Some(K1)`
        //    AND the server must issue a fresh ticket under `K2`!
        tls_cfg.rotate_ticket_key(k2);
        assert_eq!(tls_cfg.vault.test_ticket_key(), Some(k2));
        assert_eq!(tls_cfg.vault.test_prev_ticket_key(), Some(k1));

        let c2_isn = 20_000u32;
        let syn2 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            10,
            54002,
            443,
            c2_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn2], &mut tx)
            .unwrap();
        let s2_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;
        let c2_priv = [0x42u8; 32];
        let c2_pub = x25519_basepoint(&c2_priv);
        let ch2_vec = build_psk_ch(&c2_pub, &ticket_k1, &psk_k1, 0x51);
        let ch2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            11,
            54002,
            443,
            c2_isn + 1,
            s2_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch2_vec,
        );
        let rf2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch2_frame], &mut tx)
            .unwrap();
        let flight2 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        assert_eq!(state.tls_resumptions_served, 1);
        assert!(flight2.len() <= 225);

        // Complete resumed Client 2 Finished + GET / to verify full HTTP response over rotated K1 overlap
        let sh2 = parse_server_hello_record(&flight2).unwrap();
        let mut tr2 = Sha256::new();
        tr2.update(&ch2_vec[5..]);
        tr2.update(&flight2[5..sh2.record_len]);
        let th_ch_sh2 = tr2.clone().finalize();
        let early2 = hkdf_extract(&[0u8; 32], &psk_k1);
        let d0_2 = derive_secret(&early2, b"derived", &empty_hash);
        let dhe2 = uws_tls::x25519::x25519(&c2_priv, &sh2.server_x25519_pub);
        let hs_sec2 = hkdf_extract(&d0_2, &dhe2);
        let c2_hs_tr = derive_secret(&hs_sec2, b"c hs traffic", &th_ch_sh2);
        let s2_hs_tr = derive_secret(&hs_sec2, b"s hs traffic", &th_ch_sh2);
        let c2_hs = uws_tls::derive_traffic_keys(sh2.cipher_suite, &c2_hs_tr);
        let s2_hs = uws_tls::derive_traffic_keys(sh2.cipher_suite, &s2_hs_tr);
        let mut p2 = sh2.record_len + 6;
        let r_ee = check_record_complete(&flight2[p2..]).unwrap();
        let mut pt2 = [0u8; 64];
        let (_, ee_len) =
            decrypt_tls13_record(&s2_hs, 0, &flight2[p2..p2 + r_ee], &mut pt2).unwrap();
        tr2.update(&pt2[..ee_len]);
        p2 += r_ee;
        let r_fin = check_record_complete(&flight2[p2..]).unwrap();
        let (_, fin_len) =
            decrypt_tls13_record(&s2_hs, 1, &flight2[p2..p2 + r_fin], &mut pt2).unwrap();
        tr2.update(&pt2[..fin_len]);
        let th_sfin2 = tr2.clone().finalize();
        let d1_2 = derive_secret(&hs_sec2, b"derived", &empty_hash);
        let ms2 = hkdf_extract(&d1_2, &[0u8; 32]);
        let c2_ap = uws_tls::derive_traffic_keys(
            sh2.cipher_suite,
            &derive_secret(&ms2, b"c ap traffic", &th_sfin2),
        );
        let s2_ap = uws_tls::derive_traffic_keys(
            sh2.cipher_suite,
            &derive_secret(&ms2, b"s ap traffic", &th_sfin2),
        );
        let mut c2_fk = [0u8; 32];
        hkdf_expand_label(&c2_hs_tr, b"finished", &[], &mut c2_fk);
        let c2_vd = hmac_sha256(&c2_fk, &th_sfin2);
        let mut c2_fin_hs = [0u8; 36];
        c2_fin_hs[0] = TLS_HS_FINISHED;
        c2_fin_hs[3] = 32;
        c2_fin_hs[4..36].copy_from_slice(&c2_vd);
        let mut c2_fin_rec = [0u8; 64];
        let c2_fin_len = encrypt_tls13_record(
            &c2_hs,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c2_fin_hs,
            &mut c2_fin_rec,
        );
        let mut req2_enc = [0u8; 128];
        let req2_len = encrypt_tls13_record(
            &c2_ap,
            0,
            uws_tls::TLS_CONTENT_APPLICATION_DATA,
            b"GET / HTTP/1.1\r\nHost: uws.test\r\n\r\n",
            &mut req2_enc,
        );
        let mut cf2_payload = std::vec::Vec::new();
        cf2_payload.extend_from_slice(&c2_fin_rec[..c2_fin_len]);
        cf2_payload.extend_from_slice(&req2_enc[..req2_len]);
        let cf2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            12,
            54002,
            443,
            c2_isn + 1 + (ch2_vec.len() as u32),
            s2_isn.wrapping_add(1).wrapping_add(flight2.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &cf2_payload,
        );
        let r_app2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..cf2_frame], &mut tx)
            .unwrap();
        let app2_wire = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_app2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload;
        let mut app2_pt = [0u8; 256];
        let (_, app2_plen) = decrypt_tls13_record(&s2_ap, 0, app2_wire, &mut app2_pt).unwrap();
        assert!(app2_pt[..app2_plen].ends_with(b"stek rotation ok"));

        // 2b. Fresh full handshake while K2 is active -> obtains `ticket_k2` sealed under `K2`
        let c2b_isn = 25_000u32;
        let syn2b = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            15,
            54012,
            443,
            c2b_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa2b = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn2b], &mut tx)
            .unwrap();
        let s2b_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa2b]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;
        let c2b_priv = [0x45u8; 32];
        let c2b_pub = x25519_basepoint(&c2b_priv);
        let mut ch2b = [0u8; 256];
        let ch2b_len = uws_tls::build_client_hello_record(
            b"uws.test",
            &[0x19u8; 32],
            &[0x29u8; 32],
            &c2b_pub,
            true,
            &mut ch2b,
        );
        let ch2b_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            16,
            54012,
            443,
            c2b_isn + 1,
            s2b_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch2b[..ch2b_len],
        );
        let rf2b = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch2b_frame], &mut tx)
            .unwrap();
        let mut flight2b = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf2b]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            flight2b.extend_from_slice(
                TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload,
            );
        }
        let sh2b = parse_server_hello_record(&flight2b).unwrap();
        let mut tr2b = Sha256::new();
        tr2b.update(&ch2b[5..ch2b_len]);
        tr2b.update(&flight2b[5..sh2b.record_len]);
        let c2b_hs = derive_client_handshake_keys(
            &ch2b[5..ch2b_len],
            &flight2b[5..sh2b.record_len],
            &sh2b,
            &c2b_priv,
        );
        let mut fp2b = sh2b.record_len + 6;
        let mut hseq2b = 0u64;
        let mut hstream2b = std::vec::Vec::new();
        while fp2b < flight2b.len() {
            let rlen = check_record_complete(&flight2b[fp2b..]).unwrap();
            let mut pt = [0u8; 2048];
            let (_, plen) = decrypt_tls13_record(
                &c2b_hs.s_hs_keys,
                hseq2b,
                &flight2b[fp2b..fp2b + rlen],
                &mut pt,
            )
            .unwrap();
            hstream2b.extend_from_slice(&pt[..plen]);
            hseq2b += 1;
            fp2b += rlen;
        }
        let mut mo2b = 0usize;
        let mut c2b_fin_rec = [0u8; 64];
        let mut c2b_fin_len = 0usize;
        let mut s2b_ap_opt = None;
        while mo2b + 4 <= hstream2b.len() {
            let htype = hstream2b[mo2b];
            let mlen = 4 + uws_tls::read_u24_be(&hstream2b, mo2b + 1);
            if htype == TLS_HS_FINISHED {
                let th_b = tr2b.clone().finalize();
                let mut svd = [0u8; 32];
                svd.copy_from_slice(&hstream2b[mo2b + 4..mo2b + 36]);
                tr2b.update(&hstream2b[mo2b..mo2b + 36]);
                let th_a = tr2b.clone().finalize();
                let (fl, _cap, sap) = verify_server_finished_and_derive_app_keys(
                    &c2b_hs,
                    &th_b,
                    &svd,
                    &th_a,
                    &mut c2b_fin_rec,
                )
                .unwrap();
                c2b_fin_len = fl;
                s2b_ap_opt = Some(sap);
                break;
            }
            tr2b.update(&hstream2b[mo2b..mo2b + mlen]);
            mo2b += mlen;
        }
        let s2b_ap = s2b_ap_opt.unwrap();
        let mut cfin2b_pt = [0u8; 64];
        let (_, cfin2b_plen) = decrypt_tls13_record(
            &c2b_hs.c_hs_keys,
            0,
            &c2b_fin_rec[..c2b_fin_len],
            &mut cfin2b_pt,
        )
        .unwrap();
        tr2b.update(&cfin2b_pt[..cfin2b_plen]);
        let ms2b = hkdf_extract(
            &derive_secret(&c2b_hs.handshake_secret, b"derived", &empty_hash),
            &[0u8; 32],
        );
        let res_ms2 = derive_secret(&ms2b, b"res master", &tr2b.finalize());
        let cf2b_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            17,
            54012,
            443,
            c2b_isn + 1 + (ch2b_len as u32),
            s2b_isn.wrapping_add(1).wrapping_add(flight2b.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c2b_fin_rec[..c2b_fin_len],
        );
        let r_nst2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..cf2b_frame], &mut tx)
            .unwrap();
        let nst2_wire = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_nst2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload;
        let mut nst2_pt = [0u8; 256];
        let (_, _) = decrypt_tls13_record(&s2b_ap, 0, nst2_wire, &mut nst2_pt).unwrap();
        assert_eq!(nst2_pt[0], TLS_HS_NEW_SESSION_TICKET);
        let tn2_len = nst2_pt[12] as usize;
        let mut ticket_k2 = [0u8; STATELESS_TICKET_LEN];
        ticket_k2.copy_from_slice(&nst2_pt[15 + tn2_len..15 + tn2_len + STATELESS_TICKET_LEN]);
        let mut psk_k2 = [0u8; 32];
        hkdf_expand_label(
            &res_ms2,
            b"resumption",
            &nst2_pt[13..13 + tn2_len],
            &mut psk_k2,
        );

        // 3. Second rotation `K2 -> K3`: `K1` is evicted!
        //    - `ticket_k2` MUST still resume (`tls_resumptions_served == 2`)
        //    - `ticket_k1` MUST NOT resume (falls back cleanly to full handshake)
        tls_cfg.rotate_ticket_key(k3);
        assert_eq!(tls_cfg.vault.test_ticket_key(), Some(k3));
        assert_eq!(tls_cfg.vault.test_prev_ticket_key(), Some(k2));

        let c3_isn = 30_000u32;
        let syn3 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            20,
            54003,
            443,
            c3_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa3 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn3], &mut tx)
            .unwrap();
        let s3_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa3]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;
        let c3_pub = x25519_basepoint(&[0x43u8; 32]);
        let ch3_vec = build_psk_ch(&c3_pub, &ticket_k2, &psk_k2, 0x61);
        let ch3_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            21,
            54003,
            443,
            c3_isn + 1,
            s3_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch3_vec,
        );
        let rf3 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch3_frame], &mut tx)
            .unwrap();
        let flight3 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf3]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        assert_eq!(state.tls_resumptions_served, 2);
        assert!(flight3.len() <= 225);

        // Offer evicted `ticket_k1`: must NOT increment `tls_resumptions_served` (clean full handshake fallback)
        let c4_isn = 40_000u32;
        let syn4 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            30,
            54004,
            443,
            c4_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa4 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn4], &mut tx)
            .unwrap();
        let s4_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa4]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;
        let c4_pub = x25519_basepoint(&[0x44u8; 32]);
        let ch4_vec = build_psk_ch(&c4_pub, &ticket_k1, &psk_k1, 0x71);
        let ch4_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            31,
            54004,
            443,
            c4_isn + 1,
            s4_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch4_vec,
        );
        let rf4 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch4_frame], &mut tx)
            .unwrap();
        let mut flight4 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf4]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            flight4.extend_from_slice(
                TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload,
            );
        }
        assert_eq!(
            state.tls_resumptions_served, 2,
            "evicted K1 STEK must not resume"
        );
        assert!(
            flight4.len() > 600,
            "evicted ticket must fall back to full Certificate + CertificateVerify flight"
        );
    });
}

#[test]
fn tcp_stale_keepalive_rst_and_graceful_idle_close() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE,
            TLS_EXT_KEY_SHARE, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519, TLS_HS_CLIENT_HELLO,
            TLS_HS_FINISHED, check_record_complete, decrypt_tls13_record, encrypt_tls13_record,
        };

        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/plain\r\nETag: \"ok\"\r\n",
            identity: b"hello idle close\n",
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let tok = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32])
                .with_origin_verify_token(Some(tok));

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::new(my_mac, 0x1234_5678);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_allow_plaintext_http(false);

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // 1. Unknown :443 4-tuple PSH|ACK (stale proxy keep-alive reuse) -> RFC 9293 RST (seq == seg.ack).
        let stale_psh = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            55001,
            443,
            12_345,
            0xabcd_ef01,
            TCP_PSH | TCP_ACK,
            65535,
            false,
            b"GET / HTTP/1.1\r\nHost: uws.test\r\n\r\n",
        );
        let r_stale = state
            .handle_frame_https(&content, &tls_cfg, &rx[..stale_psh], &mut tx)
            .expect("stale unknown PSH|ACK on :443 must emit RST");
        let eth_rst = EthFrame::parse(&tx[..r_stale]).unwrap();
        let ip_rst = Ipv4Packet::parse(eth_rst.payload).unwrap();
        let seg_rst = TcpSegment::parse(ip_rst.payload).unwrap();
        assert_eq!(eth_rst.dst_mac, peer_mac);
        assert_eq!(ip_rst.dst, peer_ip);
        assert_eq!(seg_rst.src_port, 443);
        assert_eq!(seg_rst.dst_port, 55001);
        assert_eq!(seg_rst.flags, TCP_RST);
        assert_eq!(seg_rst.seq, 0xabcd_ef01);
        assert_eq!(seg_rst.ack, 0);

        // 2. Unknown :443 4-tuple non-ACK (FIN with 5-byte payload -> seg_len = 6) -> RST|ACK.
        let non_ack = write_tcp_ipv4_frame(
            &mut rx, &my_mac, &peer_mac, &peer_ip, &my_ip, 2, 55002, 443, 8_000, 0, TCP_FIN, 65535,
            false, b"12345",
        );
        let r_non_ack = state
            .handle_frame_https(&content, &tls_cfg, &rx[..non_ack], &mut tx)
            .expect("unknown non-ACK on :443 must emit RST|ACK");
        let seg_non_ack = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_non_ack]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_non_ack.flags, TCP_RST | TCP_ACK);
        assert_eq!(seg_non_ack.seq, 0);
        assert_eq!(seg_non_ack.ack, 8_006);

        // 3. Unknown :443 incoming RST, broadcast dst MAC, and multicast dst MAC -> None.
        let in_rst = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            3,
            55003,
            443,
            9_000,
            0,
            TCP_RST,
            0,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..in_rst], &mut tx)
                .is_none()
        );
        let bcast_ack = write_tcp_ipv4_frame(
            &mut rx,
            &[0xffu8; 6],
            &peer_mac,
            &peer_ip,
            &my_ip,
            4,
            55004,
            443,
            9_000,
            1234,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..bcast_ack], &mut tx)
                .is_none()
        );
        let mcast_ack = write_tcp_ipv4_frame(
            &mut rx,
            &[0x01, 0x00, 0x5e, 0x00, 0x00, 0x01],
            &peer_mac,
            &peer_ip,
            &my_ip,
            5,
            55005,
            443,
            9_000,
            1234,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..mcast_ack], &mut tx)
                .is_none()
        );

        // 4. Unknown :80 ACK dropped when allow_plaintext_http == false, RST when true.
        let ack80 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            6,
            55006,
            80,
            7_000,
            0x2222_3333,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..ack80], &mut tx)
                .is_none()
        );
        state.set_allow_plaintext_http(true);
        let r_ack80 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ack80], &mut tx)
            .expect("unknown :80 ACK when plaintext HTTP enabled must emit RST");
        let seg_ack80 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_ack80]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_ack80.flags, TCP_RST);
        assert_eq!(seg_ack80.seq, 0x2222_3333);
        state.set_allow_plaintext_http(false);

        // 5. Valid SYN-cookie ACK while all 128 slots busy -> None (do NOT emit RST).
        let mut full_state = NetState::new(my_mac, 0x1234_5678);
        full_state.phase = PHASE_BOUND;
        full_state.ip = my_ip;
        full_state.router = peer_ip;
        full_state.router_mac = peer_mac;
        full_state.router_mac_known = true;
        for s in 0..TLS_POOL_SIZE {
            let p = 51000u16 + (s as u16);
            let syn = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                100 + (s as u16),
                p,
                443,
                20_000 + (s as u32),
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            let sa = full_state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn], &mut tx)
                .unwrap();
            let s_isn = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..sa]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .seq;
            let ack = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                300 + (s as u16),
                p,
                443,
                20_001 + (s as u32),
                s_isn.wrapping_add(1),
                TCP_ACK,
                65535,
                false,
                &[],
            );
            assert!(
                full_state
                    .handle_frame_https(&content, &tls_cfg, &rx[..ack], &mut tx)
                    .is_none()
            );
        }
        let extra_syn = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            900,
            52500,
            443,
            77_777,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let extra_sa = full_state
            .handle_frame_https(&content, &tls_cfg, &rx[..extra_syn], &mut tx)
            .unwrap();
        let extra_s_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..extra_sa]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;
        let extra_ack = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            901,
            52500,
            443,
            77_778,
            extra_s_isn.wrapping_add(1),
            TCP_ACK,
            65535,
            false,
            &[],
        );
        assert!(
            full_state
                .handle_frame_https(&content, &tls_cfg, &rx[..extra_ack], &mut tx)
                .is_none(),
            "valid SYN-cookie ACK when pool is full must drop without RST"
        );

        // 6. Active idle close: establish 2 concurrent keep-alive TLS sessions (tls[0], tls[1]),
        // expire both on the same tick 31, and confirm BOTH emit close_notify + FIN.
        let mut ch_rec = [0u8; 111];
        let c_pub = x25519_basepoint(&[0x11u8; 32]);
        let suite = TLS_CHACHA20_POLY1305_SHA256;
        ch_rec[0] = TLS_CONTENT_HANDSHAKE;
        ch_rec[1] = 0x03;
        ch_rec[2] = 0x01;
        ch_rec[4] = 106;
        ch_rec[5] = TLS_HS_CLIENT_HELLO;
        ch_rec[8] = 102;
        ch_rec[9] = 0x03;
        ch_rec[10] = 0x03;
        ch_rec[11..43].fill(0xaa);
        ch_rec[45] = 0x02;
        ch_rec[46] = (suite >> 8) as u8;
        ch_rec[47] = (suite & 0xff) as u8;
        ch_rec[48] = 1;
        ch_rec[51] = 59;
        ch_rec[52] = (TLS_EXT_SUPPORTED_VERSIONS >> 8) as u8;
        ch_rec[53] = (TLS_EXT_SUPPORTED_VERSIONS & 0xff) as u8;
        ch_rec[55] = 3;
        ch_rec[56] = 2;
        ch_rec[57] = 0x03;
        ch_rec[58] = 0x04;
        ch_rec[59] = (TLS_EXT_KEY_SHARE >> 8) as u8;
        ch_rec[60] = (TLS_EXT_KEY_SHARE & 0xff) as u8;
        ch_rec[62] = 38;
        ch_rec[64] = 36;
        ch_rec[65] = (TLS_GROUP_X25519 >> 8) as u8;
        ch_rec[66] = (TLS_GROUP_X25519 & 0xff) as u8;
        ch_rec[68] = 32;
        ch_rec[69..101].copy_from_slice(&c_pub);
        ch_rec[101..111]
            .copy_from_slice(&[0x00, 0x0d, 0x00, 0x06, 0x00, 0x04, 0x04, 0x03, 0x05, 0x03]);

        let mut req_buf =
            std::vec::Vec::from(&b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: "[..]);
        req_buf.extend_from_slice(&tok);
        req_buf.extend_from_slice(b"\r\n\r\n");

        let mut s_ap_keys_list = [Tls13ResumableSessionKeys::zeroed().s_ap_keys; 2];
        let mut s_seq_alert_list = [0u64; 2];
        let mut c_next_seq_list = [0u32; 2];
        let mut s_next_seq_list = [0u32; 2];
        let ports = [53001u16, 53002u16];

        for (slot, &cport) in ports.iter().enumerate() {
            let c_isn = 40_000u32 + (slot as u32) * 1000;
            let syn = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                20 + (slot as u16) * 10,
                cport,
                443,
                c_isn,
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            let sa = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn], &mut tx)
                .unwrap();
            let s_isn = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..sa]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .seq;
            let ch_f = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                21 + (slot as u16) * 10,
                cport,
                443,
                c_isn + 1,
                s_isn.wrapping_add(1),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &ch_rec,
            );
            let sh = state
                .handle_frame_https(&content, &tls_cfg, &rx[..ch_f], &mut tx)
                .unwrap();
            let mut hs_wire = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..sh]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload
            .len();
            while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
                hs_wire += TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload
                .len();
            }

            let skeys = state.tls[slot].keys;
            s_ap_keys_list[slot] = skeys.test_inner().s_ap_keys;
            let mut c_fin = [0u8; 36];
            c_fin[0] = TLS_HS_FINISHED;
            c_fin[3] = 32;
            c_fin[4..36].copy_from_slice(&skeys.test_inner().expected_client_verify_data);
            let mut c_flight = [0u8; 512];
            let n1 = encrypt_tls13_record(
                &skeys.test_inner().c_hs_keys,
                0,
                TLS_CONTENT_HANDSHAKE,
                &c_fin,
                &mut c_flight,
            );
            let n2 = encrypt_tls13_record(
                &skeys.test_inner().c_ap_keys,
                0,
                TLS_CONTENT_APPLICATION_DATA,
                &req_buf,
                &mut c_flight[n1..],
            );
            let c_app_end = c_isn + 1 + (ch_rec.len() as u32) + ((n1 + n2) as u32);
            let req_f = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                22 + (slot as u16) * 10,
                cport,
                443,
                c_isn + 1 + (ch_rec.len() as u32),
                s_isn.wrapping_add(1).wrapping_add(hs_wire as u32),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &c_flight[..n1 + n2],
            );
            let r_app = state
                .handle_frame_https(&content, &tls_cfg, &rx[..req_f], &mut tx)
                .unwrap();
            let mut app_wire = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r_app]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload
            .len();
            while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
                app_wire += TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload
                .len();
            }
            let s_resp_end = s_isn
                .wrapping_add(1)
                .wrapping_add(hs_wire as u32)
                .wrapping_add(app_wire as u32);
            let ack_resp = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                23 + (slot as u16) * 10,
                cport,
                443,
                c_app_end,
                s_resp_end,
                TCP_ACK,
                65535,
                false,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..ack_resp], &mut tx)
                    .is_none()
            );
            assert_eq!(state.tls[slot].state, TCP_ESTABLISHED);
            assert_eq!(state.tls[slot].tx_len, 0);
            assert_eq!(state.tls[slot].tls_stage, TLS_STAGE_APP_DATA);
            s_seq_alert_list[slot] = state.tls[slot].s_ap_seq_base;
            c_next_seq_list[slot] = c_app_end;
            s_next_seq_list[slot] = s_resp_end;
        }

        // First 30 idle ticks keep both connections open and emit nothing.
        for _ in 0..30 {
            assert!(state.poll_tcp_retransmit(&content, &mut tx).is_none());
            assert!(state.poll_tcp_tx(&content, &mut tx).is_none());
        }
        for slot in 0..2 {
            assert_eq!(state.tls[slot].state, TCP_ESTABLISHED);
        }

        // Tick 31: both expire concurrently; poll_tcp_retransmit + poll_tcp_tx drain emits BOTH close_notify + FIN frames!
        let mut emitted = std::vec::Vec::new();
        if let Some(n) = state.poll_tcp_retransmit(&content, &mut tx) {
            emitted.push(tx[..n].to_vec());
        }
        while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
            emitted.push(tx[..n].to_vec());
        }
        assert_eq!(
            emitted.len(),
            2,
            "both concurrent expiring keep-alive slots must emit close_notify + FIN"
        );

        let mut seen_ports = [false; 2];
        for frame in &emitted {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(frame).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg.flags & (TCP_FIN | TCP_ACK), TCP_FIN | TCP_ACK);
            let slot_idx = ports.iter().position(|&p| p == seg.dst_port).unwrap();
            seen_ports[slot_idx] = true;
            let rec_len = check_record_complete(seg.payload).expect("complete alert record");
            let mut pt = [0u8; 64];
            let (ctype, pt_len) = decrypt_tls13_record(
                &s_ap_keys_list[slot_idx],
                s_seq_alert_list[slot_idx],
                &seg.payload[..rec_len],
                &mut pt,
            )
            .expect("decrypt active idle close_notify");
            assert_eq!(ctype, TLS_CONTENT_ALERT);
            assert_eq!(&pt[..pt_len], &[0x01, 0x00]);
        }
        assert!(seen_ports[0] && seen_ports[1]);

        for slot in 0..2 {
            assert_eq!(state.tls[slot].state, TCP_FIN_WAIT_1);
            assert!(state.tls[slot].fin_sent);
            assert_eq!(state.tls[slot].keys.test_inner().c_hs_keys.key, [0u8; 32]);
            assert_eq!(state.tls[slot].keys.test_inner().c_ap_keys.key, [0u8; 32]);
            assert_eq!(state.tls[slot].keys.test_inner().master_secret, [0u8; 32]);
            assert_eq!(
                state.tls[slot]
                    .keys
                    .test_inner()
                    .expected_client_verify_data,
                [0u8; 32]
            );
            assert_eq!(state.tls[slot].origin_verify_token_buf, [0u8; 64]);
            assert_eq!(state.tls[slot].rx_buf, [0u8; 16648]);
            assert_eq!(state.tls[slot].http_req_buf, [0u8; 16384]);
        }

        // 7. Post-`fin_sent` late peer data on tls[0] -> immediate RST|ACK and slot closed/zeroized.
        let late_data = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            90,
            ports[0],
            443,
            c_next_seq_list[0],
            s_next_seq_list[0].wrapping_add(25),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            b"late-req",
        );
        let r_late = state
            .handle_frame_https(&content, &tls_cfg, &rx[..late_data], &mut tx)
            .expect("late peer data after fin_sent must emit RST|ACK");
        let seg_late = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_late]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_late.flags, TCP_RST | TCP_ACK);
        assert_eq!(seg_late.seq, s_next_seq_list[0].wrapping_add(25));
        assert_eq!(state.tls[0].state, TCP_CLOSED);
        assert_eq!(state.tls[0].keys.test_inner().s_ap_keys.key, [0u8; 32]);

        // Subsequent PSH|ACK after tls[0] closed hits Fix 1 stateless RST (`seq == seg.ack`).
        let after_close = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            91,
            ports[0],
            443,
            c_next_seq_list[0].wrapping_add(8),
            0x5566_7788,
            TCP_PSH | TCP_ACK,
            65535,
            false,
            b"more",
        );
        let r_after = state
            .handle_frame_https(&content, &tls_cfg, &rx[..after_close], &mut tx)
            .expect("reuse after slot closed must emit Fix 1 RST");
        let seg_after = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_after]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_after.flags, TCP_RST);
        assert_eq!(seg_after.seq, 0x5566_7788);

        // 8. Unacked close_notify + FIN on tls[1] force-closes and scrubs s_ap_keys after 7 more ticks.
        for _ in 0..7 {
            let _ = state.poll_tcp_retransmit(&content, &mut tx);
            while state.poll_tcp_tx(&content, &mut tx).is_some() {}
        }
        assert_eq!(state.tls[1].state, TCP_CLOSED);
        assert_eq!(state.tls[1].keys.test_inner().s_ap_keys.key, [0u8; 32]);
    });
}

#[test]
fn p384_server_tcp_handshake_and_sigalg_alert_close() {
    extern crate std;
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let cert_priv = uws_tls::p384::p384_keygen_from_seed(&[0x42u8; 48]);
            let tls_cfg =
                TlsServerConfig::new_self_signed_p384(cert_priv, [0x22u8; 32], [0xbbu8; 32])
                    .with_ticket_key(Some([0x77u8; 32]));
            let entries = [uws_content_format::EncodeEntry {
                path: b"/index.html",
                headers: b"Content-Type: text/html\r\n",
                identity: b"ok",
                gzip: None,
                br: None,
            }];
            let blob = uws_content_format::encode(&entries).unwrap();
            let content = Content::parse(&blob).unwrap();
            let my_mac = [0x02, 0, 0, 0, 0, 1];
            let peer_mac = [0x02, 0, 0, 0, 0, 2];
            let my_ip = [10, 0, 0, 1];
            let peer_ip = [10, 0, 0, 2];

            let mut state = NetState::new(my_mac, 0x1234_5678);
            state.phase = PHASE_BOUND;
            state.ip = my_ip;
            state.router = peer_ip;
            state.router_mac = peer_mac;
            state.router_mac_known = true;
            let mut tx = [0u8; 1600];
            let mut rx = [0u8; 1600];
            let syn_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                1,
                54001,
                443,
                1000,
                0,
                TCP_SYN,
                TCP_ADV_WND,
                false,
                &[],
            );
            let r = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
                .expect("SYN|ACK");
            let syn_ack = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let s_isn = syn_ack.seq;

            // ClientHello offering only 0x0403 -> server emits 7-byte alert [15 03 03 00 02 02 28] + FIN.
            let c_pub = uws_tls::x25519::x25519_basepoint(&[0x11u8; 32]);
            let mut ch_rec = [0u8; 256];
            let ch_len = uws_tls::build_client_hello_record(
                b"uws.test",
                &[0xaa; 32],
                &[0x55; 32],
                &c_pub,
                false,
                &mut ch_rec,
            );
            for idx in 5..ch_len - 1 {
                if ch_rec[idx] == 0x05 && ch_rec[idx + 1] == 0x03 {
                    ch_rec[idx] = 0x04;
                    ch_rec[idx + 1] = 0x03;
                }
            }
            let ch_frame_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                2,
                54001,
                443,
                1001,
                s_isn + 1,
                TCP_PSH | TCP_ACK,
                TCP_ADV_WND,
                false,
                &ch_rec[..ch_len],
            );
            let out_len = state
                .handle_frame_https(&content, &tls_cfg, &rx[..ch_frame_len], &mut tx)
                .expect("alert segment");
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..out_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg.flags & TCP_FIN, TCP_FIN);
            assert_eq!(seg.payload, &[0x15, 0x03, 0x03, 0x00, 0x02, 0x02, 0x28]);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn hybrid_x25519mlkem768_multisegment_ch_and_invalid_ek_alert() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            use uws_tls::build_client_hello_record_hybrid;
            use uws_tls::mlkem::{MlKemScratch, keygen_into};
            use uws_tls::x25519::x25519_basepoint;

            const SERVER_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 1];
            const CLIENT_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 2];
            const SERVER_IP: [u8; 4] = [10, 0, 0, 1];
            const CLIENT_IP: [u8; 4] = [10, 0, 0, 2];

            let entries = [uws_content_format::EncodeEntry {
                path: b"/index.html",
                headers: b"Content-Type: text/html\r\n",
                identity: b"ok",
                gzip: None,
                br: None,
            }];
            let content_blob = uws_content_format::encode(&entries).unwrap();
            let content = Content::parse(&content_blob).unwrap();
            let tls_cfg =
                TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32])
                    .with_mlkem_encaps_m([0x44u8; 32]);
            let mut state = NetState::new(SERVER_MAC, 0x9000_0001);
            state.ip = SERVER_IP;
            state.subnet_mask = [255, 255, 255, 0];
            state.router = CLIENT_IP;
            state.router_mac = CLIENT_MAC;
            state.router_mac_known = true;
            state.phase = PHASE_BOUND;
            state.set_isn_secret([0x5au8; 32]);
            state.set_syn_cookie_epoch(100);

            let mut ek = [0u8; 1184];
            let mut dk = [0u8; 2400];
            let mut scratch = MlKemScratch::new();
            assert!(keygen_into(
                &[0x12u8; 32],
                &[0x34u8; 32],
                &mut ek,
                &mut dk,
                &mut scratch
            ));
            let c_x_priv = [0x11u8; 32];
            let c_x_pub = x25519_basepoint(&c_x_priv);

            // Split a 1,466+ B hybrid ClientHello across two TCP segments.
            let mut ch_rec = [0u8; 1536];
            let ch_len = build_client_hello_record_hybrid(
                b"uws.test",
                &[0x66u8; 32],
                &[0x77u8; 32],
                &ek,
                &c_x_pub,
                false,
                &mut ch_rec,
            );
            assert!(ch_len > 1350);

            let cli_isn = 0x5500_0001u32;
            let mut rx = [0u8; 1600];
            let mut tx = [0u8; 1600];
            let syn_len = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                1,
                55400,
                443,
                cli_isn,
                0,
                TCP_SYN,
                65535,
                false,
                &[],
            );
            let synack_len = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
                .expect("SYN-ACK");
            let synack_seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..synack_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let srv_isn = synack_seg.seq;
            let ack_len = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                2,
                55400,
                443,
                cli_isn + 1,
                srv_isn + 1,
                TCP_ACK,
                65535,
                false,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..ack_len], &mut tx)
                    .is_none()
            );

            let split = 900usize;
            let f1 = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                10,
                55400,
                443,
                cli_isn + 1,
                srv_isn + 1,
                TCP_ACK,
                65535,
                false,
                &ch_rec[..split],
            );
            let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..f1], &mut tx);
            let f2 = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                11,
                55400,
                443,
                cli_isn + 1 + split as u32,
                srv_isn + 1,
                TCP_ACK | TCP_PSH,
                65535,
                false,
                &ch_rec[split..ch_len],
            );
            let out_len = state
                .handle_frame_https(&content, &tls_cfg, &rx[..f2], &mut tx)
                .expect("ServerHello first segment");
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..out_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert!(!seg.payload.is_empty());

            // Also verify invalid ek -> fatal illegal_parameter (47) alert.
            let mut bad_ek = ek;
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
            let syn2_len = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                3,
                55401,
                443,
                cli_isn,
                0,
                TCP_SYN,
                65535,
                false,
                &[],
            );
            let synack2_len = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn2_len], &mut tx)
                .expect("SYN-ACK 2");
            let srv_isn2 = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..synack2_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .seq;
            let ack2_len = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                4,
                55401,
                443,
                cli_isn + 1,
                srv_isn2 + 1,
                TCP_ACK,
                65535,
                false,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..ack2_len], &mut tx)
                    .is_none()
            );
            let fb1 = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                12,
                55401,
                443,
                cli_isn + 1,
                srv_isn2 + 1,
                TCP_ACK,
                65535,
                false,
                &ch_bad[..split],
            );
            let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..fb1], &mut tx);
            let fb2 = write_tcp_ipv4_frame(
                &mut rx,
                &SERVER_MAC,
                &CLIENT_MAC,
                &CLIENT_IP,
                &SERVER_IP,
                13,
                55401,
                443,
                cli_isn + 1 + split as u32,
                srv_isn2 + 1,
                TCP_ACK | TCP_PSH,
                65535,
                false,
                &ch_bad[split..ch_bad_len],
            );
            let out_bad = state
                .handle_frame_https(&content, &tls_cfg, &rx[..fb2], &mut tx)
                .expect("illegal_parameter alert");
            let seg_bad = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..out_bad]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg_bad.payload, &[0x15, 0x03, 0x03, 0x00, 0x02, 0x02, 47]);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn tls13_multisegment_single_record_12k_http_headers_and_oversized_record_rst() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            use uws_tls::sha256::Sha256;
            use uws_tls::{
                TLS_CONTENT_APPLICATION_DATA, TLS_HS_FINISHED, build_client_hello_record,
                check_record_complete, decrypt_tls13_record, derive_client_handshake_keys,
                encrypt_tls13_record, parse_server_hello_record,
                verify_server_finished_and_derive_app_keys,
            };

            let origin_tok = [b'T'; 64];
            let tls_cfg =
                TlsServerConfig::new_self_signed_p384([0x42u8; 48], [0x22u8; 32], [0x33u8; 32])
                    .with_origin_verify_token(Some(origin_tok));
            let entries = [uws_content_format::EncodeEntry {
                path: b"/index.html",
                headers: b"Content-Type: text/html\r\n",
                identity: b"16k-single-tls-record-ok",
                gzip: None,
                br: None,
            }];
            let blob = uws_content_format::encode(&entries).unwrap();
            let content = Content::parse(&blob).unwrap();

            let my_mac = [0x02, 0, 0, 0, 0, 1];
            let peer_mac = [0x02, 0, 0, 0, 0, 2];
            let my_ip = [10, 0, 0, 1];
            let peer_ip = [10, 0, 0, 2];

            let mut state = NetState::new(my_mac, 0x1234_5678);
            state.phase = PHASE_BOUND;
            state.ip = my_ip;
            state.router = peer_ip;
            state.router_mac = peer_mac;
            state.router_mac_known = true;

            let mut rx = [0u8; 1600];
            let mut tx = [0u8; 1600];
            let c_isn = 50_000u32;
            let src_port = 56123u16;

            let syn_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                1,
                src_port,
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
                .expect("SYN+ACK");
            let s_isn = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .seq;

            let c_priv = [0x11u8; 32];
            let c_pub = uws_tls::x25519::x25519_basepoint(&c_priv);
            let mut ch_rec = [0u8; 256];
            let ch_len = build_client_hello_record(
                b"uws.test",
                &[0xaau8; 32],
                &[0x55u8; 32],
                &c_pub,
                true,
                &mut ch_rec,
            );
            let ch_frame = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                2,
                src_port,
                443,
                c_isn + 1,
                s_isn.wrapping_add(1),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &ch_rec[..ch_len],
            );
            let mut server_flight = std::vec::Vec::new();
            let rf1 = state
                .handle_frame_https(&content, &tls_cfg, &rx[..ch_frame], &mut tx)
                .expect("ServerHello");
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

            let sh = parse_server_hello_record(&server_flight).unwrap();
            let mut tr = Sha256::new();
            tr.update(&ch_rec[5..ch_len]);
            tr.update(&server_flight[5..sh.record_len]);
            let c_hs = derive_client_handshake_keys(
                &ch_rec[5..ch_len],
                &server_flight[5..sh.record_len],
                &sh,
                &c_priv,
            );
            let mut fpos = sh.record_len + 6;
            let mut hs_seq = 0u64;
            let mut hs_stream = std::vec::Vec::new();
            while fpos < server_flight.len() {
                let rlen = check_record_complete(&server_flight[fpos..]).unwrap();
                let mut hpt = [0u8; 2048];
                let (_, plen) = decrypt_tls13_record(
                    &c_hs.s_hs_keys,
                    hs_seq,
                    &server_flight[fpos..fpos + rlen],
                    &mut hpt,
                )
                .unwrap();
                hs_stream.extend_from_slice(&hpt[..plen]);
                hs_seq += 1;
                fpos += rlen;
            }
            let mut m_off = 0usize;
            let mut c_fin_rec = [0u8; 64];
            let mut c_fin_len = 0usize;
            let mut c_ap = None;
            let mut s_ap = None;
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
                    let (fl, cap, sap) = verify_server_finished_and_derive_app_keys(
                        &c_hs,
                        &th_before,
                        &svd,
                        &th_after,
                        &mut c_fin_rec,
                    )
                    .unwrap();
                    c_fin_len = fl;
                    c_ap = Some(cap);
                    s_ap = Some(sap);
                    break;
                }
                tr.update(&hs_stream[m_off..m_off + mlen]);
                m_off += mlen;
            }
            let c_ap = c_ap.unwrap();
            let s_ap = s_ap.unwrap();

            // Build a single 12.2 KiB HTTP/1.1 request encrypted inside ONE TLS 1.3 record!
            let mut big_req = b"GET / HTTP/1.1\r\nHost: uws.test\r\nCookie: ".to_vec();
            big_req.extend(std::iter::repeat_n(b'k', 12_000));
            big_req.extend_from_slice(b"\r\nX-Origin-Verify: ");
            big_req.extend_from_slice(&origin_tok);
            big_req.extend_from_slice(b"\r\n\r\n");
            assert!(big_req.len() > 12_100 && big_req.len() <= 16_384);

            let mut big_enc = std::vec![0u8; big_req.len() + 22];
            let big_enc_len = encrypt_tls13_record(
                &c_ap,
                0,
                TLS_CONTENT_APPLICATION_DATA,
                &big_req,
                &mut big_enc,
            );
            assert_eq!(big_enc_len, big_req.len() + 22);

            let mut stream_in = std::vec::Vec::with_capacity(c_fin_len + big_enc_len);
            stream_in.extend_from_slice(&c_fin_rec[..c_fin_len]);
            stream_in.extend_from_slice(&big_enc[..big_enc_len]);

            let mut c_seq = c_isn + 1 + (ch_len as u32);
            let s_ack = s_isn
                .wrapping_add(1)
                .wrapping_add(server_flight.len() as u32);
            let mut resp_bytes = std::vec::Vec::new();
            for (idx, chunk) in stream_in.chunks(1400).enumerate() {
                let flen = write_tcp_ipv4_frame(
                    &mut rx,
                    &my_mac,
                    &peer_mac,
                    &peer_ip,
                    &my_ip,
                    10 + (idx as u16),
                    src_port,
                    443,
                    c_seq,
                    s_ack,
                    TCP_PSH | TCP_ACK,
                    65535,
                    false,
                    chunk,
                );
                c_seq = c_seq.wrapping_add(chunk.len() as u32);
                if let Some(rn) = state.handle_frame_https(&content, &tls_cfg, &rx[..flen], &mut tx)
                {
                    let seg = TcpSegment::parse(
                        Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                            .unwrap()
                            .payload,
                    )
                    .unwrap();
                    resp_bytes.extend_from_slice(seg.payload);
                }
                while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
                    let seg = TcpSegment::parse(
                        Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                            .unwrap()
                            .payload,
                    )
                    .unwrap();
                    resp_bytes.extend_from_slice(seg.payload);
                }
            }
            let rlen = check_record_complete(&resp_bytes).expect("complete HTTP 200 record");
            let mut pt_out = [0u8; 2048];
            let (ct, plen) =
                decrypt_tls13_record(&s_ap, 0, &resp_bytes[..rlen], &mut pt_out).unwrap();
            assert_eq!(ct, TLS_CONTENT_APPLICATION_DATA);
            assert!(pt_out[..plen].starts_with(b"HTTP/1.1 200 OK\r\n"));
            assert!(pt_out[..plen].ends_with(b"16k-single-tls-record-ok"));

            // ACK the response so keep-alive resets, then send a malformed >16640 B TLS record
            // header (`[0x17, 0x03, 0x03, 0x41, 0x01]` -> payload 16641 B) and verify immediate RST!
            let s_ack2 = s_ack.wrapping_add(resp_bytes.len() as u32);
            let bad_hdr = [0x17u8, 0x03, 0x03, 0x41, 0x01, 0xaa, 0xbb];
            let bad_flen = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                99,
                src_port,
                443,
                c_seq,
                s_ack2,
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &bad_hdr,
            );
            let rst_n = state
                .handle_frame_https(&content, &tls_cfg, &rx[..bad_flen], &mut tx)
                .expect("immediate RST on oversized TLS record header");
            let rst_seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rst_n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_ne!(rst_seg.flags & TCP_RST, 0);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn test_resumed_preconnect_idle_retirement() {
    run_big_stack(|| {
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::sha256::{
            Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, sha256,
        };
        use uws_tls::x25519::{x25519, x25519_basepoint};
        use uws_tls::{
            STATELESS_TICKET_LEN, TLS_CONTENT_HANDSHAKE, TLS_HS_CLIENT_HELLO, TLS_HS_FINISHED,
            TLS_HS_NEW_SESSION_TICKET, compute_psk_binder, decrypt_tls13_record,
            derive_client_handshake_keys, encrypt_tls13_record, parse_server_hello_record,
            verify_server_finished_and_derive_app_keys,
        };

        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];

        let blob = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"hello",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32])
                .with_ticket_key(Some([0x44u8; 32]));

        let mut state = NetState::new(my_mac, 0x1234_5678);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = [10, 0, 2, 2];
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_syn_cookie_epoch(28_000_000);

        let mut rx = [0u8; MIN_TX_BUF_LEN];
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // --- Connection 1: full handshake to obtain a NewSessionTicket ---
        let c1_isn: u32 = 10_000;
        let syn1 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            51001,
            443,
            c1_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa1 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn1], &mut tx)
            .unwrap();
        let s1_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        let c1_priv = [0x55u8; 32];
        let c1_pub = x25519_basepoint(&c1_priv);
        let mut ch1 = [0u8; 256];
        let ch1_len = uws_tls::build_client_hello_record(
            b"example.com",
            &[0x66u8; 32],
            &[0x77u8; 32],
            &c1_pub,
            true,
            &mut ch1,
        );
        let ch1_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            51001,
            443,
            c1_isn + 1,
            s1_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch1[..ch1_len],
        );
        let mut flight1 = std::vec::Vec::new();
        if let Some(n) = state.handle_frame_https(&content, &tls_cfg, &rx[..ch1_frame], &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            flight1.extend_from_slice(seg.payload);
        }
        while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            flight1.extend_from_slice(seg.payload);
        }

        let sh1 = parse_server_hello_record(&flight1).unwrap();
        let mut tr1 = Sha256::new();
        tr1.update(&ch1[5..ch1_len]);
        tr1.update(&flight1[5..sh1.record_len]);
        let c1_hs = derive_client_handshake_keys(
            &ch1[5..ch1_len],
            &flight1[5..sh1.record_len],
            &sh1,
            &c1_priv,
        );

        let mut p1 = sh1.record_len + 6;
        let mut seq_hs1: u64 = 0;
        let mut hs_stream = std::vec::Vec::new();
        while p1 < flight1.len() {
            let rlen = check_record_complete(&flight1[p1..]).unwrap();
            let mut pt = [0u8; 4096];
            let (_, pt_len) =
                decrypt_tls13_record(&c1_hs.s_hs_keys, seq_hs1, &flight1[p1..p1 + rlen], &mut pt)
                    .unwrap();
            hs_stream.extend_from_slice(&pt[..pt_len]);
            seq_hs1 += 1;
            p1 += rlen;
        }
        let mut m_off = 0usize;
        let mut c1_fin_rec = [0u8; 64];
        let mut c1_fin_rec_len = 0usize;
        let mut s1_ap_keys = None;
        while m_off + 4 <= hs_stream.len() {
            let htype = hs_stream[m_off];
            let blen = uws_tls::read_u24_be(&hs_stream, m_off + 1);
            let mlen = 4 + blen;
            if htype == TLS_HS_FINISHED {
                let th_before = tr1.clone().finalize();
                let mut svd = [0u8; 32];
                svd.copy_from_slice(&hs_stream[m_off + 4..m_off + 36]);
                tr1.update(&hs_stream[m_off..m_off + 36]);
                let th_after_sfin1 = tr1.clone().finalize();
                let (fl, _, sap) = verify_server_finished_and_derive_app_keys(
                    &c1_hs,
                    &th_before,
                    &svd,
                    &th_after_sfin1,
                    &mut c1_fin_rec,
                )
                .unwrap();
                c1_fin_rec_len = fl;
                s1_ap_keys = Some(sap);
            } else {
                tr1.update(&hs_stream[m_off..m_off + mlen]);
            }
            m_off += mlen;
        }
        let s1_ap_keys = s1_ap_keys.unwrap();
        let mut c1_fin_pt = [0u8; 64];
        let (_, c1_fin_pt_len) = decrypt_tls13_record(
            &c1_hs.c_hs_keys,
            0,
            &c1_fin_rec[..c1_fin_rec_len],
            &mut c1_fin_pt,
        )
        .unwrap();
        tr1.update(&c1_fin_pt[..c1_fin_pt_len]);
        let th_cfin1 = tr1.finalize();
        let empty_hash = sha256(&[]);
        let derived1 = derive_secret(&c1_hs.handshake_secret, b"derived", &empty_hash);
        let master1 = hkdf_extract(&derived1, &[0u8; 32]);
        let rms1 = derive_secret(&master1, b"res master", &th_cfin1);

        let f_fin1 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            3,
            51001,
            443,
            c1_isn + 1 + ch1_len as u32,
            s1_isn.wrapping_add(1).wrapping_add(flight1.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c1_fin_rec[..c1_fin_rec_len],
        );
        let r_nst = state
            .handle_frame_https(&content, &tls_cfg, &rx[..f_fin1], &mut tx)
            .unwrap();
        let nst_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_nst]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let mut nst_pt = [0u8; 256];
        let (_, _) = decrypt_tls13_record(&s1_ap_keys, 0, nst_seg.payload, &mut nst_pt).unwrap();
        assert_eq!(nst_pt[0], TLS_HS_NEW_SESSION_TICKET);
        let age_add = u32::from_be_bytes([nst_pt[8], nst_pt[9], nst_pt[10], nst_pt[11]]);
        let ticket_nonce_len = nst_pt[12] as usize;
        let ticket_nonce = &nst_pt[13..13 + ticket_nonce_len];
        let tlen_off = 13 + ticket_nonce_len;
        let ticket_len = uws_tls::read_u16_be(&nst_pt, tlen_off) as usize;
        assert_eq!(ticket_len, STATELESS_TICKET_LEN);
        let mut ticket = [0u8; STATELESS_TICKET_LEN];
        ticket.copy_from_slice(&nst_pt[tlen_off + 2..tlen_off + 2 + STATELESS_TICKET_LEN]);
        let mut resumption_psk = [0u8; 32];
        hkdf_expand_label(&rms1, b"resumption", ticket_nonce, &mut resumption_psk);

        // --- Connection 2: PSK-resumed preconnect (ClientFinished ONLY, no HTTP request) ---
        let c2_isn: u32 = 90_000;
        let syn2 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            10,
            51002,
            443,
            c2_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn2], &mut tx)
            .unwrap();
        let s2_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        let c2_priv = [0x77u8; 32];
        let c2_pub = x25519_basepoint(&c2_priv);
        let mut ch2 = [0u8; 512];
        let mut pos = 9;
        ch2[pos] = 0x03;
        ch2[pos + 1] = 0x03;
        pos += 2;
        ch2[pos..pos + 32].copy_from_slice(&[0x88u8; 32]);
        pos += 32;
        ch2[pos] = 0;
        pos += 1;
        uws_tls::write_u16_be(&mut ch2, pos, 2);
        pos += 2;
        uws_tls::write_u16_be(&mut ch2, pos, TLS_CHACHA20_POLY1305_SHA256);
        pos += 2;
        ch2[pos] = 1;
        ch2[pos + 1] = 0;
        pos += 2;
        let exts_len_off = pos;
        pos += 2;
        let exts_start = pos;
        // supported_versions
        uws_tls::write_u16_be(&mut ch2, pos, 0x002b);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 3);
        ch2[pos + 4] = 2;
        uws_tls::write_u16_be(&mut ch2, pos + 5, 0x0304);
        pos += 7;
        // supported_groups
        uws_tls::write_u16_be(&mut ch2, pos, 0x000a);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 4);
        uws_tls::write_u16_be(&mut ch2, pos + 4, 2);
        uws_tls::write_u16_be(&mut ch2, pos + 6, 0x001d);
        pos += 8;
        // key_share
        uws_tls::write_u16_be(&mut ch2, pos, 0x0033);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 38);
        uws_tls::write_u16_be(&mut ch2, pos + 4, 36);
        uws_tls::write_u16_be(&mut ch2, pos + 6, 0x001d);
        uws_tls::write_u16_be(&mut ch2, pos + 8, 32);
        ch2[pos + 10..pos + 42].copy_from_slice(&c2_pub);
        pos += 42;
        // psk_key_exchange_modes
        uws_tls::write_u16_be(&mut ch2, pos, 0x002d);
        uws_tls::write_u16_be(&mut ch2, pos + 2, 2);
        ch2[pos + 4] = 1;
        ch2[pos + 5] = 1;
        pos += 6;
        // pre_shared_key (must be last)
        let id_entry_len = 2 + ticket_len + 4;
        let psk_ext_len = 2 + id_entry_len + 2 + 33;
        uws_tls::write_u16_be(&mut ch2, pos, 0x0029);
        uws_tls::write_u16_be(&mut ch2, pos + 2, psk_ext_len as u16);
        pos += 4;
        uws_tls::write_u16_be(&mut ch2, pos, id_entry_len as u16);
        pos += 2;
        uws_tls::write_u16_be(&mut ch2, pos, ticket_len as u16);
        pos += 2;
        ch2[pos..pos + ticket_len].copy_from_slice(&ticket);
        pos += ticket_len;
        write_u32_be(&mut ch2, pos, age_add);
        pos += 4;
        let binders_off = pos;
        uws_tls::write_u16_be(&mut ch2, pos, 33);
        ch2[pos + 2] = 32;
        let binder_val_off = pos + 3;
        pos += 2 + 33;
        let exts_len = pos - exts_start;
        uws_tls::write_u16_be(&mut ch2, exts_len_off, exts_len as u16);
        let hs2_len = pos - 5;
        let ch2_body_len = hs2_len - 4;
        ch2[0] = TLS_CONTENT_HANDSHAKE;
        ch2[1] = 0x03;
        ch2[2] = 0x01;
        uws_tls::write_u16_be(&mut ch2, 3, hs2_len as u16);
        ch2[5] = TLS_HS_CLIENT_HELLO;
        ch2[6] = 0;
        ch2[7] = ((ch2_body_len >> 8) & 0xff) as u8;
        ch2[8] = (ch2_body_len & 0xff) as u8;
        let trunc_hash2 = sha256(&ch2[5..binders_off]);
        let binder2 = compute_psk_binder(&resumption_psk, &trunc_hash2);
        ch2[binder_val_off..binder_val_off + 32].copy_from_slice(&binder2);
        let ch2_len = pos;

        let ch2_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            11,
            51002,
            443,
            c2_isn + 1,
            s2_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch2[..ch2_len],
        );
        let rf2 = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch2_frame], &mut tx)
            .unwrap();
        let flight2 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf2]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .to_vec();
        assert_eq!(state.tls_resumptions_served, 1);

        let sh2 = parse_server_hello_record(&flight2).unwrap();
        let mut tr2 = Sha256::new();
        tr2.update(&ch2[5..ch2_len]);
        tr2.update(&flight2[5..sh2.record_len]);
        let th_ch_sh2 = tr2.clone().finalize();
        let early2 = hkdf_extract(&[0u8; 32], &resumption_psk);
        let derived0_2 = derive_secret(&early2, b"derived", &empty_hash);
        let dhe2 = x25519(&c2_priv, &sh2.server_x25519_pub);
        let hs_sec2 = hkdf_extract(&derived0_2, &dhe2);
        let c2_hs_tr = derive_secret(&hs_sec2, b"c hs traffic", &th_ch_sh2);
        let s2_hs_tr = derive_secret(&hs_sec2, b"s hs traffic", &th_ch_sh2);
        let c2_hs_keys = uws_tls::derive_traffic_keys(sh2.cipher_suite, &c2_hs_tr);
        let s2_hs_keys = uws_tls::derive_traffic_keys(sh2.cipher_suite, &s2_hs_tr);

        let mut p2 = sh2.record_len + 6;
        let r_ee = check_record_complete(&flight2[p2..]).unwrap();
        let mut pt_ee = [0u8; 64];
        let (_, ee_len) =
            decrypt_tls13_record(&s2_hs_keys, 0, &flight2[p2..p2 + r_ee], &mut pt_ee).unwrap();
        tr2.update(&pt_ee[..ee_len]);
        p2 += r_ee;
        let r_fin = check_record_complete(&flight2[p2..]).unwrap();
        let mut pt_fin = [0u8; 64];
        let (_, fin_len) =
            decrypt_tls13_record(&s2_hs_keys, 1, &flight2[p2..p2 + r_fin], &mut pt_fin).unwrap();
        tr2.update(&pt_fin[..fin_len]);
        let th_sfin2 = tr2.finalize();

        let mut c2_fin_key = [0u8; 32];
        hkdf_expand_label(&c2_hs_tr, b"finished", &[], &mut c2_fin_key);
        let c2_verify = hmac_sha256(&c2_fin_key, &th_sfin2);
        let mut c2_fin_msg = [0u8; 36];
        c2_fin_msg[0] = TLS_HS_FINISHED;
        c2_fin_msg[3] = 32;
        c2_fin_msg[4..36].copy_from_slice(&c2_verify);
        let mut c2_fin_rec = [0u8; 128];
        let c2_fin_rec_len = encrypt_tls13_record(
            &c2_hs_keys,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c2_fin_msg,
            &mut c2_fin_rec,
        );

        // Send ClientFinished ONLY (ACKing server flight2, no HTTP request yet).
        let f_fin2 = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            12,
            51002,
            443,
            c2_isn + 1 + ch2_len as u32,
            s2_isn.wrapping_add(1).wrapping_add(flight2.len() as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c2_fin_rec[..c2_fin_rec_len],
        );
        let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..f_fin2], &mut tx);

        // Slot 1 (resumed connection) must have retired hs_len/tx_len immediately!
        let idx = state
            .find_matching_tls_slot(&peer_ip, 51002, 443)
            .expect("resumed slot must be active");
        assert_eq!(state.tls[idx].tls_stage, TLS_STAGE_APP_DATA);
        assert_eq!(state.tls[idx].tx_len, 0);
        assert_eq!(state.tls[idx].hs_len, 0);
        assert_eq!(state.tls[idx].tx_sent, 0);
        assert_eq!(state.tls[idx].tx_acked, 0);
        assert_eq!(
            state.tls[idx].tx_base_seq,
            s2_isn.wrapping_add(1).wrapping_add(flight2.len() as u32)
        );

        // Must survive 10 idle ticks (5s > 3.5s) instead of being dropped at 3.5s.
        for _ in 0..10 {
            state.tls[idx].tick_idle();
        }
        assert_eq!(state.tls[idx].state, TCP_ESTABLISHED);
        assert!(!state.tls[idx].resp_ready);

        // At 31 ticks (15.5s), graceful encrypted `close_notify` (24 bytes) is staged!
        for _ in 0..21 {
            state.tls[idx].tick_idle();
        }
        assert_eq!(state.tls[idx].state, TCP_ESTABLISHED);
        assert!(state.tls[idx].resp_ready);
        assert!(!state.tls[idx].resp_keep_alive);
        assert_eq!(state.tls[idx].tx_len, 24);
    });
}

#[test]
fn per_ip_incomplete_handshake_cap_prevents_pool_starvation_while_established_uncapped() {
    run_big_stack(|| {
        let mut state = NetState::new([0x02, 0, 0, 0, 0, 0xaa], 0x51a7_0001);
        state.phase = PHASE_BOUND;
        state.ip = [10, 0, 2, 15];
        state.router = [10, 0, 2, 2];
        state.set_isn_secret([0x42; 32]);
        state.set_syn_cookie_epoch(1);

        let content_bytes = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"hello",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&content_bytes).unwrap();
        let tls_cfg = TlsServerConfig::new_self_signed_p384([0x22; 48], [0x11; 32], [0x33; 32]);
        let attacker_ip = [203, 0, 113, 9];
        let attacker_mac = [0x02, 0, 0, 0, 0, 0x09];
        let victim_ip = [198, 51, 100, 7];
        let victim_mac = [0x02, 0, 0, 0, 0, 0x07];
        let my_mac = state.mac;
        let my_ip = state.ip;
        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // 1. Single attacker IP completes 40 bare TCP 3WHS handshakes (no TLS bytes).
        for p in 0u16..40 {
            let port = 40000 + p;
            let client_isn = 0x1000_0000u32 + p as u32 * 100;
            let syn_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &attacker_mac,
                &attacker_ip,
                &my_ip,
                1,
                port,
                443,
                client_isn,
                0,
                TCP_SYN,
                65535,
                false,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
                    .is_some()
            );
            let no_ws_d6 = encode_syn_cookie_data6(TCP_MSS as u16, None, false);
            let cookie = compute_syn_cookie(
                &state.isn_secret,
                &attacker_ip,
                port,
                &my_ip,
                443,
                client_isn,
                state.syn_cookie_epoch,
                no_ws_d6,
            );
            let ack_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &attacker_mac,
                &attacker_ip,
                &my_ip,
                2,
                port,
                443,
                client_isn + 1,
                cookie + 1,
                TCP_ACK,
                65535,
                false,
                &[],
            );
            let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..ack_len], &mut tx);
        }

        let attacker_slots = state
            .tls
            .iter()
            .filter(|c| !c.is_reclaimable() && c.peer_ip == attacker_ip)
            .count();
        assert_eq!(
            attacker_slots, MAX_HANDSHAKE_SLOTS_PER_IP,
            "single IP incomplete handshakes must be capped at MAX_HANDSHAKE_SLOTS_PER_IP"
        );

        // 2. Victim IP can still complete its 3WHS cleanly without eviction or starvation.
        let v_isn = 0x2000_0001u32;
        let v_port = 50001u16;
        let no_ws_d6 = encode_syn_cookie_data6(TCP_MSS as u16, None, false);
        let v_cookie = compute_syn_cookie(
            &state.isn_secret,
            &victim_ip,
            v_port,
            &my_ip,
            443,
            v_isn,
            state.syn_cookie_epoch,
            no_ws_d6,
        );
        let v_ack = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &victim_mac,
            &victim_ip,
            &my_ip,
            3,
            v_port,
            443,
            v_isn + 1,
            v_cookie + 1,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..v_ack], &mut tx);
        assert!(
            state
                .find_matching_tls_slot(&victim_ip, v_port, 443)
                .is_some(),
            "victim IP must allocate a free slot despite attacker churn"
        );

        // 3. Established (TCP_ESTABLISHED + TLS_STAGE_APP_DATA) connections from a single IP
        //    (e.g. a shared CDN edge POP) are NOT capped at 16 and can allocate past 16 slots.
        let cdn_ip = [192, 0, 2, 10];
        let cdn_mac = [0x02, 0, 0, 0, 0, 0x10];
        let mut cdn_state = NetState::new([0x02, 0, 0, 0, 0, 0xbb], 0x51a7_0002);
        cdn_state.phase = PHASE_BOUND;
        cdn_state.ip = my_ip;
        cdn_state.set_isn_secret([0x55; 32]);
        cdn_state.set_syn_cookie_epoch(1);
        for i in 0..20usize {
            cdn_state.tls[i].state = TCP_ESTABLISHED;
            cdn_state.tls[i].tls_stage = TLS_STAGE_APP_DATA;
            cdn_state.tls[i].peer_ip = cdn_ip;
            cdn_state.tls[i].peer_port = 30000 + i as u16;
            cdn_state.tls[i].local_port = 443;
        }
        cdn_state.rebuild_conn_meta();
        let extra_isn = 0x3000_0001u32;
        let extra_port = 31000u16;
        let no_ws_d6 = encode_syn_cookie_data6(TCP_MSS as u16, None, false);
        let extra_cookie = compute_syn_cookie(
            &cdn_state.isn_secret,
            &cdn_ip,
            extra_port,
            &my_ip,
            443,
            extra_isn,
            cdn_state.syn_cookie_epoch,
            no_ws_d6,
        );
        let extra_ack = write_tcp_ipv4_frame(
            &mut rx,
            &cdn_state.mac,
            &cdn_mac,
            &cdn_ip,
            &my_ip,
            4,
            extra_port,
            443,
            extra_isn + 1,
            extra_cookie + 1,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        let _ = cdn_state.handle_frame_https(&content, &tls_cfg, &rx[..extra_ack], &mut tx);
        let cdn_total = cdn_state
            .tls
            .iter()
            .filter(|c| !c.is_reclaimable() && c.peer_ip == cdn_ip)
            .count();
        assert_eq!(
            cdn_total, 21,
            "established slots from one IP must remain uncapped"
        );
    });
}

#[test]
fn tier2_layout_bitmasks_gso_fast_retx_and_rr_fairness() {
    run_big_stack(|| {
        // 1. Exact struct sizes & field offset preservation.
        assert_eq!(core::mem::size_of::<ConnMeta>(), 32);
        assert_eq!(core::mem::size_of::<TxMeta>(), 8);
        assert_eq!(core::mem::size_of::<TlsTcpConn>(), 0xa2e8);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, peer_is_ipv6), 0xa2d0);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, dup_ack_count), 0xa2d1);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, peer_mss), 0xa2d2);
        assert_eq!(
            core::mem::offset_of!(TlsTcpConn, fast_retx_recovery),
            0xa2d4
        );
        assert_eq!(core::mem::offset_of!(TlsTcpConn, peer_wscale), 0xa2d8);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, cwnd), 0xa2dc);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, ssthresh), 0xa2e0);
        assert_eq!(core::mem::offset_of!(TlsTcpConn, cwnd_cnt), 0xa2e4);
        assert_eq!(core::mem::offset_of!(NetState, isn_secret), 0x00);
        assert_eq!(core::mem::offset_of!(NetState, tls), 0x68);
        assert_eq!(core::mem::offset_of!(NetState, tcp0), 0x51_7468);

        // 2. ConnMeta & lo/hi bitmask invariants crossing slot 0, 63, 64, 127.
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];
        let mut state = NetState::new(my_mac, 0xfeed_beef);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.set_tx_offload_flags(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6);
        assert_eq!(
            state.tx_offload_flags,
            TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6
        );
        state.set_tx_offload_flags(TX_OFFLOAD_TSO4);
        assert_eq!(state.tx_offload_flags, 0);
        state.set_tx_offload_flags(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4);

        for &slot in &[0usize, 63, 64, 127] {
            state.tls_accept_cookie_slot(
                slot,
                &peer_mac,
                &peer_ip,
                40000 + slot as u16,
                443,
                1000 + slot as u32 * 100,
                2000 + slot as u32,
                65535,
            );
            assert_eq!(
                state.find_matching_tls_slot(&peer_ip, 40000 + slot as u16, 443),
                Some(slot)
            );
        }
        assert_eq!(state.active_lo, (1u64 << 0) | (1u64 << 63));
        assert_eq!(state.active_hi, (1u64 << 0) | (1u64 << 63));
        state.tls_close_slot(63);
        state.tls_close_slot(64);
        assert_eq!(state.active_lo, 1u64 << 0);
        assert_eq!(state.active_hi, 1u64 << 63);
        assert_eq!(state.find_matching_tls_slot(&peer_ip, 40063, 443), None);
        assert_eq!(state.find_matching_tls_slot(&peer_ip, 40064, 443), None);

        // reset_conn_meta clears metadata/bitmasks while preserving tx_offload_flags.
        state.reset_conn_meta();
        assert_eq!(state.active_lo, 0);
        assert_eq!(state.active_hi, 0);
        assert_eq!(state.tx_pending_lo, 0);
        assert_eq!(state.tx_pending_hi, 0);
        assert_eq!(state.tx_rr_quantum, 0);
        assert_eq!(state.tx_offload_flags, TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4);

        // 3. RFC 5681 3-dup-ACK fast retransmit & window-update exclusion.
        let body = [b'R'; 10_000];
        let blob = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: &body,
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32]);
        let mut tx = [0u8; MAX_TX_FRAME_LEN];
        let mut tx_small = [0u8; MIN_TX_BUF_LEN];

        let mut conn = TlsTcpConn::new();
        conn.accept_syn_cookie(&peer_mac, &peer_ip, 51000, 443, 1000, 2000);
        conn.tls_stage = TLS_STAGE_APP_DATA;
        conn.hs_len = 3 * TCP_MSS_V4;
        conn.tx_len = 3 * TCP_MSS_V4;
        conn.peer_wnd = 8192;
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 1, &mut tx_small)
                .is_some()
        );
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 2, &mut tx_small)
                .is_some()
        );
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 3, &mut tx_small)
                .is_some()
        );
        assert_eq!(conn.tx_sent, 3 * TCP_MSS_V4);
        conn.idle_ticks = 4;

        // Window update (different window) is NOT a dup-ACK.
        let wnd_upd = TcpSegment {
            src_port: 51000,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_ACK,
            window: 8193,
            payload: &[],
        };
        let _ = conn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            4,
            &wnd_upd,
            &mut tx_small,
        );
        assert_eq!(conn.dup_ack_count, 0);

        // 1st and 2nd dup-ACK increment counter without rewinding or resetting idle_ticks.
        let dup = TcpSegment {
            src_port: 51000,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_ACK,
            window: 8193,
            payload: &[],
        };
        assert!(
            conn.handle_segment(
                &content,
                &tls_cfg,
                0,
                &peer_mac,
                &my_mac,
                &my_ip,
                5,
                &dup,
                &mut tx_small
            )
            .0
            .is_none()
        );
        assert_eq!(conn.dup_ack_count, 1);
        assert_eq!(conn.idle_ticks, 4);
        assert!(
            conn.handle_segment(
                &content,
                &tls_cfg,
                0,
                &peer_mac,
                &my_mac,
                &my_ip,
                6,
                &dup,
                &mut tx_small
            )
            .0
            .is_none()
        );
        assert_eq!(conn.dup_ack_count, 2);
        assert_eq!(conn.idle_ticks, 4);

        // 3rd dup-ACK triggers fast retransmit immediately, preserving tx_max_sent and idle_ticks.
        let (fr, _, _, _) = conn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            7,
            &dup,
            &mut tx_small,
        );
        let fr_len = fr.expect("3rd dup-ACK must fast-retransmit");
        let fr_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx_small[..fr_len]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(fr_seg.seq, 1001);
        assert_eq!(fr_seg.payload.len(), TCP_MSS_V4);
        assert_eq!(conn.fast_retx_recovery, (3 * TCP_MSS_V4) as u32);
        assert_eq!(conn.idle_ticks, 4);

        // Forward ACK covering fast_retx_recovery resets both dup_ack_count and fast_retx_recovery.
        let fwd_ack = TcpSegment {
            src_port: 51000,
            dst_port: 443,
            seq: 2000,
            ack: 1001 + (3 * TCP_MSS_V4) as u32,
            flags: TCP_ACK,
            window: 8193,
            payload: &[],
        };
        let _ = conn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            8,
            &fwd_ack,
            &mut tx_small,
        );
        assert_eq!(conn.dup_ack_count, 0);
        assert_eq!(conn.fast_retx_recovery, 0);

        // 4. Fair RR per-slot TX quantum: slot 0 and slot 100 share TX without starving slot 100.
        let mut rr_state = NetState::new(my_mac, 0xaaaa_bbbb);
        rr_state.phase = PHASE_BOUND;
        rr_state.ip = my_ip;
        for &slot in &[0usize, 100] {
            rr_state.tls[slot].accept_syn_cookie(
                &peer_mac,
                &peer_ip,
                55000 + slot as u16,
                443,
                1000 + slot as u32 * 10000,
                2000,
            );
            rr_state.tls[slot].tls_stage = TLS_STAGE_APP_DATA;
            rr_state.tls[slot].hs_len = 7680;
            rr_state.tls[slot].tx_len = 7680;
            rr_state.tls[slot].peer_wnd = 65535;
        }
        rr_state.rebuild_conn_meta();
        let mut served_order = std::vec::Vec::new();
        for _ in 0..8 {
            let n = rr_state
                .poll_tcp_tx(&content, &mut tx_small)
                .expect("RR frame");
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx_small[..n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            served_order.push(seg.dst_port - 55000);
        }
        let c0 = served_order.iter().filter(|&&s| s == 0).count();
        let c100 = served_order.iter().filter(|&&s| s == 100).count();
        assert_eq!(c0, TX_RR_QUANTUM_MAX as usize);
        assert_eq!(c100, TX_RR_QUANTUM_MAX as usize);
        // Large tx buffer (16,352 B) works cleanly without overflow.
        assert!(rr_state.poll_tcp_tx(&content, &mut tx).is_some());
    });
}

#[test]
fn record_aligned_window_pacing_prevents_partial_reseal() {
    run_big_stack(|| {
        use uws_content_format::{EncodeEntry, encode};
        use uws_http::{parse_request_ranges, plan_cached_response_from_ranges_preauth_into};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;

        // Large 120 KiB asset (> 4 * 16,260 B TCP_SEND_WND) to test multi-window pacing.
        let body = std::vec![b'P'; 120_000];
        let entries = [EncodeEntry {
            path: b"/big.bin",
            headers: b"Content-Type: application/octet-stream\r\n",
            identity: &body,
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32]);
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 0, 1];
        let peer_ip = [10, 0, 0, 2];

        let mut state = NetState::new(my_mac, 0x5152_5354);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_tx_offload_flags(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4);
        let mut tx = std::vec![0u8; MAX_TX_FRAME_LEN];
        let mut rx = [0u8; 2048];

        // Configure an established TLS 1.3 slot with a planned 120 KiB HTTP response
        // and a 64,240 B peer window (typical Linux unscaled 16-bit window: 3.95x 16,260 B).
        let s_base_seq = 10_000u32;
        let c_next_seq = 20_000u32;
        let req = b"GET /big.bin HTTP/1.1\r\nHost: example.com\r\n\r\n";
        let parsed = parse_request_ranges(req);
        let mut cached_resp = uws_http::CachedResponse::zeroed();
        plan_cached_response_from_ranges_preauth_into(
            &content,
            req,
            &parsed,
            false,
            true,
            &mut cached_resp,
        );
        assert_eq!(cached_resp.status_code, 200);
        let total_http = cached_resp.len();
        let full_recs = total_http / TLS_APP_RECORD_MAX_PT;
        let rem_pt = total_http % TLS_APP_RECORD_MAX_PT;
        let last_enc = if rem_pt > 0 { rem_pt + 22 } else { 0 };
        let http_enc = full_recs * TLS_APP_RECORD_MAX_ENC + last_enc;

        {
            let conn = &mut state.tls[0];
            conn.accept_syn_cookie(&peer_mac, &peer_ip, 51000, 443, s_base_seq - 1, c_next_seq);
            conn.tls_stage = TLS_STAGE_APP_DATA;
            let mut s_keys = Tls13ResumableSessionKeys::zeroed();
            s_keys.s_ap_keys.key = [0x42u8; 32];
            s_keys.s_ap_keys.iv = [0x24u8; 12];
            s_keys.s_ap_keys.cipher_suite = TLS_CHACHA20_POLY1305_SHA256;
            conn.keys
                .install_handshake_keys(&s_keys, TLS_CHACHA20_POLY1305_SHA256, 0, 0, false);
            conn.resp_ready = true;
            conn.resp_keep_alive = true;
            conn.cached_resp = cached_resp;
            conn.hs_len = 0;
            conn.http_enc_len = http_enc;
            conn.num_http_recs = full_recs + usize::from(rem_pt > 0);
            conn.tx_len = http_enc;
            conn.tx_sent = 0;
            conn.tx_acked = 0;
            conn.tx_max_sent = 0;
            conn.peer_wnd = 64_240;
            conn.cwnd = TCP_SEND_WND as u32;
        }
        state.rebuild_conn_meta();

        // First burst: 3 full 16,260 B records (48,780 B in flight, 15,460 B < 16,260 B left).
        // Pacing MUST hold Record 3 until ACKs open >= 16,260 B rather than splitting it.
        let mut total_emitted = 0usize;
        let mut rec_sizes = std::vec::Vec::new();
        while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            rec_sizes.push(seg.payload.len());
            total_emitted += seg.payload.len();
        }
        assert_eq!(rec_sizes, std::vec![TLS_APP_RECORD_MAX_ENC; 3]);
        assert_eq!(total_emitted, 3 * TLS_APP_RECORD_MAX_ENC);
        assert_eq!(state.tx_pending_lo, 0);
        assert_eq!(state.tx_pending_hi, 0);

        // Simulate Linux delayed ACKs (2 MSS = 2,840 B at a time) draining the entire 120 KiB response.
        let mut s_next_ack = s_base_seq;
        let mut ip_id = 100u16;
        let mut iters = 0usize;
        while total_emitted < http_enc {
            iters += 1;
            assert!(iters < 200, "transfer stalled under record-aligned pacing");
            let unacked =
                total_emitted.saturating_sub(s_next_ack.wrapping_sub(s_base_seq) as usize);
            assert!(
                unacked > 0,
                "expected unacked bytes while waiting for window"
            );
            let ack_step = unacked.min(2 * TCP_MSS_V4);
            s_next_ack = s_next_ack.wrapping_add(ack_step as u32);
            let ack_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                ip_id,
                51000,
                443,
                c_next_seq,
                s_next_ack,
                TCP_ACK,
                64_240,
                false,
                &[],
            );
            ip_id = ip_id.wrapping_add(1);
            if let Some(n) = state.handle_frame_https(&content, &tls_cfg, &rx[..ack_len], &mut tx) {
                let seg = TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap();
                rec_sizes.push(seg.payload.len());
                total_emitted += seg.payload.len();
            }
            while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
                let seg = TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap();
                rec_sizes.push(seg.payload.len());
                total_emitted += seg.payload.len();
            }
        }
        assert_eq!(total_emitted, http_enc);
        // Every non-final record MUST be an exact full 16,260 B record (zero partial re-seals!).
        assert_eq!(rec_sizes.len(), full_recs + usize::from(rem_pt > 0));
        for &sz in &rec_sizes[..full_recs] {
            assert_eq!(sz, TLS_APP_RECORD_MAX_ENC);
        }
        if last_enc > 0 {
            assert_eq!(rec_sizes[full_recs], last_enc);
        }

        // Small-window safety: peer_wnd = 4,096 (< 16,260 + 2,840) must NOT stall or pace.
        let mut small = TlsTcpConn::zeroed();
        small.accept_syn_cookie(&peer_mac, &peer_ip, 52000, 443, 1000, 2000);
        small.tls_stage = TLS_STAGE_APP_DATA;
        small.resp_ready = true;
        small.hs_len = 0;
        small.http_enc_len = 2 * TLS_APP_RECORD_MAX_ENC;
        small.tx_len = 2 * TLS_APP_RECORD_MAX_ENC;
        small.tx_acked = 0;
        small.tx_sent = 1420;
        small.tx_max_sent = 1420;
        small.peer_wnd = 4096;
        assert!(small.can_emit_tx());
    });
}
