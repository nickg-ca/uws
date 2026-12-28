use super::std;
use uws_content_format::Content;

use super::{run_big_stack, test_build_server_handshake_flight};
use crate::*;

#[test]
fn security_hardening_port80_disabled_origin_verify_pool_and_zeroization() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE,
            TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519, TLS_HS_CLIENT_HELLO, TLS_HS_FINISHED,
            check_record_complete, decrypt_tls13_record, encrypt_tls13_record,
            parse_client_hello_record,
        };

        let big_protected = [b'Z'; 4096];
        let entries = [
            EncodeEntry {
                path: b"/big.bin",
                headers: b"Content-Type: application/octet-stream\r\n",
                identity: &big_protected,
                gzip: None,
                br: None,
            },
            EncodeEntry {
                path: b"/index.html",
                headers: b"Content-Type: text/plain; charset=utf-8\r\n",
                identity: b"protected origin ok",
                gzip: None,
                br: None,
            },
        ];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let origin_token: [u8; 64] =
            *b"abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789";
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32])
                .with_origin_verify_token(Some(origin_token));

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::zeroed();
        state.reset_in_place(my_mac, 0x9999_8888);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_allow_plaintext_http(false);
        assert_eq!(TLS_POOL_SIZE, 128);
        assert_eq!(MAX_TLS_CONNS, 128);

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // 1. Plaintext HTTP (:80) SYN is dropped silently when `allow_plaintext_http == false`.
        let syn80_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            40000,
            80,
            1000,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn80_len], &mut tx)
                .is_none()
        );

        // 2. Spoofed 100-packet SYN flood on :443 answers via stateless SHA-256 SYN cookies
        // while allocating ZERO slots in the 128-slot TLS pool!
        for flood in 0u16..100 {
            let syn_flood_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                100 + flood,
                41000 + flood,
                443,
                900_000 + (flood as u32) * 13,
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            let r = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn_flood_len], &mut tx)
                .expect("stateless SYN-ACK cookie");
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg.flags, TCP_SYN | TCP_ACK);
        }
        assert_eq!(state.tls_handshakes_started, 0);
        for i in 0..TLS_POOL_SIZE {
            assert_eq!(state.tls_slot(i).state, TCP_CLOSED);
        }

        // 3. Open 128 concurrent legitimate TLS connections on ports 51000..51127 (`tls[0..128]`)
        // by completing the 3-way handshake against their stateless SHA-256 SYN cookies.
        let mut s_isns = [0u32; TLS_POOL_SIZE];
        for slot in 0u16..(TLS_POOL_SIZE as u16) {
            let slot_ip = if slot < 2 {
                peer_ip
            } else {
                [
                    peer_ip[0],
                    peer_ip[1],
                    peer_ip[2],
                    peer_ip[3].wrapping_add((slot as u8) / 8 + 1),
                ]
            };
            let c_port = 51000 + slot;
            let c_isn = 2000 + (slot as u32) * 100;
            let syn_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &slot_ip,
                &my_ip,
                10 + slot,
                c_port,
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
                .expect("SYN-ACK cookie for slot");
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            assert_eq!(seg.flags, TCP_SYN | TCP_ACK);
            s_isns[slot as usize] = seg.seq;

            let ack_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &slot_ip,
                &my_ip,
                200 + slot,
                c_port,
                443,
                c_isn + 1,
                seg.seq.wrapping_add(1),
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
            assert_eq!(state.tls_slot(slot as usize).state, TCP_ESTABLISHED);
            assert_eq!(state.tls_slot(slot as usize).peer_port, c_port);
        }
        assert_eq!(state.tls_handshakes_started, 0);

        // A forged ACK with a bogus cookie does not allocate or clobber any slot,
        // and emits an RFC 9293 §3.5.2 RST (`seq == seg.ack`, `ack == 0`).
        let bad_ack_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            99,
            59999,
            443,
            10_000,
            0xdead_beef,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        let bad_ack_rst = state
            .handle_frame_https(&content, &tls_cfg, &rx[..bad_ack_len], &mut tx)
            .expect("unknown 4-tuple forged ACK must emit RST");
        let seg_bad_ack = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..bad_ack_rst]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_bad_ack.flags, TCP_RST);
        assert_eq!(seg_bad_ack.seq, 0xdead_beef);
        assert_eq!(seg_bad_ack.ack, 0);
        assert_eq!(state.tls[0].peer_port, 51000);
        assert_eq!(
            state.tls[TLS_POOL_SIZE - 1].peer_port,
            51000 + (TLS_POOL_SIZE as u16) - 1
        );

        // Build TLS 1.3 ClientHello helper
        let client_x25519_priv = [0x44u8; 32];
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
        ch_rec[45] = 0x02;
        ch_rec[46] = (suite >> 8) as u8;
        ch_rec[47] = (suite & 0xff) as u8;
        ch_rec[48] = 1;
        ch_rec[51] = 59;
        ch_rec[52] = (TLS_EXT_SUPPORTED_VERSIONS >> 8) as u8;
        ch_rec[53] = (TLS_EXT_SUPPORTED_VERSIONS & 0xff) as u8;
        ch_rec[55] = 0x03;
        ch_rec[56] = 0x02;
        ch_rec[57] = 0x03;
        ch_rec[58] = 0x04;
        ch_rec[59] = (TLS_EXT_KEY_SHARE >> 8) as u8;
        ch_rec[60] = (TLS_EXT_KEY_SHARE & 0xff) as u8;
        ch_rec[62] = 38;
        ch_rec[64] = 36;
        ch_rec[65] = (TLS_GROUP_X25519 >> 8) as u8;
        ch_rec[66] = (TLS_GROUP_X25519 & 0xff) as u8;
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

        // 4. Complete TLS 1.3 on slot 0 (`51000`) WITHOUT `X-Origin-Verify` -> 403 Forbidden,
        // slot 1 (`51001`) WITH valid `X-Origin-Verify` -> 200 OK, and slot 99 (`51099`) streaming
        // multi-segment `/big.bin` -> `active_tx_slot == 99` O(1) burst TX!
        for (idx_num, (slot, http_req, expected_status)) in [
        (0u16, &b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n"[..], 403u16),
        (
            1u16,
            &b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789\r\n\r\n"[..],
            200u16,
        ),
        (
            99u16,
            &b"GET /big.bin HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789\r\n\r\n"[..],
            200u16,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let slot_ip = if slot < 2 {
            peer_ip
        } else {
            [peer_ip[0], peer_ip[1], peer_ip[2], peer_ip[3].wrapping_add((slot as u8) / 8 + 1)]
        };
        let c_port = 51000 + slot;
        let c_isn = 2000 + (slot as u32) * 100;
        let s_isn = s_isns[slot as usize];

        let ch_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &slot_ip,
            &my_ip,
            20 + slot,
            c_port,
            443,
            c_isn + 1,
            s_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch_rec,
        );
        let _ = state
            .handle_frame_https(&content, &tls_cfg, &rx[..ch_len], &mut tx)
            .expect("ServerHello");
        assert_eq!(state.tls_handshakes_started, (idx_num as u64) + 1);
        while state.poll_tcp_tx(&content, &mut tx).is_some() {}

        let mut c_fin_msg = [0u8; 36];
        c_fin_msg[0] = TLS_HS_FINISHED;
        c_fin_msg[3] = 32;
        c_fin_msg[4..36].copy_from_slice(&keys.expected_client_verify_data);

        let mut client_stream = [0u8; 512];
        let c_fin_len = encrypt_tls13_record(
            &keys.c_hs_keys,
            0,
            TLS_CONTENT_HANDSHAKE,
            &c_fin_msg,
            &mut client_stream,
        );
        let req_len = encrypt_tls13_record(
            &keys.c_ap_keys,
            0,
            TLS_CONTENT_APPLICATION_DATA,
            http_req,
            &mut client_stream[c_fin_len..],
        );
        let app_frame_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &slot_ip,
            &my_ip,
            30 + slot,
            c_port,
            443,
            c_isn + 1 + (ch_rec.len() as u32),
            s_isn.wrapping_add(1).wrapping_add(ref_flight_len as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &client_stream[..c_fin_len + req_len],
        );
        let r_app = state
            .handle_frame_https(&content, &tls_cfg, &rx[..app_frame_len], &mut tx)
            .expect("encrypted HTTP response");
        assert_eq!(state.last_https_status, expected_status);
        if slot == 99 {
            assert_eq!(state.active_tx_slot, 99);
            while state.poll_tcp_tx(&content, &mut tx).is_some() {}
            continue;
        }
        let seg_app = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_app]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let rlen = check_record_complete(seg_app.payload).unwrap();
        let mut pt = [0u8; 2048];
        let (_, pt_len) =
            decrypt_tls13_record(&keys.s_ap_keys, 0, &seg_app.payload[..rlen], &mut pt).unwrap();
        if expected_status == 403 {
            assert!(pt[..pt_len].starts_with(b"HTTP/1.1 403 Forbidden\r\n"));
        } else {
            assert!(pt[..pt_len].starts_with(b"HTTP/1.1 200 OK\r\n"));
            assert!(pt[..pt_len].ends_with(b"protected origin ok"));
        }
    }

        // 5. Verify RFC 5961 RST & SYN mitigations on active `tls[1]` (`51001`) + zeroization on exact RST:
        assert_ne!(state.tls[1].keys.test_inner().s_ap_keys.key, [0u8; 32]);
        let expected_rcv_nxt = state.tls[1].rcv_nxt;

        // 5a. Out-of-window RST (`> TCP_RCV_WND == 65535`) is silently dropped without tearing down `tls[1]`.
        let oow_rst_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            50,
            51001,
            443,
            expected_rcv_nxt.wrapping_add(100_000),
            0,
            TCP_RST,
            0,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..oow_rst_len], &mut tx)
                .is_none()
        );
        assert_eq!(state.tls[1].state, TCP_ESTABLISHED);
        assert_ne!(state.tls[1].keys.test_inner().s_ap_keys.key, [0u8; 32]);

        // 5b. In-window non-exact RST emits an RFC 5961 challenge ACK without tearing down `tls[1]`.
        let inw_rst_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            51,
            51001,
            443,
            expected_rcv_nxt.wrapping_add(42),
            0,
            TCP_RST,
            0,
            false,
            &[],
        );
        let r_chal = state
            .handle_frame_https(&content, &tls_cfg, &rx[..inw_rst_len], &mut tx)
            .expect("RFC 5961 challenge ACK on in-window RST");
        let seg_chal = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_chal]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_chal.flags, TCP_ACK);
        assert_eq!(seg_chal.ack, expected_rcv_nxt);
        assert_eq!(state.tls[1].state, TCP_ESTABLISHED);

        // 5c. Spoofed SYN against active `tls[1]` emits an RFC 5961 challenge ACK without clobbering `tls[1]`.
        let spoof_syn_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            52,
            51001,
            443,
            777_777,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let r_syn_chal = state
            .handle_frame_https(&content, &tls_cfg, &rx[..spoof_syn_len], &mut tx)
            .expect("RFC 5961 challenge ACK on spoofed SYN");
        let seg_syn_chal = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_syn_chal]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_syn_chal.flags, TCP_ACK);
        assert_eq!(seg_syn_chal.ack, expected_rcv_nxt);
        assert_eq!(state.tls[1].state, TCP_ESTABLISHED);

        // 5d. Exact-sequence RST (`seq == rcv_nxt`) immediately closes `tls[1]` and zeroizes all secrets.
        let exact_rst_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            53,
            51001,
            443,
            expected_rcv_nxt,
            0,
            TCP_RST,
            0,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..exact_rst_len], &mut tx)
                .is_none()
        );
        assert_eq!(state.tls[1].state, TCP_CLOSED);
        assert_eq!(state.tls[1].keys.test_inner().s_ap_keys.key, [0u8; 32]);
        assert_eq!(state.tls[1].keys.test_inner().c_ap_keys.key, [0u8; 32]);
        assert_eq!(state.tls[1].origin_verify_token_buf, [0u8; 64]);
        assert_eq!(state.tls[1].http_req_buf, [0u8; 16384]);

        // 6. `zeroize_secrets` closes and scrubs all 128 slots and ISN secret.
        state.zeroize_secrets();
        assert_eq!(state.isn_secret, [0u8; 32]);
        for i in 0..TLS_POOL_SIZE {
            assert_eq!(state.tls[i].state, TCP_CLOSED);
            assert_eq!(state.tls[i].keys.test_inner().s_ap_keys.key, [0u8; 32]);
        }
    });
}

#[test]
fn test_https_1byte_fragmentation_overlapping_retransmit_and_blind_rst_syn() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"fragmented ok",
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x44u8; 48], [0x55u8; 32], [0x66u8; 32]);

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::zeroed();
        state.reset_in_place(my_mac, 0x2222_3333);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_isn_secret([0x9au8; 32]);
        state.set_syn_cookie_epoch(28_000_000);

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        // 1. Spoofed 200-packet SYN flood allocates 0 TLS pool slots.
        for i in 0..200u16 {
            let spoof_ip = [198, 51, 100, (i & 0xff) as u8];
            let sl = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &spoof_ip,
                &my_ip,
                i,
                30_000 + i,
                HTTPS_PORT,
                0x1100_0000u32.wrapping_add(i as u32),
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..sl], &mut tx)
                    .is_some()
            );
        }
        assert_eq!(state.tls_handshakes_started, 0);

        // 2. Legitimate SYN -> stateless SYN-cookie SYN+ACK.
        let c_isn = 0x4000_0000u32;
        let syn_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            53_001,
            HTTPS_PORT,
            c_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa_len = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
            .unwrap();
        let s_isn = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .seq;

        let c_priv = [0x31u8; 32];
        let c_pub = uws_tls::x25519::x25519_basepoint(&c_priv);
        let mut ch = [0u8; 256];
        let ch_len = uws_tls::build_client_hello_record(
            b"uws.test",
            &[0x11u8; 32],
            &[0x22u8; 32],
            &c_pub,
            true,
            &mut ch,
        );

        // 3. Stream ClientHello 1 byte per TCP segment, injecting blind RFC 5961 RST/SYN
        //    attacks and RFC 793 §3.3 overlapping coalesced retransmissions (`[prev, cur]`).
        let mut flight = std::vec::Vec::new();
        for (idx, &b) in ch[..ch_len].iter().enumerate() {
            if idx == 12 {
                let rst_len = write_tcp_ipv4_frame(
                    &mut rx,
                    &my_mac,
                    &peer_mac,
                    &peer_ip,
                    &my_ip,
                    77,
                    53_001,
                    HTTPS_PORT,
                    c_isn.wrapping_add(500),
                    s_isn.wrapping_add(1),
                    TCP_RST,
                    65535,
                    false,
                    &[],
                );
                let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..rst_len], &mut tx);
                let syn_inj = write_tcp_ipv4_frame(
                    &mut rx,
                    &my_mac,
                    &peer_mac,
                    &peer_ip,
                    &my_ip,
                    78,
                    53_001,
                    HTTPS_PORT,
                    c_isn.wrapping_add(900),
                    0,
                    TCP_SYN,
                    65535,
                    false,
                    &[],
                );
                let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..syn_inj], &mut tx);
            }

            let (seq, slice_buf): (u32, [u8; 2]) = if idx > 0 && idx % 13 == 0 {
                (c_isn.wrapping_add(idx as u32), [ch[idx - 1], b])
            } else {
                (c_isn.wrapping_add(1 + idx as u32), [b, 0])
            };
            let plen = if idx > 0 && idx % 13 == 0 { 2 } else { 1 };
            let flen = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                100 + (idx as u16),
                53_001,
                HTTPS_PORT,
                seq,
                s_isn.wrapping_add(1),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &slice_buf[..plen],
            );
            if let Some(rn) = state.handle_frame_https(&content, &tls_cfg, &rx[..flen], &mut tx) {
                flight.extend_from_slice(
                    TcpSegment::parse(
                        Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                            .unwrap()
                            .payload,
                    )
                    .unwrap()
                    .payload,
                );
            }
            while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
                flight.extend_from_slice(
                    TcpSegment::parse(
                        Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                            .unwrap()
                            .payload,
                    )
                    .unwrap()
                    .payload,
                );
            }
        }
        assert!(
            uws_tls::parse_server_hello_record(&flight).is_some(),
            "1-byte fragmented + overlapping ClientHello must complete ServerHello flight"
        );
    });
}

#[test]
fn origin_verify_redaction_split_pipeline_dup_and_ws_colon() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};
        use uws_tls::x25519::x25519_basepoint;
        use uws_tls::{
            TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE, TLS_HS_FINISHED,
            check_record_complete, decrypt_tls13_record, encrypt_tls13_record,
            parse_client_hello_record,
        };

        let entries = [EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/plain; charset=utf-8\r\n",
            identity: b"protected ok",
            gzip: None,
            br: None,
        }];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

        let origin_token: [u8; 64] =
            *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32])
                .with_origin_verify_token(Some(origin_token));

        let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
        let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 2];

        let mut state = NetState::zeroed();
        state.reset_in_place(my_mac, 0x7777_6666);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = peer_ip;
        state.router_mac = peer_mac;
        state.router_mac_known = true;
        state.set_allow_plaintext_http(false);

        let mut rx = [0u8; 1514];
        let mut tx = [0u8; 1514];

        let open_tls = |state: &mut NetState,
                        port: u16,
                        c_isn: u32,
                        rx: &mut [u8; 1514],
                        tx: &mut [u8; 1514]| {
            let syn_len = write_tcp_ipv4_frame(
                rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                1,
                port,
                443,
                c_isn,
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            let r = state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], tx)
                .unwrap();
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let s_isn = seg.seq;
            let ack_len = write_tcp_ipv4_frame(
                rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                2,
                port,
                443,
                c_isn + 1,
                s_isn.wrapping_add(1),
                TCP_ACK,
                65535,
                false,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..ack_len], tx)
                    .is_none()
            );

            let client_x25519_priv = [0x44u8; 32];
            let client_x25519_pub = x25519_basepoint(&client_x25519_priv);
            let mut ch_rec = [0u8; 256];
            let ch_len = uws_tls::build_client_hello_record(
                b"uws.test",
                &[0xaau8; 32],
                &[0u8; 32],
                &client_x25519_pub,
                true,
                &mut ch_rec,
            );

            let parsed = parse_client_hello_record(&ch_rec[..ch_len]).unwrap();
            let mut ref_flight = [0u8; 8192];
            let (ref_flight_len, keys) = test_build_server_handshake_flight(
                &ch_rec[5..ch_len],
                &parsed,
                &tls_cfg.server_random,
                tls_cfg.vault.test_x25519_priv(),
                &tls_cfg.cert_der[..tls_cfg.cert_len],
                tls_cfg.vault.test_cert_priv(),
                &mut ref_flight,
            );
            let ch_frame_len = write_tcp_ipv4_frame(
                rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                3,
                port,
                443,
                c_isn + 1,
                s_isn.wrapping_add(1),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &ch_rec[..ch_len],
            );
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..ch_frame_len], tx)
                .unwrap();
            while state.poll_tcp_tx(&content, tx).is_some() {}
            (
                keys,
                c_isn + 1 + ch_len as u32,
                s_isn.wrapping_add(1).wrapping_add(ref_flight_len as u32),
            )
        };

        // Case A: Split-record valid X-Origin-Verify + pipelined 2nd valid request
        {
            let (keys, mut c_seq, s_seq) = open_tls(&mut state, 52000, 10_000, &mut rx, &mut tx);
            let mut c_fin_msg = [0u8; 36];
            c_fin_msg[0] = TLS_HS_FINISHED;
            c_fin_msg[3] = 32;
            c_fin_msg[4..36].copy_from_slice(&keys.expected_client_verify_data);

            let mut stream = [0u8; 1024];
            let l0 = encrypt_tls13_record(
                &keys.c_hs_keys,
                0,
                TLS_CONTENT_HANDSHAKE,
                &c_fin_msg,
                &mut stream,
            );
            // Split 1st request halfway through X-Origin-Verify value
            let part1 = b"GET / HTTP/1.1\r\nHost: uws.test\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef";
            let l1 = encrypt_tls13_record(
                &keys.c_ap_keys,
                0,
                TLS_CONTENT_APPLICATION_DATA,
                part1,
                &mut stream[l0..],
            );
            let f1 = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                10,
                52000,
                443,
                c_seq,
                s_seq,
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &stream[..l0 + l1],
            );
            c_seq = c_seq.wrapping_add((l0 + l1) as u32);
            let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..f1], &mut tx);
            assert!(!state.tls[0].resp_ready);

            // Second record completes req1 AND pipelines req2
            let part2 = b"0123456789abcdef0123456789abcdef\r\n\r\nGET /index.html HTTP/1.1\r\nHost: uws.test\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\nConnection: close\r\n\r\n";
            let l2 = encrypt_tls13_record(
                &keys.c_ap_keys,
                1,
                TLS_CONTENT_APPLICATION_DATA,
                part2,
                &mut stream,
            );
            let f2 = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                11,
                52000,
                443,
                c_seq,
                s_seq,
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &stream[..l2],
            );
            c_seq = c_seq.wrapping_add(l2 as u32);
            let r_app = state
                .handle_frame_https(&content, &tls_cfg, &rx[..f2], &mut tx)
                .unwrap();
            assert_eq!(state.last_https_status, 200);
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r_app]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let rlen = check_record_complete(seg.payload).unwrap();
            let mut pt = [0u8; 2048];
            let (_, pt_len) =
                decrypt_tls13_record(&keys.s_ap_keys, 0, &seg.payload[..rlen], &mut pt).unwrap();
            assert!(pt[..pt_len].starts_with(b"HTTP/1.1 200 OK\r\n"));
            // Req1 bytes inside http_req_buf[..http_req_consumed] must be redacted
            assert!(
                !state.tls[0].http_req_buf[..state.tls[0].http_req_consumed]
                    .windows(8)
                    .any(|w| origin_token.windows(8).any(|tw| w == tw))
            );
            while state.poll_tcp_tx(&content, &mut tx).is_some() {}

            // ACK the response so keep-alive advances to the pipelined 2nd request
            let ack_done = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                12,
                52000,
                443,
                c_seq,
                state.tls[0]
                    .tx_base_seq
                    .wrapping_add(state.tls[0].tx_len as u32),
                TCP_ACK,
                65535,
                false,
                &[],
            );
            let r2_app = state
                .handle_frame_https(&content, &tls_cfg, &rx[..ack_done], &mut tx)
                .unwrap();
            assert_eq!(state.last_https_status, 200);
            let seg2 = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r2_app]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let rlen2 = check_record_complete(seg2.payload).unwrap();
            let (_, pt2_len) =
                decrypt_tls13_record(&keys.s_ap_keys, 1, &seg2.payload[..rlen2], &mut pt).unwrap();
            assert!(pt[..pt2_len].starts_with(b"HTTP/1.1 200 OK\r\n"));
            while state.poll_tcp_tx(&content, &mut tx).is_some() {}
        }

        // Case B: Duplicate X-Origin-Verify -> 400 and redacted
        // Case C: Whitespace before ':' -> 400 and redacted
        for (idx, (port, req_bytes)) in [
            (
                1u16,
                &b"GET / HTTP/1.1\r\nHost: uws.test\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\nX-Origin-Verify: ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\r\n\r\n"[..],
            ),
            (
                2u16,
                &b"GET / HTTP/1.1\r\nHost: uws.test\r\nX-Origin-Verify : 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n"[..],
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let (keys, c_seq, s_seq) = open_tls(&mut state, 52000 + port, 20_000 + (idx as u32) * 1000, &mut rx, &mut tx);
            let mut c_fin_msg = [0u8; 36];
            c_fin_msg[0] = TLS_HS_FINISHED;
            c_fin_msg[3] = 32;
            c_fin_msg[4..36].copy_from_slice(&keys.expected_client_verify_data);
            let mut stream = [0u8; 512];
            let l0 = encrypt_tls13_record(&keys.c_hs_keys, 0, TLS_CONTENT_HANDSHAKE, &c_fin_msg, &mut stream);
            let l1 = encrypt_tls13_record(&keys.c_ap_keys, 0, TLS_CONTENT_APPLICATION_DATA, req_bytes, &mut stream[l0..]);
            let f = write_tcp_ipv4_frame(
                &mut rx, &my_mac, &peer_mac, &peer_ip, &my_ip, 20, 52000 + port, 443, c_seq, s_seq,
                TCP_PSH | TCP_ACK, 65535, false, &stream[..l0 + l1],
            );
            let r_app = state.handle_frame_https(&content, &tls_cfg, &rx[..f], &mut tx).unwrap();
            assert_eq!(state.last_https_status, 400);
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..r_app]).unwrap().payload).unwrap().payload,
            ).unwrap();
            let rlen = check_record_complete(seg.payload).unwrap();
            let mut pt = [0u8; 2048];
            let (_, pt_len) = decrypt_tls13_record(&keys.s_ap_keys, 0, &seg.payload[..rlen], &mut pt).unwrap();
            assert!(pt[..pt_len].starts_with(b"HTTP/1.1 400 Bad Request\r\n"));
        }
    });
}

#[test]
fn test_blind_off_path_fin_rejected() {
    use uws_content_format::{EncodeEntry, encode};
    use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
    use uws_tls::x25519::x25519_basepoint;
    use uws_tls::{
        TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE, TLS_EXT_SIGNATURE_ALGORITHMS,
        TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519, TLS_HS_CLIENT_HELLO,
        TLS_SIG_ECDSA_SECP384R1_SHA384,
    };
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            let entries = [EncodeEntry {
                path: b"/",
                headers: b"Content-Type: text/plain\r\nETag: \"fin-ok\"\r\n",
                identity: b"fin-ok",
                gzip: None,
                br: None,
            }];
            let blob = encode(&entries).unwrap();
            let content = Content::parse(&blob).unwrap();

            let mut tls_cfg =
                TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32]);
            tls_cfg
                .vault
                .set_mlkem_encaps_m(uws_tls::Secret::new([0x5au8; 32]));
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
            let src_port = 51443u16;
            let c_isn = 10_000u32;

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
                .expect("SYN|ACK");
            let sa_seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let s_isn = sa_seg.seq;

            let c_x25519_priv = [0x11u8; 32];
            let c_x25519_pub = x25519_basepoint(&c_x25519_priv);
            let mut ch_rec = [0u8; 109];
            ch_rec[0] = TLS_CONTENT_HANDSHAKE;
            ch_rec[1] = 0x03;
            ch_rec[2] = 0x01;
            ch_rec[4] = 104;
            ch_rec[5] = TLS_HS_CLIENT_HELLO;
            ch_rec[8] = 100;
            ch_rec[9] = 0x03;
            ch_rec[10] = 0x03;
            ch_rec[11..43].fill(0xaa);
            ch_rec[45] = 0x02;
            ch_rec[46] = (TLS_CHACHA20_POLY1305_SHA256 >> 8) as u8;
            ch_rec[47] = (TLS_CHACHA20_POLY1305_SHA256 & 0xff) as u8;
            ch_rec[48] = 1;
            ch_rec[51] = 57;
            ch_rec[52] = (TLS_EXT_SUPPORTED_VERSIONS >> 8) as u8;
            ch_rec[53] = (TLS_EXT_SUPPORTED_VERSIONS & 0xff) as u8;
            ch_rec[55] = 0x03;
            ch_rec[56] = 0x02;
            ch_rec[57] = 0x03;
            ch_rec[58] = 0x04;
            ch_rec[59] = (TLS_EXT_KEY_SHARE >> 8) as u8;
            ch_rec[60] = (TLS_EXT_KEY_SHARE & 0xff) as u8;
            ch_rec[62] = 38;
            ch_rec[64] = 36;
            ch_rec[65] = (TLS_GROUP_X25519 >> 8) as u8;
            ch_rec[66] = (TLS_GROUP_X25519 & 0xff) as u8;
            ch_rec[68] = 32;
            ch_rec[69..101].copy_from_slice(&c_x25519_pub);
            ch_rec[101] = (TLS_EXT_SIGNATURE_ALGORITHMS >> 8) as u8;
            ch_rec[102] = (TLS_EXT_SIGNATURE_ALGORITHMS & 0xff) as u8;
            ch_rec[104] = 0x04;
            ch_rec[106] = 0x02;
            ch_rec[107] = (TLS_SIG_ECDSA_SECP384R1_SHA384 >> 8) as u8;
            ch_rec[108] = (TLS_SIG_ECDSA_SECP384R1_SHA384 & 0xff) as u8;

            let ch_flen = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                2,
                src_port,
                443,
                c_isn + 1,
                s_isn + 1,
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &ch_rec,
            );
            let mut hs_wire = 0usize;
            if let Some(n) = state.handle_frame_https(&content, &tls_cfg, &rx[..ch_flen], &mut tx) {
                hs_wire += TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload
                .len();
            }
            while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
                hs_wire += TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload
                .len();
            }

            let c_seq = c_isn + 1 + ch_rec.len() as u32;
            let s_ack = s_isn + 1 + hs_wire as u32;

            // Blind off-path FIN and FIN|ACK must be ignored without closing or zeroizing the slot.
            for bad_seq in [0xdead_beefu32, c_seq.wrapping_add(1)] {
                for flags in [TCP_FIN, TCP_FIN | TCP_ACK] {
                    let fin_flen = write_tcp_ipv4_frame(
                        &mut rx,
                        &my_mac,
                        &peer_mac,
                        &peer_ip,
                        &my_ip,
                        3,
                        src_port,
                        443,
                        bad_seq,
                        s_ack,
                        flags,
                        65535,
                        false,
                        &[],
                    );
                    assert!(
                        state
                            .handle_frame_https(&content, &tls_cfg, &rx[..fin_flen], &mut tx)
                            .is_none(),
                        "off-path FIN (seq={bad_seq:#x}, flags={flags:#x}) must not emit FIN|ACK"
                    );
                    assert_eq!(state.tls[0].state, TCP_ESTABLISHED);
                    assert_eq!(state.tls[0].rcv_nxt, c_seq);
                    assert_ne!(state.tls[0].keys.test_inner().s_ap_keys.key, [0u8; 32]);
                }
            }

            // Retransmitted peer FIN after server sent FIN must be re-ACKed without advancing rcv_nxt.
            state.tls[0].fin_sent = true;
            state.tls[0].fin_acked = false;
            state.tls[0].state = TCP_FIN_WAIT_1;
            state.tls[0].rcv_nxt = c_seq.wrapping_add(1);
            state.rebuild_conn_meta();
            let dup_fin_flen = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                4,
                src_port,
                443,
                c_seq,
                s_ack,
                TCP_FIN | TCP_ACK,
                65535,
                false,
                &[],
            );
            let ack_len = state
                .handle_frame_https(&content, &tls_cfg, &rx[..dup_fin_flen], &mut tx)
                .expect("retransmitted FIN must be re-ACKed");
            let ack_eth = EthFrame::parse(&tx[..ack_len]).unwrap();
            let ack_ip = Ipv4Packet::parse(ack_eth.payload).unwrap();
            let ack_seg = TcpSegment::parse(ack_ip.payload).unwrap();
            assert_eq!(ack_seg.flags & (TCP_FIN | TCP_ACK), TCP_ACK);
            assert_eq!(ack_seg.ack, c_seq.wrapping_add(1));
            assert_eq!(state.tls[0].rcv_nxt, c_seq.wrapping_add(1));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn test_sequence_gated_idle_ticks_peer_mac_and_stalled_eviction() {
    run_big_stack(|| {
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let attacker_mac = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];

        let big_body = [b'A'; 8192];
        let blob = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: &big_body,
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32]);

        let mut conn = TlsTcpConn::new();
        conn.accept_syn_cookie(&peer_mac, &peer_ip, 50000, 443, 1000, 2000);
        conn.tls_stage = TLS_STAGE_APP_DATA;
        conn.hs_len = 500;
        conn.tx_len = 500;
        conn.tx_sent = 500;
        conn.tx_max_sent = 500;
        conn.tx_acked = 0;
        conn.idle_ticks = 4;

        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // 1. Blind off-path ACK with out-of-window seq must NOT overwrite peer_mac or reset idle_ticks.
        let off_path = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000u32.wrapping_add(100_000),
            ack: 1001u32.wrapping_add(200),
            flags: TCP_ACK,
            window: 1234,
            payload: &[],
        };
        let _ = conn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &attacker_mac,
            &my_mac,
            &my_ip,
            1,
            &off_path,
            &mut tx,
        );
        assert_eq!(conn.peer_mac, peer_mac);
        assert_eq!(conn.idle_ticks, 4);
        assert_eq!(conn.tx_acked, 0);

        // 2. Valid-seq zero-progress dup-ACK while tx_sent > tx_acked must NOT reset idle_ticks.
        let dup_ack = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let _ = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 2, &dup_ack, &mut tx,
        );
        assert_eq!(conn.idle_ticks, 4);

        // 3. Valid-seq forward-progress ACK advancing tx_acked DOES reset idle_ticks.
        let prog_ack = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(250),
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let _ = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 3, &prog_ack, &mut tx,
        );
        assert_eq!(conn.tx_acked, 250);
        assert_eq!(conn.idle_ticks, 0);

        // 4. find_allocatable_tls_slot evicts stalled resp_ready==true slot once idle_ticks >= 6.
        let mut state = NetState::new(my_mac, 0x1234_5678);
        for i in 0..TLS_POOL_SIZE {
            state.tls[i].state = TCP_ESTABLISHED;
            state.tls[i].tls_stage = TLS_STAGE_APP_DATA;
            state.tls[i].resp_ready = true;
            state.tls[i].resp_keep_alive = true;
            state.tls[i].http_enc_len = 1220;
            state.tls[i].tx_len = 1220;
            state.tls[i].idle_ticks = 2;
        }
        state.rebuild_conn_meta();
        assert_eq!(state.find_allocatable_tls_slot(), None);
        state.tls[7].idle_ticks = 6;
        state.rebuild_conn_meta();
        assert_eq!(state.find_allocatable_tls_slot(), Some(7));
    });
}

#[test]
fn test_tls_record_ccs_and_alert_hardening() {
    run_big_stack(|| {
        use uws_tls::aead::TLS_AES_128_GCM_SHA256;
        use uws_tls::{
            TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE,
            encrypt_tls13_record,
        };

        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];

        let blob = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"ok",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32]);

        // 1. Plaintext CCS in TLS_STAGE_APP_DATA must fail closed.
        let mut conn = TlsTcpConn::new();
        conn.accept_syn_cookie(&peer_mac, &peer_ip, 50001, 443, 1000, 2000);
        conn.tls_stage = TLS_STAGE_APP_DATA;
        let ccs = [0x14u8, 0x03, 0x03, 0x00, 0x01, 0x01];
        conn.rx_buf[..6].copy_from_slice(&ccs);
        conn.rx_len = 6;
        let (ok, _, _, _) = conn.process_rx_records(&content, &tls_cfg, 0);
        assert!(!ok, "post-handshake plaintext CCS must be rejected");

        // 2. Malformed CCS (payload != 0x01) in WAIT_CLIENT_FINISHED must fail closed.
        let mut conn2 = TlsTcpConn::new();
        conn2.accept_syn_cookie(&peer_mac, &peer_ip, 50002, 443, 1000, 2000);
        conn2.tls_stage = TLS_STAGE_WAIT_CLIENT_FINISHED;
        let bad_ccs = [0x14u8, 0x03, 0x03, 0x00, 0x01, 0x02];
        conn2.rx_buf[..6].copy_from_slice(&bad_ccs);
        conn2.rx_len = 6;
        let (ok2, _, _, _) = conn2.process_rx_records(&content, &tls_cfg, 0);
        assert!(!ok2, "malformed CCS must be rejected");

        // 3. Up to 2 valid CCS in WAIT_CLIENT_FINISHED accepted; 3rd fails closed.
        let mut conn3 = TlsTcpConn::new();
        conn3.accept_syn_cookie(&peer_mac, &peer_ip, 50003, 443, 1000, 2000);
        conn3.tls_stage = TLS_STAGE_WAIT_CLIENT_FINISHED;
        conn3.rx_buf[0..6].copy_from_slice(&ccs);
        conn3.rx_buf[6..12].copy_from_slice(&ccs);
        conn3.rx_len = 12;
        let (ok3a, _, _, _) = conn3.process_rx_records(&content, &tls_cfg, 0);
        assert!(ok3a);
        assert_eq!(conn3.ccs_rcvd, 2);
        conn3.rx_buf[0..6].copy_from_slice(&ccs);
        conn3.rx_len = 6;
        let (ok3b, _, _, _) = conn3.process_rx_records(&content, &tls_cfg, 0);
        assert!(!ok3b, "3rd CCS must fail closed");

        // 4. Encrypted alerts & unexpected inner_type in TLS_STAGE_APP_DATA.
        let mut keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
        keys.c_ap_keys = uws_tls::derive_traffic_keys(TLS_AES_128_GCM_SHA256, &[0x99u8; 32]);
        keys.s_ap_keys = uws_tls::derive_traffic_keys(TLS_AES_128_GCM_SHA256, &[0x88u8; 32]);

        let mut conn4 = TlsTcpConn::new();
        conn4.accept_syn_cookie(&peer_mac, &peer_ip, 50004, 443, 1000, 2000);
        conn4.tls_stage = TLS_STAGE_APP_DATA;
        conn4
            .keys
            .install_handshake_keys(&keys, TLS_AES_128_GCM_SHA256, 0, 0, false);

        // 4a. user_canceled warning alert [1, 90] is ignored.
        let mut rec = [0u8; 64];
        let n_uc = encrypt_tls13_record(&keys.c_ap_keys, 0, TLS_CONTENT_ALERT, &[1, 90], &mut rec);
        conn4.rx_buf[..n_uc].copy_from_slice(&rec[..n_uc]);
        conn4.rx_len = n_uc;
        let (ok_uc, _, _, _) = conn4.process_rx_records(&content, &tls_cfg, 0);
        assert!(ok_uc, "user_canceled warning alert must be ignored");
        assert!(!conn4.resp_ready);

        // 4b. Unexpected inner_type (TLS_CONTENT_HANDSHAKE in APP_DATA) fails closed.
        let n_hs = encrypt_tls13_record(
            &keys.c_ap_keys,
            1,
            TLS_CONTENT_HANDSHAKE,
            &[0x01, 0x02],
            &mut rec,
        );
        conn4.rx_buf[..n_hs].copy_from_slice(&rec[..n_hs]);
        conn4.rx_len = n_hs;
        let (ok_hs, _, _, _) = conn4.process_rx_records(&content, &tls_cfg, 0);
        assert!(!ok_hs, "unexpected inner_type in APP_DATA must fail closed");

        // 4c. Fatal non-close_notify alert [2, 40] fails closed.
        let mut conn5 = TlsTcpConn::new();
        conn5.accept_syn_cookie(&peer_mac, &peer_ip, 50005, 443, 1000, 2000);
        conn5.tls_stage = TLS_STAGE_APP_DATA;
        conn5
            .keys
            .install_handshake_keys(&keys, TLS_AES_128_GCM_SHA256, 0, 0, false);
        let n_fa = encrypt_tls13_record(&keys.c_ap_keys, 0, TLS_CONTENT_ALERT, &[2, 40], &mut rec);
        conn5.rx_buf[..n_fa].copy_from_slice(&rec[..n_fa]);
        conn5.rx_len = n_fa;
        let (ok_fa, _, _, _) = conn5.process_rx_records(&content, &tls_cfg, 0);
        assert!(!ok_fa, "non-close_notify alert must fail closed");

        // Suppress unused warnings
        let _ = (my_mac, my_ip, TLS_CONTENT_APPLICATION_DATA);
    });
}

#[test]
fn test_protocol_crypto_hardening_five_fixes() {
    run_big_stack(|| {
        use uws_tls::aead::TLS_AES_128_GCM_SHA256;
        use uws_tls::{TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, encrypt_tls13_record};

        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];
        let body = [b'X'; 4096];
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
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // --- Fix 1: SEG.ACK > SND.NXT rejected in both TlsTcpConn and TcpConn ---
        let mut tconn = TlsTcpConn::new();
        tconn.accept_syn_cookie(&peer_mac, &peer_ip, 51000, 443, 1000, 2000);
        tconn.tls_stage = TLS_STAGE_APP_DATA;
        tconn.hs_len = 3660;
        tconn.tx_len = 3660;
        tconn.tx_sent = 1220;
        tconn.tx_max_sent = 1220;
        tconn.tx_acked = 0;
        tconn.idle_ticks = 4;

        let future_ack = TcpSegment {
            src_port: 51000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(2440), // > tx_sent (1220)
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let (r_fut, _, _, _) = tconn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            1,
            &future_ack,
            &mut tx,
        );
        assert!(r_fut.is_none());
        assert_eq!(tconn.tx_acked, 0);
        assert_eq!(tconn.tx_sent, 1220);
        assert_eq!(tconn.idle_ticks, 4);

        let mut pconn = TcpConn::new();
        let _ = pconn.accept_syn(
            &peer_mac, &peer_ip, 51001, 80, 1000, 5000, &my_mac, &my_ip, 2, &mut tx,
        );
        pconn.state = TCP_ESTABLISHED;
        pconn.resp_ready = true;
        pconn.resp_len = 3660;
        pconn.resp_sent = 1220;
        pconn.resp_acked = 0;
        pconn.idle_ticks = 4;
        let p_future_ack = TcpSegment {
            src_port: 51001,
            dst_port: 80,
            seq: 1001,
            ack: 5001u32.wrapping_add(2440), // > resp_sent (1220)
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let pr = pconn.handle_segment(
            &content,
            &peer_mac,
            &my_mac,
            &my_ip,
            3,
            &p_future_ack,
            &mut tx,
        );
        assert!(pr.is_none());
        assert_eq!(pconn.resp_acked, 0);
        assert_eq!(pconn.resp_sent, 1220);
        assert_eq!(pconn.idle_ticks, 4);

        // --- Fix 2: Slowloris progress-gate bypass + user_canceled cap (<= 2) ---
        let mut keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
        keys.c_ap_keys.cipher_suite = TLS_AES_128_GCM_SHA256;
        keys.c_ap_keys.key = [0x77u8; 32];
        keys.c_ap_keys.iv = [0x88u8; 12];
        keys.s_ap_keys.cipher_suite = TLS_AES_128_GCM_SHA256;
        keys.s_ap_keys.key = [0x99u8; 32];
        keys.s_ap_keys.iv = [0xaau8; 12];

        let mut sl = TlsTcpConn::new();
        sl.accept_syn_cookie(&peer_mac, &peer_ip, 51002, 443, 1000, 2000);
        sl.tls_stage = TLS_STAGE_APP_DATA;
        sl.keys
            .install_handshake_keys(&keys, TLS_AES_128_GCM_SHA256, 0, 0, false);
        sl.idle_ticks = 5;

        // 2a. Empty ACK with no pending TX must NOT reset idle_ticks.
        let empty_ack = TcpSegment {
            src_port: 51002,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let _ = sl.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 4, &empty_ack, &mut tx,
        );
        assert_eq!(sl.idle_ticks, 5);

        // 2b. 0-byte APPLICATION_DATA record must NOT reset idle_ticks.
        let mut rec = [0u8; 128];
        let mut c_seq_num: u64 = 0;
        let mut c_tcp_seq: u32 = 2000;
        let r0 = encrypt_tls13_record(
            &keys.c_ap_keys,
            c_seq_num,
            TLS_CONTENT_APPLICATION_DATA,
            &[],
            &mut rec,
        );
        c_seq_num += 1;
        let seg0 = TcpSegment {
            src_port: 51002,
            dst_port: 443,
            seq: c_tcp_seq,
            ack: 1001,
            flags: TCP_PSH | TCP_ACK,
            window: 65535,
            payload: &rec[..r0],
        };
        c_tcp_seq = c_tcp_seq.wrapping_add(r0 as u32);
        let _ = sl.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 5, &seg0, &mut tx,
        );
        assert_eq!(sl.idle_ticks, 5);

        // 2c. Ignored user_canceled alerts do NOT reset idle_ticks; capped at <= 2 (3rd closes with RST).
        for i in 0..2 {
            let ru = encrypt_tls13_record(
                &keys.c_ap_keys,
                c_seq_num,
                TLS_CONTENT_ALERT,
                &[1, 90],
                &mut rec,
            );
            c_seq_num += 1;
            let segu = TcpSegment {
                src_port: 51002,
                dst_port: 443,
                seq: c_tcp_seq,
                ack: 1001,
                flags: TCP_PSH | TCP_ACK,
                window: 65535,
                payload: &rec[..ru],
            };
            c_tcp_seq = c_tcp_seq.wrapping_add(ru as u32);
            let _ = sl.handle_segment(
                &content,
                &tls_cfg,
                0,
                &peer_mac,
                &my_mac,
                &my_ip,
                6 + i,
                &segu,
                &mut tx,
            );
            assert_eq!(sl.state, TCP_ESTABLISHED);
            assert_eq!(sl.idle_ticks, 5);
        }
        // Real non-empty APPLICATION_DATA DOES reset idle_ticks.
        let rd = encrypt_tls13_record(
            &keys.c_ap_keys,
            c_seq_num,
            TLS_CONTENT_APPLICATION_DATA,
            b"GET /",
            &mut rec,
        );
        c_seq_num += 1;
        let segd = TcpSegment {
            src_port: 51002,
            dst_port: 443,
            seq: c_tcp_seq,
            ack: 1001,
            flags: TCP_PSH | TCP_ACK,
            window: 65535,
            payload: &rec[..rd],
        };
        c_tcp_seq = c_tcp_seq.wrapping_add(rd as u32);
        let _ = sl.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 8, &segd, &mut tx,
        );
        assert_eq!(sl.idle_ticks, 0);
        assert_eq!(sl.http_req_len, 5);

        // 3rd user_canceled alert MUST fail and RST+close.
        let ru3 = encrypt_tls13_record(
            &keys.c_ap_keys,
            c_seq_num,
            TLS_CONTENT_ALERT,
            &[1, 90],
            &mut rec,
        );
        let segu3 = TcpSegment {
            src_port: 51002,
            dst_port: 443,
            seq: c_tcp_seq,
            ack: 1001,
            flags: TCP_PSH | TCP_ACK,
            window: 65535,
            payload: &rec[..ru3],
        };
        let (rst3, _, _, _) = sl.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 9, &segu3, &mut tx,
        );
        let rst_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rst3.unwrap()]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_ne!(rst_seg.flags & TCP_RST, 0);
        assert_eq!(sl.state, TCP_CLOSED);

        // 2d. Discarding payload when resp_ready && !resp_keep_alive (and !fin_sent) must NOT reset idle_ticks.
        let mut disc = TlsTcpConn::new();
        disc.accept_syn_cookie(&peer_mac, &peer_ip, 51003, 443, 1000, 2000);
        disc.tls_stage = TLS_STAGE_APP_DATA;
        disc.resp_ready = true;
        disc.resp_keep_alive = false;
        disc.http_enc_len = 500;
        disc.tx_len = 524;
        disc.tx_sent = 500;
        disc.tx_max_sent = 500;
        disc.tx_acked = 0;
        disc.idle_ticks = 5;
        let disc_seg = TcpSegment {
            src_port: 51003,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_PSH | TCP_ACK,
            window: 65535,
            payload: b"junk",
        };
        let _ = disc.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 10, &disc_seg, &mut tx,
        );
        assert_eq!(disc.idle_ticks, 5);

        // --- Fix 4: ARP SPA = 0.0.0.0 router_mac poisoning + DHCP_ACK reset ---
        let mut ns = NetState::new(my_mac, 0x4455_6677);
        assert_eq!(ns.phase, PHASE_DISCOVERING);
        assert!(!ns.router_mac_known);
        let attacker_mac = [0x02, 0xde, 0xad, 0xbe, 0xef, 0x01];
        let mut arp_rx = [0u8; ARP_FRAME_LEN];
        write_arp_frame(
            &mut arp_rx,
            &my_mac,
            &attacker_mac,
            ARP_OP_REQUEST,
            &attacker_mac,
            &[0, 0, 0, 0], // SPA = 0.0.0.0
            &[0; 6],
            &[10, 0, 2, 15],
        );
        assert!(ns.handle_frame(&arp_rx, &mut tx).is_none());
        assert!(
            !ns.router_mac_known,
            "SPA=0.0.0.0 must never poison router_mac"
        );

        // Even in PHASE_BOUND, multicast/zero SHA must be rejected.
        ns.phase = PHASE_BOUND;
        ns.router = [10, 0, 2, 2];
        let mcast_mac = [0x01, 0x00, 0x5e, 0x00, 0x00, 0x01];
        write_arp_frame(
            &mut arp_rx,
            &my_mac,
            &mcast_mac,
            ARP_OP_REPLY,
            &mcast_mac,
            &[10, 0, 2, 2],
            &my_mac,
            &my_ip,
        );
        assert!(ns.handle_frame(&arp_rx, &mut tx).is_none());
        assert!(!ns.router_mac_known);
        write_arp_frame(
            &mut arp_rx,
            &my_mac,
            &[0; 6],
            ARP_OP_REPLY,
            &[0; 6],
            &[10, 0, 2, 2],
            &my_mac,
            &my_ip,
        );
        assert!(ns.handle_frame(&arp_rx, &mut tx).is_none());
        assert!(!ns.router_mac_known);

        // DHCP_ACK resets stale router_mac_known and ARPs for the new router when ip.src != router.
        ns.phase = PHASE_REQUESTING;
        ns.router_mac = attacker_mac;
        ns.router_mac_known = true;
        let mut dhcp_f = [0u8; ETH_HDR_LEN + IPV4_HDR_LEN + UDP_HDR_LEN + 300];
        write_eth_header(&mut dhcp_f, &my_mac, &peer_mac, ETHERTYPE_IPV4);
        write_ipv4_header(
            &mut dhcp_f,
            ETH_HDR_LEN,
            IPV4_PROTO_UDP,
            &[10, 0, 2, 99], // DHCP server != router (10.0.2.2)
            &my_ip,
            1,
            8 + 300,
        );
        let uoff = ETH_HDR_LEN + IPV4_HDR_LEN;
        write_u16_be(&mut dhcp_f, uoff, DHCP_SERVER_PORT);
        write_u16_be(&mut dhcp_f, uoff + 2, DHCP_CLIENT_PORT);
        write_u16_be(&mut dhcp_f, uoff + 4, 308);
        let doff = uoff + UDP_HDR_LEN;
        dhcp_f[doff] = 2;
        dhcp_f[doff + 1] = 1;
        dhcp_f[doff + 2] = 6;
        write_u32_be(&mut dhcp_f, doff + 4, 0x4455_6677);
        write_ipv4_addr(&mut dhcp_f, doff + 16, &my_ip);
        write_mac(&mut dhcp_f, doff + 28, &my_mac);
        write_u32_be(&mut dhcp_f, doff + 236, DHCP_MAGIC_COOKIE);
        let opts = [
            53, 1, DHCP_ACK, 54, 4, 10, 0, 2, 99, 1, 4, 255, 255, 255, 0, 3, 4, 10, 0, 2, 2, 6, 4,
            10, 0, 2, 3, 26, 2, 0x05, 0xdc, 255,
        ];
        dhcp_f[doff + 240..doff + 240 + opts.len()].copy_from_slice(&opts);
        let arp_req = ns.handle_frame(&dhcp_f, &mut tx);
        assert_eq!(arp_req, Some(ARP_FRAME_LEN));
        assert!(
            !ns.router_mac_known,
            "DHCP_ACK must reset stale router_mac_known"
        );

        // --- Fix 5: Window clamping, clean close_notify+FIN, FIN_WAIT_1 FIN retransmit, immediate close ---
        // 5a. Window clamping in TlsTcpConn::send_next_hs_chunk (peer_wnd = 200).
        let mut wc = TlsTcpConn::new();
        wc.accept_syn_cookie(&peer_mac, &peer_ip, 51004, 443, 1000, 2000);
        wc.hs_len = 1000;
        wc.tx_len = 1000;
        wc.peer_wnd = 200;
        let wlen1 = wc.poll_tx(&content, &my_mac, &my_ip, 20, &mut tx).unwrap();
        let wseg1 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..wlen1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(wseg1.payload.len(), 200);
        assert_eq!(wc.tx_sent, 200);
        assert!(wc.poll_tx(&content, &my_mac, &my_ip, 21, &mut tx).is_none());

        // 5b. Window clamping in TcpConn::send_next_chunk + 1-byte ZWP on poll_retransmit.
        let mut pc = TcpConn::new();
        let _ = pc.accept_syn(
            &peer_mac, &peer_ip, 51005, 80, 1000, 6000, &my_mac, &my_ip, 22, &mut tx,
        );
        let req = b"GET / HTTP/1.1\r\nHost: x\r\n\r\n";
        let req_seg = TcpSegment {
            src_port: 51005,
            dst_port: 80,
            seq: 1001,
            ack: 6001,
            flags: TCP_PSH | TCP_ACK,
            window: 150,
            payload: req,
        };
        let r_p1 = pc
            .handle_segment(&content, &peer_mac, &my_mac, &my_ip, 23, &req_seg, &mut tx)
            .unwrap();
        let pseg1 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_p1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(pseg1.payload.len(), 150);
        assert_eq!(pc.resp_sent, 150);
        pc.peer_wnd = 0;
        pc.resp_acked = 150;
        let r_zwp = pc
            .poll_retransmit(&content, &my_mac, &my_ip, 24, &mut tx)
            .unwrap();
        let zwp_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_zwp]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(zwp_seg.payload.len(), 1);

        // 5c. Clean close_notify + FIN after Connection: close (fin_sent && !peer_fin_rcvd) -> ACK, NOT RST.
        let mut cc = TlsTcpConn::new();
        cc.accept_syn_cookie(&peer_mac, &peer_ip, 51006, 443, 1000, 2000);
        cc.tls_stage = TLS_STAGE_APP_DATA;
        cc.resp_ready = true;
        cc.resp_keep_alive = false;
        cc.http_enc_len = 100;
        cc.tx_len = 124;
        cc.tx_sent = 124;
        cc.tx_max_sent = 124;
        cc.tx_acked = 124;
        cc.fin_sent = true;
        cc.fin_acked = false;
        cc.state = TCP_FIN_WAIT_1;
        // First verify emit_last_ack_fin retransmits FIN|ACK in TCP_FIN_WAIT_1!
        let fin_retx = cc.emit_last_ack_fin(&my_mac, &my_ip, 25, &mut tx).unwrap();
        let fin_retx_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..fin_retx]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(fin_retx_seg.flags, TCP_FIN | TCP_ACK);
        assert_eq!(fin_retx_seg.seq, 1001u32.wrapping_add(124));

        // Client sends close_notify (24 bytes) + FIN + ACK(125): must reply with clean ACK (no RST) and close!
        let cn_fin = TcpSegment {
            src_port: 51006,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(125),
            flags: TCP_PSH | TCP_FIN | TCP_ACK,
            window: 65535,
            payload: &[0x17u8; 24],
        };
        let (r_cn, _, _, _) = cc.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 26, &cn_fin, &mut tx,
        );
        let cn_reply = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_cn.unwrap()]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(
            cn_reply.flags, TCP_ACK,
            "clean close_notify+FIN must NOT trigger TCP_RST"
        );
        assert_eq!(cn_reply.ack, 2000u32.wrapping_add(25));
        assert_eq!(cc.state, TCP_CLOSED);

        // 5d. Immediate close in handle_ack_and_keepalive when fin_acked && peer_fin_rcvd (even from TCP_FIN_WAIT_1).
        let mut ic = TlsTcpConn::new();
        ic.accept_syn_cookie(&peer_mac, &peer_ip, 51007, 443, 1000, 2000);
        ic.tls_stage = TLS_STAGE_APP_DATA;
        ic.resp_ready = true;
        ic.resp_keep_alive = false;
        ic.http_enc_len = 100;
        ic.tx_len = 124;
        ic.tx_sent = 124;
        ic.tx_max_sent = 124;
        ic.tx_acked = 124;
        ic.fin_sent = true;
        ic.fin_acked = false;
        ic.peer_fin_rcvd = true;
        ic.state = TCP_FIN_WAIT_1;
        let fin_ack_seg = TcpSegment {
            src_port: 51007,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(125),
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let (r_ic, _, _, _) = ic.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            27,
            &fin_ack_seg,
            &mut tx,
        );
        assert!(r_ic.is_none());
        assert_eq!(ic.state, TCP_CLOSED);
    });
}

#[test]
fn test_cycle_age_slowloris_and_fair_share_eviction() {
    run_big_stack(|| {
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let peer_ip = [203, 0, 113, 10];
        let other_ip = [203, 0, 113, 20];

        // 1a. APP_DATA partial request drip: idle_ticks stays < 6, but cycle_age_ticks closes slot at MAX_CYCLE_AGE_TICKS.
        let mut req_conn = TlsTcpConn::new();
        req_conn.accept_syn_cookie(&peer_mac, &peer_ip, 52000, 443, 1000, 2000);
        req_conn.tls_stage = TLS_STAGE_APP_DATA;
        req_conn.http_req_len = 5;
        for t in 0..MAX_CYCLE_AGE_TICKS {
            // Simulate attacker resetting idle_ticks via 1-byte drips every tick.
            req_conn.idle_ticks = 0;
            assert_eq!(req_conn.state, TCP_ESTABLISHED, "closed early at tick {t}");
            req_conn.tick_idle();
        }
        assert_eq!(
            req_conn.state, TCP_CLOSED,
            "partial APP_DATA request must be evicted at MAX_CYCLE_AGE_TICKS"
        );

        // 1b. Response-drain zero-window probe loop: idle_ticks reset every tick still evicts at MAX_CYCLE_AGE_TICKS.
        let mut resp_conn = TlsTcpConn::new();
        resp_conn.accept_syn_cookie(&peer_mac, &peer_ip, 52001, 443, 1000, 2000);
        resp_conn.tls_stage = TLS_STAGE_APP_DATA;
        resp_conn.resp_ready = true;
        resp_conn.resp_keep_alive = true;
        resp_conn.http_enc_len = 2440;
        resp_conn.tx_len = 2440;
        resp_conn.tx_sent = 1220;
        resp_conn.tx_max_sent = 1220;
        for t in 0..MAX_CYCLE_AGE_TICKS {
            resp_conn.idle_ticks = 0;
            assert_eq!(resp_conn.state, TCP_ESTABLISHED, "closed early at tick {t}");
            resp_conn.tick_idle();
        }
        assert_eq!(
            resp_conn.state, TCP_CLOSED,
            "stalled response-drain must be evicted at MAX_CYCLE_AGE_TICKS"
        );

        // 1c. Fair-share eviction when all 128 slots are actively busy.
        let mut state = NetState::new(my_mac, 0x1122_3344);
        for i in 0..TLS_POOL_SIZE {
            state.tls[i].state = TCP_ESTABLISHED;
            state.tls[i].tls_stage = TLS_STAGE_APP_DATA;
            state.tls[i].resp_ready = true;
            state.tls[i].resp_keep_alive = true;
            state.tls[i].http_enc_len = 1220;
            state.tls[i].tx_len = 1220;
            state.tls[i].idle_ticks = 1;
            state.tls[i].cycle_age_ticks = 5;
            state.tls[i].peer_ip = if i < 40 {
                peer_ip
            } else {
                [198, 51, 100, i as u8]
            };
        }
        state.tls[17].cycle_age_ticks = 25;
        state.rebuild_conn_meta();
        // New unrelated IP evicts heavy IP (`peer_ip`, 40 > 32)'s oldest slot (17).
        assert_eq!(state.find_allocatable_tls_slot_for_ip(&other_ip), Some(17));
        // Heavy IP itself (>= 16 active slots) also evicts its own oldest slot (17).
        assert_eq!(state.find_allocatable_tls_slot_for_ip(&peer_ip), Some(17));

        // 128 distinct IPs each holding 1 active slot -> no fair-share eviction.
        for i in 0..TLS_POOL_SIZE {
            state.tls[i].peer_ip = [198, 51, 100, i as u8];
        }
        state.rebuild_conn_meta();
        assert_eq!(state.find_allocatable_tls_slot_for_ip(&other_ip), None);
    });
}

#[test]
fn test_go_back_n_snd_max_accepts_cumulative_ack_after_rewind() {
    run_big_stack(|| {
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let my_ip = [10, 0, 2, 15];
        let peer_ip = [10, 0, 2, 100];
        let body = [b'Z'; 8192];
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
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        let mut conn = TlsTcpConn::new();
        conn.accept_syn_cookie(&peer_mac, &peer_ip, 53000, 443, 1000, 2000);
        conn.peer_mss = TCP_MSS as u16;
        conn.tls_stage = TLS_STAGE_APP_DATA;
        conn.hs_len = 4880;
        conn.tx_len = 4880;
        conn.peer_wnd = 8192;

        // Send 3 MSS chunks (3660 B). tx_sent == tx_max_sent == 3660.
        for ip_id in 1..=3 {
            assert!(
                conn.poll_tx(&content, &my_mac, &my_ip, ip_id, &mut tx)
                    .is_some()
            );
        }
        assert_eq!(conn.tx_sent, 3660);
        assert_eq!(conn.tx_max_sent, 3660);

        // Retransmit rewinds tx_sent to tx_acked (0), emits 1 MSS (1220 B), while preserving tx_max_sent = 3660.
        assert!(
            conn.emit_retransmit(&content, &my_mac, &my_ip, 4, &mut tx)
                .is_some()
        );
        assert_eq!(conn.tx_sent, 1220);
        assert_eq!(conn.tx_max_sent, 3660);

        // Premature ACK above SND.MAX (3661 > 3660) MUST be rejected.
        let future_ack = TcpSegment {
            src_port: 53000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(3661),
            flags: TCP_ACK,
            window: 4096,
            payload: &[],
        };
        let (rf, _, _, _) = conn.handle_segment(
            &content,
            &tls_cfg,
            0,
            &peer_mac,
            &my_mac,
            &my_ip,
            5,
            &future_ack,
            &mut tx,
        );
        assert!(rf.is_none());
        assert_eq!(conn.tx_acked, 0);
        assert_eq!(conn.tx_sent, 1220);
        assert_eq!(conn.peer_wnd, 8192);

        // Cumulative ACK for 3000 B (> rewound tx_sent=1220, <= tx_max_sent=3660) MUST be accepted,
        // advancing tx_acked and tx_sent to 3000 and updating peer_wnd.
        let cum_ack = TcpSegment {
            src_port: 53000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(3000),
            flags: TCP_ACK,
            window: 4096,
            payload: &[],
        };
        let (rc, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 6, &cum_ack, &mut tx,
        );
        let next_len = rc.expect("next chunk after cumulative ACK");
        let next_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..next_len]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(next_seg.seq, 1001u32.wrapping_add(3000));
        assert_eq!(next_seg.payload.len(), 1220);
        assert_eq!(conn.tx_acked, 3000);
        assert_eq!(conn.tx_sent, 4220);
        assert_eq!(conn.tx_max_sent, 4220);
        assert_eq!(conn.peer_wnd, 4096);
    });
}

#[test]
fn test_closed_rst_suppresses_non_unicast_ipv4_and_multicast_mac() {
    let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
    let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
    let mcast_mac = [0x01, 0x00, 0x5e, 0x00, 0x00, 0x01];
    let my_ip = [10, 0, 2, 15];
    let mut tx = [0u8; MIN_TX_BUF_LEN];
    let seg = TcpSegment {
        src_port: 40000,
        dst_port: 443,
        seq: 123,
        ack: 0,
        flags: TCP_SYN,
        window: 65535,
        payload: &[],
    };
    assert_eq!(
        write_closed_rst_reply(
            &mut tx,
            &my_mac,
            &peer_mac,
            &my_mac,
            &my_ip,
            &[224, 0, 0, 1],
            1,
            &seg
        ),
        None
    );
    assert_eq!(
        write_closed_rst_reply(
            &mut tx,
            &my_mac,
            &peer_mac,
            &my_mac,
            &my_ip,
            &[240, 0, 0, 1],
            2,
            &seg
        ),
        None
    );
    assert_eq!(
        write_closed_rst_reply(
            &mut tx,
            &my_mac,
            &mcast_mac,
            &my_mac,
            &my_ip,
            &[10, 0, 2, 100],
            3,
            &seg
        ),
        None
    );
}
