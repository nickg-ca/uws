use super::std;
use uws_content_format::{Content, EncodeEntry, encode};
use uws_http::{parse_request_ranges, plan_cached_response_from_ranges_preauth_into};
use uws_tls::Tls13ResumableSessionKeys;
use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;

use super::run_big_stack;
use crate::*;

const MY_MAC: [u8; 6] = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
const PEER_MAC: [u8; 6] = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
const MY_IP4: [u8; 4] = [10, 0, 0, 1];
const PEER_IP4: [u8; 4] = [10, 0, 0, 2];
const MY_IP6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER_IP6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];

fn build_v4_tcp_with_opts(
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    opts: &[u8],
) -> (std::vec::Vec<u8>, usize) {
    let padded_opts = (opts.len() + 3) & !3;
    let tcp_hdr_len = TCP_MIN_HDR_LEN + padded_opts;
    let total = ETH_HDR_LEN + IPV4_HDR_LEN + tcp_hdr_len;
    let mut f = std::vec![0u8; total];
    write_eth_header(&mut f, &MY_MAC, &PEER_MAC, ETHERTYPE_IPV4);
    write_ipv4_header(
        &mut f,
        ETH_HDR_LEN,
        IPV4_PROTO_TCP,
        &PEER_IP4,
        &MY_IP4,
        1,
        tcp_hdr_len,
    );
    let t = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(&mut f, t, src_port);
    write_u16_be(&mut f, t + 2, dst_port);
    write_u32_be(&mut f, t + 4, seq);
    write_u32_be(&mut f, t + 8, ack);
    f[t + 12] = ((tcp_hdr_len / 4) as u8) << 4;
    f[t + 13] = flags;
    write_u16_be(&mut f, t + 14, window);
    f[t + 20..t + 20 + opts.len()].copy_from_slice(opts);
    let csum = tcp_ipv4_checksum(&PEER_IP4, &MY_IP4, &f[t..total]);
    write_u16_be(&mut f, t + 16, csum);
    (f, total)
}

fn build_v6_tcp_with_opts(
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    opts: &[u8],
) -> (std::vec::Vec<u8>, usize) {
    let padded_opts = (opts.len() + 3) & !3;
    let tcp_hdr_len = TCP_MIN_HDR_LEN + padded_opts;
    let total = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_hdr_len;
    let mut f = std::vec![0u8; total];
    write_eth_header(&mut f, &MY_MAC, &PEER_MAC, ETHERTYPE_IPV6);
    write_ipv6_header(
        &mut f,
        ETH_HDR_LEN,
        IPV4_PROTO_TCP,
        64,
        &PEER_IP6,
        &MY_IP6,
        tcp_hdr_len,
    );
    let t = ETH_HDR_LEN + IPV6_HDR_LEN;
    write_u16_be(&mut f, t, src_port);
    write_u16_be(&mut f, t + 2, dst_port);
    write_u32_be(&mut f, t + 4, seq);
    write_u32_be(&mut f, t + 8, ack);
    f[t + 12] = ((tcp_hdr_len / 4) as u8) << 4;
    f[t + 13] = flags;
    write_u16_be(&mut f, t + 14, window);
    f[t + 20..t + 20 + opts.len()].copy_from_slice(opts);
    let csum = tcp_ipv6_checksum(&PEER_IP6, &MY_IP6, &f[t..total]);
    write_u16_be(&mut f, t + 16, csum);
    (f, total)
}

fn make_test_content(body_len: usize) -> std::vec::Vec<u8> {
    let body = std::vec![b'W'; body_len];
    let entries = [EncodeEntry {
        path: b"/big.bin",
        headers: b"Content-Type: application/octet-stream\r\n",
        identity: &body,
        gzip: None,
        br: None,
    }];
    encode(&entries).unwrap()
}

fn make_bound_state() -> NetState {
    let mut s = NetState::new(MY_MAC, 0x1122_3344);
    s.phase = PHASE_BOUND;
    s.ip = MY_IP4;
    s.router = PEER_IP4;
    s.router_mac = PEER_MAC;
    s.router_mac_known = true;
    s.allow_plaintext_http = true;
    s.ipv6.addr = MY_IP6;
    s.ipv6.addr_valid = true;
    s.ipv6.router_known = true;
    s.ipv6.router_mac = PEER_MAC;
    s.ipv6.prefix_len = 128;
    s.set_isn_secret([0xa5u8; 32]);
    s.set_syn_cookie_epoch(100);
    s.set_tx_offload_flags(TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6);
    s
}

#[test]
fn parse_syn_options_and_data6_roundtrip_and_clamping() {
    // 1. Bare 20-byte header: default MSS 1220, WScale None.
    let bare = [0u8; 20];
    let mut b = bare;
    b[12] = 0x50;
    assert_eq!(TcpSegment::parse_syn_options(&b, false), (1220, None));
    assert_eq!(TcpSegment::parse_syn_options(&b, true), (1220, None));

    // 2. MSS 1460 + NOP + WScale 7 on IPv4 and IPv6.
    let (f4, _) = build_v4_tcp_with_opts(
        40000,
        443,
        10,
        0,
        TCP_SYN,
        65160,
        &[2, 4, 0x05, 0xb4, 1, 3, 3, 7],
    );
    let tcp4 = &f4[ETH_HDR_LEN + IPV4_HDR_LEN..];
    assert_eq!(TcpSegment::parse_syn_options(tcp4, false), (1420, Some(7)));
    assert_eq!(TcpSegment::parse_syn_options(tcp4, true), (1220, Some(7)));

    // 3. RFC 7323 §2.3: WScale > 14 MUST clamp to 14.
    let (f_hi, _) = build_v4_tcp_with_opts(
        40001,
        443,
        10,
        0,
        TCP_SYN,
        65535,
        &[2, 4, 0x05, 0x50, 1, 3, 3, 25], // MSS 1360, WScale 25 -> 14
    );
    let tcp_hi = &f_hi[ETH_HDR_LEN + IPV4_HDR_LEN..];
    assert_eq!(
        TcpSegment::parse_syn_options(tcp_hi, false),
        (1360, Some(14))
    );

    // 4. Truncated / malformed options fail safely without panicking.
    let mut bad = [0u8; 28];
    bad[12] = 0x70;
    bad[20] = 3;
    bad[21] = 2; // invalid len for WScale (must be 3)
    bad[22] = 2;
    bad[23] = 0; // invalid opt_len < 2 -> stops safely
    assert_eq!(TcpSegment::parse_syn_options(&bad, false), (1220, None));

    // 5. data6 floor-match into [536, 1220, 1360, 1420] + None sentinel 15.
    assert_eq!(
        decode_syn_cookie_data6(encode_syn_cookie_data6(400, None, false), false),
        (0, false, 536)
    );
    assert_eq!(
        decode_syn_cookie_data6(encode_syn_cookie_data6(1000, Some(0), false), false),
        (0, true, 536)
    );
    assert_eq!(
        decode_syn_cookie_data6(encode_syn_cookie_data6(1220, Some(6), false), false),
        (6, true, 1220)
    );
    assert_eq!(
        decode_syn_cookie_data6(encode_syn_cookie_data6(1399, Some(8), false), false),
        (8, true, 1360)
    );
    assert_eq!(
        decode_syn_cookie_data6(encode_syn_cookie_data6(1460, Some(20), false), false),
        (14, true, 1420)
    );
    // IPv6 MUST clamp even a crafted mss2=3 (1420) down to TCP_MSS (1220).
    let d6_1420 = encode_syn_cookie_data6(1420, Some(7), false);
    assert_eq!(decode_syn_cookie_data6(d6_1420, true), (7, true, 1220));
}

#[test]
fn syn_cookie_data6_authentication_v4_and_v6() {
    let secret = [0x5au8; 32];
    for d6 in [
        encode_syn_cookie_data6(1420, Some(7), false),
        encode_syn_cookie_data6(1360, Some(14), false),
        encode_syn_cookie_data6(536, None, false),
    ] {
        let c4 = compute_syn_cookie(
            &secret,
            &PEER_IP4,
            51234,
            &MY_IP4,
            443,
            0x1234_5678,
            100,
            d6,
        );
        assert_eq!((c4 & 0x3f) as u8, d6);
        assert!(verify_syn_cookie(
            &secret,
            &PEER_IP4,
            51234,
            &MY_IP4,
            443,
            0x1234_5678,
            c4,
            100
        ));
        assert!(verify_syn_cookie(
            &secret,
            &PEER_IP4,
            51234,
            &MY_IP4,
            443,
            0x1234_5678,
            c4,
            101
        ));
        assert!(!verify_syn_cookie(
            &secret,
            &PEER_IP4,
            51234,
            &MY_IP4,
            443,
            0x1234_5678,
            c4,
            102
        ));
        // Every single bit flip in `data6` or `tag26` must fail verification.
        for bit in 0..32u32 {
            assert!(
                !verify_syn_cookie(
                    &secret,
                    &PEER_IP4,
                    51234,
                    &MY_IP4,
                    443,
                    0x1234_5678,
                    c4 ^ (1u32 << bit),
                    100
                ),
                "IPv4 flipped bit {bit} accepted"
            );
        }
        // Wrong 4-tuple rejected.
        assert!(!verify_syn_cookie(
            &secret,
            &PEER_IP4,
            51235,
            &MY_IP4,
            443,
            0x1234_5678,
            c4,
            100
        ));

        let c6 = compute_syn_cookie_v6(
            &secret,
            &PEER_IP6,
            51234,
            &MY_IP6,
            443,
            0x8765_4321,
            100,
            d6,
        );
        assert_eq!((c6 & 0x3f) as u8, d6);
        assert!(verify_syn_cookie_v6(
            &secret,
            &PEER_IP6,
            51234,
            &MY_IP6,
            443,
            0x8765_4321,
            c6,
            100
        ));
        assert!(verify_syn_cookie_v6(
            &secret,
            &PEER_IP6,
            51234,
            &MY_IP6,
            443,
            0x8765_4321,
            c6,
            101
        ));
        assert!(!verify_syn_cookie_v6(
            &secret,
            &PEER_IP6,
            51234,
            &MY_IP6,
            443,
            0x8765_4321,
            c6,
            102
        ));
        for bit in 0..32u32 {
            assert!(
                !verify_syn_cookie_v6(
                    &secret,
                    &PEER_IP6,
                    51234,
                    &MY_IP6,
                    443,
                    0x8765_4321,
                    c6 ^ (1u32 << bit),
                    100
                ),
                "IPv6 flipped bit {bit} accepted"
            );
        }
    }
}

#[test]
fn wscale_syn_ack_negotiation_omission_clamp_and_http80_unscaled() {
    run_big_stack(|| {
        let blob = make_test_content(1024);
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32]);
        let mut state = make_bound_state();
        let mut tx = [0u8; MAX_TX_FRAME_LEN];

        // 1. IPv4 SYN with WScale=7 -> 8-byte aligned SYN-ACK opts [2,4,5,140,1,3,3,0].
        let (syn4, l4) = build_v4_tcp_with_opts(
            50001,
            443,
            1000,
            0,
            TCP_SYN,
            65160,
            &[2, 4, 0x05, 0x8c, 1, 3, 3, 7], // MSS 1420, WScale 7
        );
        let sa_len = state
            .handle_frame_https(&content, &tls_cfg, &syn4[..l4], &mut tx)
            .expect("v4 SYN-ACK");
        assert!(tcp_ipv4_checksum_valid(
            &MY_IP4,
            &PEER_IP4,
            &tx[ETH_HDR_LEN + IPV4_HDR_LEN..sa_len]
        ));
        let t_off = ETH_HDR_LEN + IPV4_HDR_LEN;
        assert_eq!(tx[t_off + 12], 0x70); // 28-byte TCP header
        assert_eq!(
            &tx[t_off + 20..t_off + 28],
            &[0x02, 0x04, 0x05, 0x8c, 0x01, 0x03, 0x03, 0x00]
        );
        assert_eq!(read_u16_be(&tx, t_off + 14), TCP_ADV_WND);
        let cookie4 = read_u32_be(&tx, t_off + 4);
        assert_eq!(
            decode_syn_cookie_data6((cookie4 & 0x3f) as u8, false),
            (7, true, 1420)
        );

        // Tampered data6 bit in 3rd-handshake ACK MUST be rejected (no slot allocated, RST reply).
        let (bad_ack, bal) =
            build_v4_tcp_with_opts(50001, 443, 1001, (cookie4 ^ 0x04) + 1, TCP_ACK, 509, &[]);
        let _ = state.handle_frame_https(&content, &tls_cfg, &bad_ack[..bal], &mut tx);
        assert!(
            state
                .find_matching_tls_slot(&PEER_IP4, 50001, 443)
                .is_none()
        );

        // Valid 3rd-handshake ACK installs peer_wscale=7, peer_mss=1420, cwnd=16260, ssthresh=260160.
        let (ack4, a4l) = build_v4_tcp_with_opts(50001, 443, 1001, cookie4 + 1, TCP_ACK, 509, &[]);
        let _ = state.handle_frame_https(&content, &tls_cfg, &ack4[..a4l], &mut tx);
        let slot = state
            .find_matching_tls_slot(&PEER_IP4, 50001, 443)
            .expect("v4 slot");
        assert_eq!(state.tls[slot].peer_wscale, 7);
        assert_eq!(state.tls[slot].peer_mss, 1420);
        assert_eq!(state.tls[slot].peer_wnd, 509);
        assert_eq!(state.tls[slot].cwnd, TCP_INIT_CWND);
        assert_eq!(state.tls[slot].ssthresh, TCP_SEND_WND as u32);
        assert_eq!(state.tls[slot].cwnd_cnt, 0);
        // 509 << 7 = 65,152 B; clamped by initial cwnd (16,260 B).
        assert_eq!(state.tls[slot].effective_send_wnd(), 16_260);
        state.tls[slot].cwnd = TCP_SEND_WND as u32;
        assert_eq!(state.tls[slot].effective_send_wnd(), 509 << 7);

        // 2. IPv4 SYN omitting WScale -> 4-byte SYN-ACK opts only (strict RFC 7323 §2.2), peer_wscale=0.
        let (syn_no, lno) = build_v4_tcp_with_opts(
            50002,
            443,
            2000,
            0,
            TCP_SYN,
            64240,
            &[2, 4, 0x05, 0x50], // MSS 1360, no WScale
        );
        let sa_no = state
            .handle_frame_https(&content, &tls_cfg, &syn_no[..lno], &mut tx)
            .expect("v4 no-wscale SYN-ACK");
        assert_eq!(sa_no, ETH_HDR_LEN + IPV4_HDR_LEN + 24);
        assert_eq!(tx[t_off + 12], 0x60);
        assert_eq!(&tx[t_off + 20..t_off + 24], &[0x02, 0x04, 0x05, 0x8c]);
        let cookie_no = read_u32_be(&tx, t_off + 4);
        let (ack_no, anl) =
            build_v4_tcp_with_opts(50002, 443, 2001, cookie_no + 1, TCP_ACK, 64240, &[]);
        let _ = state.handle_frame_https(&content, &tls_cfg, &ack_no[..anl], &mut tx);
        let slot_no = state
            .find_matching_tls_slot(&PEER_IP4, 50002, 443)
            .expect("v4 no-wscale slot");
        assert_eq!(state.tls[slot_no].peer_wscale, 0);
        assert_eq!(state.tls[slot_no].peer_mss, 1360);

        // 3. IPv4 SYN with WScale=20 -> clamped to 14.
        let (syn_cl, lcl) = build_v4_tcp_with_opts(
            50003,
            443,
            3000,
            0,
            TCP_SYN,
            65535,
            &[2, 4, 0x05, 0x8c, 1, 3, 3, 20],
        );
        let _ = state
            .handle_frame_https(&content, &tls_cfg, &syn_cl[..lcl], &mut tx)
            .expect("v4 clamped SYN-ACK");
        let cookie_cl = read_u32_be(&tx, t_off + 4);
        let (ack_cl, acl) =
            build_v4_tcp_with_opts(50003, 443, 3001, cookie_cl + 1, TCP_ACK, 15, &[]);
        let _ = state.handle_frame_https(&content, &tls_cfg, &ack_cl[..acl], &mut tx);
        let slot_cl = state
            .find_matching_tls_slot(&PEER_IP4, 50003, 443)
            .expect("v4 clamped slot");
        assert_eq!(state.tls[slot_cl].peer_wscale, 14);
        state.tls[slot_cl].cwnd = TCP_SEND_WND as u32;
        assert_eq!(state.tls[slot_cl].effective_send_wnd(), 15 << 14);
        state.tls[slot_cl].peer_wnd = 16; // 16 << 14 = 262,144 -> clamped to TCP_SEND_WND
        assert_eq!(state.tls[slot_cl].effective_send_wnd(), TCP_SEND_WND);

        // 4. IPv6 SYN with WScale=9 -> 8-byte aligned SYN-ACK opts [2,4,4,196,1,3,3,0].
        let (syn6, l6) = build_v6_tcp_with_opts(
            50004,
            443,
            4000,
            0,
            TCP_SYN,
            65535,
            &[2, 4, 0x05, 0x8c, 1, 3, 3, 9],
        );
        let sa6 = state
            .handle_frame_https(&content, &tls_cfg, &syn6[..l6], &mut tx)
            .expect("v6 SYN-ACK");
        let t6 = ETH_HDR_LEN + IPV6_HDR_LEN;
        assert!(tcp_ipv6_checksum_valid(&MY_IP6, &PEER_IP6, &tx[t6..sa6]));
        assert_eq!(tx[t6 + 12], 0x70);
        assert_eq!(
            &tx[t6 + 20..t6 + 28],
            &[0x02, 0x04, 0x04, 0xc4, 0x01, 0x03, 0x03, 0x00]
        );
        let cookie6 = read_u32_be(&tx, t6 + 4);
        let (ack6, a6l) = build_v6_tcp_with_opts(50004, 443, 4001, cookie6 + 1, TCP_ACK, 512, &[]);
        let _ = state.handle_frame_https(&content, &tls_cfg, &ack6[..a6l], &mut tx);
        let slot6 = state
            .find_matching_tls_slot_v6(&PEER_IP6, &MY_IP6, 50004, 443)
            .expect("v6 slot");
        assert_eq!(state.tls[slot6].peer_wscale, 9);
        assert_eq!(state.tls[slot6].peer_mss, 1220);

        // 5. Plaintext HTTP :80 SYN-ACK omits WScale (4-byte MSS only).
        let (syn80, l80) = build_v4_tcp_with_opts(
            50005,
            80,
            5000,
            0,
            TCP_SYN,
            65535,
            &[2, 4, 0x05, 0x8c, 1, 3, 3, 7],
        );
        let sa80 = state
            .handle_frame_https(&content, &tls_cfg, &syn80[..l80], &mut tx)
            .expect("http80 SYN-ACK");
        assert_eq!(sa80, ETH_HDR_LEN + IPV4_HDR_LEN + 24);
        assert_eq!(tx[t_off + 12], 0x60);
    });
}

#[test]
fn scaled_260k_window_burst_and_rfc5681_cwnd_lifecycle() {
    run_big_stack(|| {
        // 900 KiB response so > 650 KiB remains after Slow Start ramp to exercise full 16-record burst + loss recovery.
        let blob = make_test_content(900_000);
        let content = Content::parse(&blob).unwrap();
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x21u8; 48], [0x31u8; 32], [0x41u8; 32]);
        let mut state = make_bound_state();
        let mut tx = std::vec![0u8; MAX_TX_FRAME_LEN];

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
        let total_http = cached_resp.len();
        let full_recs = total_http / TLS_APP_RECORD_MAX_PT;
        let rem_pt = total_http % TLS_APP_RECORD_MAX_PT;
        let last_enc = if rem_pt > 0 { rem_pt + 22 } else { 0 };
        let http_enc = full_recs * TLS_APP_RECORD_MAX_ENC + last_enc;
        let s_base = 10_000u32;
        let c_seq = 20_000u32;

        {
            let c = &mut state.tls[0];
            c.accept_syn_cookie(&PEER_MAC, &PEER_IP4, 52000, 443, s_base - 1, c_seq);
            c.tls_stage = TLS_STAGE_APP_DATA;
            let mut s_keys = Tls13ResumableSessionKeys::zeroed();
            s_keys.s_ap_keys.key = [0x42u8; 32];
            s_keys.s_ap_keys.iv = [0x24u8; 12];
            s_keys.s_ap_keys.cipher_suite = TLS_CHACHA20_POLY1305_SHA256;
            c.keys
                .install_handshake_keys(&s_keys, TLS_CHACHA20_POLY1305_SHA256, 0, 0, false);
            c.resp_ready = true;
            c.resp_keep_alive = true;
            c.cached_resp = cached_resp;
            c.hs_len = 0;
            c.http_enc_len = http_enc;
            c.num_http_recs = full_recs + usize::from(rem_pt > 0);
            c.tx_len = http_enc;
            c.peer_wnd = 4096;
            c.peer_wscale = 7; // scaled window = 524,288 B (> 260,160 B TCP_SEND_WND)
        }
        state.rebuild_conn_meta();

        let send_ack = |st: &mut NetState, ack_val: u32, wnd: u16, tx_buf: &mut [u8]| -> usize {
            let (f, fl) = build_v4_tcp_with_opts(52000, 443, c_seq, ack_val, TCP_ACK, wnd, &[]);
            if let Some(n) = st.handle_frame_https(&content, &tls_cfg, &f[..fl], tx_buf) {
                let seg = TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx_buf[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap();
                seg.payload.len()
            } else {
                0
            }
        };
        let drain_tx = |st: &mut NetState, tx_buf: &mut [u8]| -> (usize, usize) {
            let mut bytes = 0usize;
            let mut recs = 0usize;
            while let Some(n) = st.poll_tcp_tx(&content, tx_buf) {
                let seg = TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx_buf[..n]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap();
                bytes += seg.payload.len();
                recs += 1;
            }
            (bytes, recs)
        };

        // 1. Slow Start IW = 1 record (16,260 B).
        let (b1, r1) = drain_tx(&mut state, &mut tx);
        assert_eq!((b1, r1), (TLS_APP_RECORD_MAX_ENC, 1));
        assert_eq!(state.tls[0].cwnd, 16_260);

        // ACK 16,260 -> Slow Start doubles cwnd to 32,520 -> 2 records emit.
        let mut acked = 16_260u32;
        let b2a = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        let (b2b, r2b) = drain_tx(&mut state, &mut tx);
        assert_eq!(state.tls[0].cwnd, 32_520);
        assert_eq!(b2a + b2b, 2 * TLS_APP_RECORD_MAX_ENC);
        assert_eq!(r2b, if b2a > 0 { 1 } else { 2 });

        // Drain Slow Start all the way to the 260,160 B (16 x 16,260 B) ceiling!
        acked += 32_520;
        let _ = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        let _ = drain_tx(&mut state, &mut tx);
        assert_eq!(state.tls[0].cwnd, 65_040);

        acked += 65_040;
        let _ = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        let _ = drain_tx(&mut state, &mut tx);
        assert_eq!(state.tls[0].cwnd, 130_080);

        // Full 16-record (260,160 B) burst capped at TCP_SEND_WND even though scaled peer_wnd = 524,288!
        acked += 130_080;
        let b_max_a = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        let (b_max_b, _) = drain_tx(&mut state, &mut tx);
        assert_eq!(state.tls[0].cwnd, TCP_SEND_WND as u32);
        assert_eq!(b_max_a + b_max_b, TCP_SEND_WND);
        assert_eq!(state.tx_pending_lo, 0);

        // 2. 3-dup-ACK fast retransmit halves ssthresh = in_flight / 2 = 130,080, cwnd = ssthresh, cwnd_cnt = 0.
        for _ in 0..3 {
            let _ = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        }
        assert_eq!(state.tls[0].ssthresh, 130_080);
        assert_eq!(state.tls[0].cwnd, 130_080);
        assert_eq!(state.tls[0].cwnd_cnt, 0);

        // 3. Congestion Avoidance (cwnd >= ssthresh): byte-counted cwnd_cnt increments by eff_mss (1420) per cwnd ACKed.
        let _ = drain_tx(&mut state, &mut tx);
        let step1 = 100_000u32;
        acked += step1;
        let _ = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        assert_eq!(state.tls[0].cwnd, 130_080);
        assert_eq!(state.tls[0].cwnd_cnt, step1);
        let step2 = 30_080u32; // sum == 130,080 == cwnd -> +1420 B
        acked += step2;
        let _ = send_ack(&mut state, s_base + acked, 4096, &mut tx);
        assert_eq!(state.tls[0].cwnd, 130_080 + 1420);
        assert_eq!(state.tls[0].cwnd_cnt, 0);

        // 4. RTO (emit_retransmit_ex): ssthresh = in_flight / 2, cwnd = min(16260, ssthresh), cwnd_cnt = 0.
        let in_flight = (state.tls[0].tx_max_sent as usize) - state.tls[0].tx_acked;
        let expected_ss = ((in_flight >> 1) as u32).clamp(2 * 1420, TCP_SEND_WND as u32);
        let mut meta = TxMeta::plain();
        let _ =
            state.tls[0].emit_retransmit_ex(&content, &MY_MAC, &MY_IP4, 77, &mut tx, 0, &mut meta);
        assert_eq!(state.tls[0].ssthresh, expected_ss);
        assert_eq!(state.tls[0].cwnd, expected_ss.min(TCP_INIT_CWND));
        assert_eq!(state.tls[0].cwnd_cnt, 0);

        // 5. Idle decay in tick_idle: when tx_sent == tx_acked and idle_ticks >= 2, halve down to 16,260.
        state.tls[0].tx_sent = state.tls[0].tx_acked;
        state.tls[0].cwnd = 100_000;
        state.tls[0].cwnd_cnt = 1234;
        state.tls[0].idle_ticks = 0;
        state.tls[0].tick_idle(); // idle_ticks = 1 -> no decay yet
        assert_eq!(state.tls[0].cwnd, 100_000);
        state.tls[0].tick_idle(); // idle_ticks = 2 -> 50,000
        assert_eq!(state.tls[0].cwnd, 50_000);
        assert_eq!(state.tls[0].cwnd_cnt, 0);
        state.tls[0].tick_idle(); // idle_ticks = 3 -> 25,000
        assert_eq!(state.tls[0].cwnd, 25_000);
        state.tls[0].tick_idle(); // idle_ticks = 4 -> floor 16,260
        assert_eq!(state.tls[0].cwnd, TCP_INIT_CWND);
        state.tls[0].tick_idle(); // stays at 16,260
        assert_eq!(state.tls[0].cwnd, TCP_INIT_CWND);

        // 6. Minimum peer MSS = 536 B clamps floor ssthresh/cwnd to 2 * 536 = 1,072 B.
        let mut small = TlsTcpConn::new();
        small.accept_syn_cookie(&PEER_MAC, &PEER_IP4, 53000, 443, 100, 200);
        small.peer_mss = 536;
        small.hs_len = 1500;
        small.tx_len = 1500;
        small.tx_sent = 1500;
        small.tx_max_sent = 1500;
        small.tx_acked = 0;
        let _ = small.emit_retransmit_ex(&content, &MY_MAC, &MY_IP4, 88, &mut tx, 0, &mut meta);
        assert_eq!(small.ssthresh, 1072);
        assert_eq!(small.cwnd, 1072);

        // RFC 5681 §4.1 / RFC 7661: idle decay must NOT inflate a post-loss cwnd < TCP_INIT_CWND.
        small.tx_sent = small.tx_acked;
        small.cwnd_cnt = 0;
        small.idle_ticks = 0;
        small.tick_idle();
        small.tick_idle();
        small.tick_idle();
        assert_eq!(small.cwnd, 1072);
        assert_eq!(small.ssthresh, 1072);
    });
}
