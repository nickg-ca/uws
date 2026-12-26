//! Post-ExitBootServices self-tests for embedded content, HTTP/1.1, TLS 1.3, and `UWSTLS02`.

use core::ptr::addr_of_mut;

use uws_content_format::Content;
use uws_gcp_codecs::{encode_tls_secret_bundle_v2, parse_tls_secret_bundle_v2};
use uws_net::{
    EthFrame, HTTPS_PORT, Ipv4Packet, MIN_TX_BUF_LEN, PHASE_BOUND, TCP_ACK, TCP_CLOSED, TCP_FIN,
    TCP_PSH, TCP_RST, TCP_SYN, TLS_POOL_SIZE, TcpSegment, TlsServerConfig, write_tcp_ipv4_frame,
};
use uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256;
use uws_tls::p384::{build_self_signed_p384_cert_der, p384_keygen_from_seed};
use uws_tls::x25519::x25519_basepoint;
use uws_tls::{
    TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE, TLS_EXT_KEY_SHARE,
    TLS_EXT_SIGNATURE_ALGORITHMS, TLS_EXT_SUPPORTED_VERSIONS, TLS_GROUP_X25519,
    TLS_HS_CLIENT_HELLO, TLS_SIG_ECDSA_SECP384R1_SHA384, check_record_complete,
    encode_tls13_cert_chain_entries,
};

use crate::println;
use crate::serial;
use crate::serve::{LIVE_NET, scrub_live_secrets};

pub(crate) fn self_test_content(content_bytes: &'static [u8]) -> Content<'static> {
    assert!(
        content_bytes.len() <= 0x0800_0000,
        "embedded content exceeds 128 MiB Verus bound"
    );
    let Some(content) = Content::parse(content_bytes) else {
        panic!("embedded content table is invalid");
    };
    println!(
        "uws: content table OK: ",
        content.len(),
        " entries, ",
        content_bytes.len(),
        " bytes"
    );
    for i in 0..content.len() {
        let e = content.entry(i);
        println!(
            "uws:   ",
            serial::PadRight(core::str::from_utf8(e.path).unwrap_or("<non-utf8>"), 40),
            " ",
            serial::PadLeft(e.identity.len(), 7),
            " B  gzip ",
            serial::PadLeft(e.gzip.map_or(0, <[u8]>::len), 7),
            "  br ",
            serial::PadLeft(e.br.map_or(0, <[u8]>::len), 7)
        );
    }
    if !content.is_empty() {
        let i = content
            .find(b"/index.html")
            .expect("/index.html missing from content table");
        let e = content.entry(i);
        assert!(
            e.identity.starts_with(b"<!doctype html>")
                || e.identity.starts_with(b"<!DOCTYPE html>"),
            "/index.html is not HTML"
        );
        assert!(content.find(b"/definitely-not-here").is_none());
        println!("uws: lookup /index.html -> entry ", i);
    }
    content
}

pub(crate) fn self_test_http_tcp(content: &Content<'static>) {
    let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
    let my_ip = [10, 0, 2, 15];
    let peer_ip = [10, 0, 2, 2];

    // SAFETY: single-threaded boot self-test prior to `run_network`; `LIVE_NET` is initialized
    // in place in `.bss` (zero stack copy) and scrubbed via `scrub_live_secrets()` before return.
    let net = unsafe { &mut *addr_of_mut!(LIVE_NET) };
    net.reset_in_place(my_mac, 0x0102_0304);
    net.phase = PHASE_BOUND;
    net.ip = my_ip;
    net.router = peer_ip;
    net.router_mac = peer_mac;
    net.router_mac_known = true;

    let mut rx = [0u8; MIN_TX_BUF_LEN];
    let mut tx = [0u8; MIN_TX_BUF_LEN];

    // 1. Handshake + GET /feed.xml (multi-segment 3710B response over TCP)
    let c_isn = 10_000u32;
    let syn_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        1,
        50000,
        80,
        c_isn,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let r_sa = net
        .handle_frame_http(content, &rx[..syn_len], &mut tx)
        .expect("HTTP self-test: missing SYN|ACK");
    let syn_ack = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_sa]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let s_isn = syn_ack.seq;

    let (test_path, req_bytes): (&str, &[u8]) = if content.find(b"/feed.xml").is_some() {
        (
            "/feed.xml",
            b"GET /feed.xml HTTP/1.1\r\nHost: example.com\r\n\r\n",
        )
    } else {
        ("/", b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n")
    };
    let req_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        2,
        50000,
        80,
        c_isn + 1,
        s_isn.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        req_bytes,
    );
    let mut total_payload = 0usize;
    let mut segments = 0usize;
    let r1 = net
        .handle_frame_http(content, &rx[..req_len], &mut tx)
        .expect("HTTP self-test: missing HTTP segment 1");
    let seg1 = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r1]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    assert!(seg1.payload.starts_with(b"HTTP/1.1 200 OK\r\n"));
    total_payload += seg1.payload.len();
    segments += 1;

    while let Some(rn) = net.poll_tcp_tx(content, &mut tx) {
        let seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        total_payload += seg.payload.len();
        segments += 1;
    }
    assert!(segments >= 3, "expected multi-segment TCP response");
    assert!(net.last_http_status == 200);
    println!(
        "uws: HTTP/1.1 + TCP self-test OK (",
        test_path, " -> ", total_payload, " bytes across ", segments, " TCP segments)"
    );

    // 2. TLS 1.3 + HTTPS on port 443 self-test
    let tls_cfg = TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32]);
    let c_tls_isn = 20_000u32;
    let syn443_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        10,
        50443,
        HTTPS_PORT,
        c_tls_isn,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let r_sa443 = net
        .handle_frame_https(content, &tls_cfg, &rx[..syn443_len], &mut tx)
        .expect("HTTPS self-test: missing SYN|ACK on 443");
    assert!(
        net.tls[0].state == uws_net::TCP_CLOSED,
        "stateless SYN cookie must not allocate a TLS slot on SYN"
    );
    let syn_ack443 = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_sa443]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let s_tls_isn = syn_ack443.seq;

    let client_x25519_priv = [0x11u8; 32];
    let client_x25519_pub = x25519_basepoint(&client_x25519_priv);
    let mut ch_rec = [0u8; 109];
    ch_rec[0] = TLS_CONTENT_HANDSHAKE;
    ch_rec[1] = 0x03;
    ch_rec[2] = 0x01;
    ch_rec[3] = 0x00;
    ch_rec[4] = 104;
    ch_rec[5] = TLS_HS_CLIENT_HELLO;
    ch_rec[6] = 0x00;
    ch_rec[7] = 0x00;
    ch_rec[8] = 100;
    ch_rec[9] = 0x03;
    ch_rec[10] = 0x03;
    ch_rec[11..43].fill(0xaa);
    ch_rec[43] = 0;
    ch_rec[44] = 0x00;
    ch_rec[45] = 0x02;
    ch_rec[46] = (TLS_CHACHA20_POLY1305_SHA256 >> 8) as u8;
    ch_rec[47] = (TLS_CHACHA20_POLY1305_SHA256 & 0xff) as u8;
    ch_rec[48] = 1;
    ch_rec[49] = 0;
    ch_rec[50] = 0x00;
    ch_rec[51] = 57;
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
    ch_rec[101] = (TLS_EXT_SIGNATURE_ALGORITHMS >> 8) as u8;
    ch_rec[102] = (TLS_EXT_SIGNATURE_ALGORITHMS & 0xff) as u8;
    ch_rec[103] = 0x00;
    ch_rec[104] = 0x04;
    ch_rec[105] = 0x00;
    ch_rec[106] = 0x02;
    ch_rec[107] = (TLS_SIG_ECDSA_SECP384R1_SHA384 >> 8) as u8;
    ch_rec[108] = (TLS_SIG_ECDSA_SECP384R1_SHA384 & 0xff) as u8;

    let ch_seg_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        11,
        50443,
        HTTPS_PORT,
        c_tls_isn + 1,
        s_tls_isn.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &ch_rec,
    );
    let r_sh = net
        .handle_frame_https(content, &tls_cfg, &rx[..ch_seg_len], &mut tx)
        .expect("HTTPS self-test: missing ServerHello flight");
    let sh_seg = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_sh]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let hs_flight_len = sh_seg.payload.len();
    assert!(hs_flight_len > 400);

    // Build client Finished + encrypted GET / HTTP/1.1 request in one segment
    let keys = net.tls[0].keys;
    let mut c_flight = [0u8; 256];
    let fin_rec_n = keys.seal_client_finished_for_selftest(&mut c_flight);
    let app_req = b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: br\r\n\r\n";
    let app_rec_n = keys.seal_client_app_for_selftest(0, app_req, &mut c_flight[fin_rec_n..]);
    let c_flight_total = fin_rec_n + app_rec_n;

    let app_seg_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        12,
        50443,
        HTTPS_PORT,
        c_tls_isn + 1 + (ch_rec.len() as u32),
        s_tls_isn.wrapping_add(1 + (hs_flight_len as u32)),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &c_flight[..c_flight_total],
    );
    let r_https = net
        .handle_frame_https(content, &tls_cfg, &rx[..app_seg_len], &mut tx)
        .expect("HTTPS self-test: missing encrypted HTTPS response");
    let https_seg = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_https]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let mut resp1_wire_len = https_seg.payload.len();
    let resp1_num_recs = net.tls[0].num_http_recs as u64;
    let rec0_len = check_record_complete(https_seg.payload).expect("complete TLS record");
    let mut dec_http = [0u8; 2048];
    let (ctype, dlen) = keys
        .open_server_app_for_selftest(0, &https_seg.payload[..rec0_len], &mut dec_http)
        .expect("decrypt server HTTPS response");
    assert!(ctype == TLS_CONTENT_APPLICATION_DATA);
    assert!(dec_http[..dlen].starts_with(b"HTTP/1.1 200 OK\r\n"));
    assert!(net.https_requests_served == 1);
    assert!(net.last_https_status == 200);

    loop {
        while let Some(rn) = net.poll_tcp_tx(content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            resp1_wire_len += seg.payload.len();
        }
        if net.tls[0].tx_sent >= net.tls[0].tx_len {
            break;
        }
        let ack_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            12,
            50443,
            HTTPS_PORT,
            c_tls_isn + 1 + (ch_rec.len() as u32) + (c_flight_total as u32),
            s_tls_isn.wrapping_add(1 + (hs_flight_len as u32) + (resp1_wire_len as u32)),
            TCP_ACK,
            65535,
            false,
            &[],
        );
        if let Some(rn) = net.handle_frame_https(content, &tls_cfg, &rx[..ack_len], &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            resp1_wire_len += seg.payload.len();
        }
    }

    // 2a. Verify HTTP/1.1 keep-alive reuse over the same TLS 1.3 connection (`tls[0]`)
    let ka_req = b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n";
    let ka_rec_n = keys.seal_client_app_for_selftest(1, ka_req, &mut c_flight);
    let ka_seg_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        13,
        50443,
        HTTPS_PORT,
        c_tls_isn + 1 + (ch_rec.len() as u32) + (c_flight_total as u32),
        s_tls_isn.wrapping_add(1 + (hs_flight_len as u32) + (resp1_wire_len as u32)),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &c_flight[..ka_rec_n],
    );
    let r_ka = net
        .handle_frame_https(content, &tls_cfg, &rx[..ka_seg_len], &mut tx)
        .expect("HTTPS self-test: missing keep-alive HTTPS response #2");
    let ka_seg = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_ka]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let ka_rec0_len = check_record_complete(ka_seg.payload).expect("complete keep-alive record");
    let (ka_ctype, ka_dlen) = keys
        .open_server_app_for_selftest(
            resp1_num_recs,
            &ka_seg.payload[..ka_rec0_len],
            &mut dec_http,
        )
        .expect("decrypt keep-alive HTTPS response #2");
    assert!(ka_ctype == TLS_CONTENT_APPLICATION_DATA);
    assert!(dec_http[..ka_dlen].starts_with(b"HTTP/1.1 200 OK\r\n"));
    assert!(net.https_requests_served == 2);
    println!(
        "uws: TLS 1.3 + HTTPS keep-alive self-test OK (2 requests on 1 handshake; ",
        dlen, " B + ", ka_dlen, " B)"
    );

    // 2b. Verify X-Origin-Verify enforcement (403 on missing header, 200 on matching 64B header)
    // and plaintext port :80 disabling (`RST` on SYN when `allow_plaintext_http == false`).
    let test_tok = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let auth_cfg = tls_cfg.with_origin_verify_token(Some(test_tok));
    let syn443_2 = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        20,
        50444,
        HTTPS_PORT,
        30_000,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let r_sa2 = net
        .handle_frame_https(content, &auth_cfg, &rx[..syn443_2], &mut tx)
        .expect("origin-verify self-test: missing SYN|ACK on slot tls[1]");
    let s_isn2 = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_sa2]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .seq;
    let ch2 = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        21,
        50444,
        HTTPS_PORT,
        30_001,
        s_isn2.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &ch_rec,
    );
    let r_sh2 = net
        .handle_frame_https(content, &auth_cfg, &rx[..ch2], &mut tx)
        .expect("origin-verify self-test: missing ServerHello on slot tls[1]");
    let hs2_len = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_sh2]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .payload
    .len();
    let keys2 = net.tls[1].keys;
    let n_fin2 = keys2.seal_client_finished_for_selftest(&mut c_flight);
    let n_req2 = keys2.seal_client_app_for_selftest(0, app_req, &mut c_flight[n_fin2..]);
    let app2 = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        22,
        50444,
        HTTPS_PORT,
        30_001 + (ch_rec.len() as u32),
        s_isn2.wrapping_add(1 + (hs2_len as u32)),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &c_flight[..n_fin2 + n_req2],
    );
    let r_403 = net
        .handle_frame_https(content, &auth_cfg, &rx[..app2], &mut tx)
        .expect("origin-verify self-test: missing 403 response");
    let seg_403 = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_403]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let rec_403_len = check_record_complete(seg_403.payload).expect("complete 403 TLS record");
    let (_, dlen_403) = keys2
        .open_server_app_for_selftest(0, &seg_403.payload[..rec_403_len], &mut dec_http)
        .expect("decrypt 403 HTTPS response");
    assert!(dec_http[..dlen_403].starts_with(b"HTTP/1.1 403 Forbidden\r\n"));
    assert!(net.last_https_status == 403);

    net.set_allow_plaintext_http(false);
    let syn80_disabled = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        23,
        50081,
        80,
        40_000,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    assert!(
        net.handle_frame_https(content, &auth_cfg, &rx[..syn80_disabled], &mut tx)
            .is_none(),
        "disabled port 80 must silently drop inbound SYN"
    );

    // 2c. P1.5 regression check: unknown :443 PSH|ACK -> RST, unknown RST -> None,
    // and expired idle keep-alive slot -> encrypted close_notify + FIN.
    net.zeroize_secrets();
    let stale_443 = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        24,
        50449,
        HTTPS_PORT,
        70_000,
        0x1122_3344,
        TCP_PSH | TCP_ACK,
        65535,
        false,
        app_req,
    );
    let r_stale = net
        .handle_frame_https(content, &tls_cfg, &rx[..stale_443], &mut tx)
        .expect("unknown :443 PSH|ACK must emit RST");
    let seg_stale = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_stale]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    assert!(seg_stale.flags == TCP_RST);
    assert!(seg_stale.seq == 0x1122_3344);
    assert!(seg_stale.ack == 0);

    let unknown_rst = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        25,
        50449,
        HTTPS_PORT,
        70_000,
        0,
        TCP_RST,
        0,
        false,
        &[],
    );
    assert!(
        net.handle_frame_https(content, &tls_cfg, &rx[..unknown_rst], &mut tx)
            .is_none()
    );

    let syn_ka = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        26,
        50445,
        HTTPS_PORT,
        80_000,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let sa_ka = net
        .handle_frame_https(content, &tls_cfg, &rx[..syn_ka], &mut tx)
        .unwrap();
    let s_ka_isn = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..sa_ka]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .seq;
    let ch_ka = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        27,
        50445,
        HTTPS_PORT,
        80_001,
        s_ka_isn.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &ch_rec,
    );
    let sh_ka = net
        .handle_frame_https(content, &tls_cfg, &rx[..ch_ka], &mut tx)
        .unwrap();
    let mut ka_hs_wire = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..sh_ka]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .payload
    .len();
    while let Some(rn) = net.poll_tcp_tx(content, &mut tx) {
        ka_hs_wire += TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .len();
    }
    let ka_keys = net.tls[0].keys;
    let n_ka1 = ka_keys.seal_client_finished_for_selftest(&mut c_flight);
    let n_ka2 = ka_keys.seal_client_app_for_selftest(0, app_req, &mut c_flight[n_ka1..]);
    let ka_req_f = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        28,
        50445,
        HTTPS_PORT,
        80_001 + (ch_rec.len() as u32),
        s_ka_isn.wrapping_add(1 + (ka_hs_wire as u32)),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &c_flight[..n_ka1 + n_ka2],
    );
    let r_ka_resp = net
        .handle_frame_https(content, &tls_cfg, &rx[..ka_req_f], &mut tx)
        .unwrap();
    let mut ka_resp_wire = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..r_ka_resp]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .payload
    .len();
    while let Some(rn) = net.poll_tcp_tx(content, &mut tx) {
        ka_resp_wire += TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .len();
    }
    let ka_c_end = 80_001 + (ch_rec.len() as u32) + ((n_ka1 + n_ka2) as u32);
    let ka_s_end = s_ka_isn
        .wrapping_add(1)
        .wrapping_add(ka_hs_wire as u32)
        .wrapping_add(ka_resp_wire as u32);
    let ack_ka_done = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        29,
        50445,
        HTTPS_PORT,
        ka_c_end,
        ka_s_end,
        TCP_ACK,
        65535,
        false,
        &[],
    );
    assert!(
        net.handle_frame_https(content, &tls_cfg, &rx[..ack_ka_done], &mut tx)
            .is_none()
    );
    let ka_alert_seq = net.tls[0].s_ap_seq_base;
    for _ in 0..30 {
        assert!(net.poll_tcp_retransmit(content, &mut tx).is_none());
    }
    let alert_len = net
        .poll_tcp_retransmit(content, &mut tx)
        .expect("idle expiry must emit close_notify + FIN");
    while net.poll_tcp_tx(content, &mut tx).is_some() {}
    let seg_alert = TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..alert_len]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    assert!((seg_alert.flags & (TCP_FIN | TCP_ACK)) == (TCP_FIN | TCP_ACK));
    let alert_rec_len = check_record_complete(seg_alert.payload).expect("complete alert");
    let (alert_ct, alert_pt_len) = ka_keys
        .open_server_app_for_selftest(
            ka_alert_seq,
            &seg_alert.payload[..alert_rec_len],
            &mut dec_http,
        )
        .expect("decrypt idle close_notify");
    assert!(alert_ct == TLS_CONTENT_ALERT);
    assert!(dec_http[..alert_pt_len] == [0x01, 0x00]);
    let late_f = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        30,
        50445,
        HTTPS_PORT,
        ka_c_end,
        ka_s_end.wrapping_add(25),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        b"late",
    );
    let late_rst = net
        .handle_frame_https(content, &tls_cfg, &rx[..late_f], &mut tx)
        .expect("late data after fin_sent must emit RST|ACK");
    assert!(
        TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..late_rst]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .flags
            == (TCP_RST | TCP_ACK)
    );
    assert!(net.tls[0].state == TCP_CLOSED);

    net.zeroize_secrets();
    scrub_live_secrets();
    println!(
        "uws: X-Origin-Verify (403) + ",
        TLS_POOL_SIZE,
        "-slot TLS pool + SYN cookies + disabled :80 drop + P1.5 RST/idle close self-test OK"
    );

    // 3. UWSTLS02 Secret Bundle self-test
    let acct_priv = p384_keygen_from_seed(&[0x44u8; 48]);
    let leaf_priv = p384_keygen_from_seed(&[0x55u8; 48]);
    let mut leaf_der = [0u8; 512];
    let l1 = build_self_signed_p384_cert_der(&leaf_priv, &mut leaf_der);
    let mut chain_entries = [0u8; 6144];
    let chain_len =
        encode_tls13_cert_chain_entries(&leaf_der[..l1], &leaf_der[..l1], &mut chain_entries)
            .expect("UWSTLS02 self-test: encode 2-cert chain");
    let mut bundle = [0u8; 6258];
    let bundle_len = encode_tls_secret_bundle_v2(
        &leaf_priv,
        &acct_priv,
        1_900_000_000,
        &chain_entries[..chain_len],
        &mut bundle,
    )
    .expect("UWSTLS02 self-test: encode UWSTLS02 bundle");
    let parsed_bundle = parse_tls_secret_bundle_v2(&bundle[..bundle_len])
        .expect("UWSTLS02 self-test: parse UWSTLS02");
    assert!(parsed_bundle.cert_chain_len == chain_len);
    println!("uws: UWSTLS02 bundle (", bundle_len, " B) self-test OK");
}
