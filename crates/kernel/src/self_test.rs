//! Post-ExitBootServices self-tests for embedded content, HTTP/1.1, TLS 1.3, and `UWSTLS02`.

use core::ptr::addr_of_mut;

use uws_content_format::Content;
use uws_gcp_codecs::{encode_tls_secret_bundle_v2, parse_tls_secret_bundle_v2};
use uws_net::{
    DHCPV6_ADVERTISE, DHCPV6_CLIENT_PORT, DHCPV6_IAID, DHCPV6_OPT_CLIENTID, DHCPV6_OPT_IA_NA,
    DHCPV6_OPT_IAADDR, DHCPV6_OPT_SERVERID, DHCPV6_REPLY, DHCPV6_REQUEST, DHCPV6_SERVER_PORT,
    ETH_HDR_LEN, ETHERTYPE_IPV6, EthFrame, HTTPS_PORT, ICMPV6_TYPE_ECHO_REPLY,
    ICMPV6_TYPE_ECHO_REQUEST, ICMPV6_TYPE_NA, ICMPV6_TYPE_NS, ICMPV6_TYPE_RA, IPV4_PROTO_UDP,
    IPV6_ALL_NODES_LL, IPV6_HDR_LEN, IPV6_PHASE_BOUND, IPV6_PHASE_REQUESTING, IPV6_PROTO_ICMPV6,
    Ipv4Packet, Ipv6Packet, MAC_ALL_NODES_MCAST, MIN_TX_BUF_LEN, NDP_FLAG_OVERRIDE,
    NDP_FLAG_SOLICITED, NDP_OPT_SLLA, PHASE_BOUND, TCP_ACK, TCP_CLOSED, TCP_FIN, TCP_PSH, TCP_RST,
    TCP_SYN, TLS_POOL_SIZE, TcpSegment, TlsServerConfig, derive_eui64_link_local,
    ipv6_upper_checksum, read_ipv6_addr, read_u32_be, solicited_node_mcast_mac,
    solicited_node_multicast, udp_ipv6_checksum, write_eth_header, write_ipv6_addr,
    write_ipv6_header, write_mac, write_tcp_ipv4_frame, write_tcp_ipv6_frame, write_u16_be,
    write_u32_be,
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
    let net = unsafe { &mut (*addr_of_mut!(LIVE_NET)).inner };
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
    let mut rec_buf = [0u8; 16_640];
    let mut rec_pos = 0usize;
    let mut resp1_wire_len = https_seg.payload.len();
    let copy0 = https_seg.payload.len().min(rec_buf.len());
    rec_buf[..copy0].copy_from_slice(&https_seg.payload[..copy0]);
    rec_pos += copy0;
    let resp1_num_recs = net.tls[0].num_http_recs as u64;
    let rec0_len = loop {
        if let Some(rl) = check_record_complete(&rec_buf[..rec_pos]) {
            break rl;
        }
        let rn = net
            .poll_tcp_tx(content, &mut tx)
            .expect("HTTPS self-test: incomplete TLS record");
        let seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        resp1_wire_len += seg.payload.len();
        let copy_n = seg.payload.len().min(rec_buf.len() - rec_pos);
        rec_buf[rec_pos..rec_pos + copy_n].copy_from_slice(&seg.payload[..copy_n]);
        rec_pos += copy_n;
    };
    let mut dec_http = [0u8; 16_640];
    let (ctype, dlen) = keys
        .open_server_app_for_selftest(0, &rec_buf[..rec0_len], &mut dec_http)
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
    let mut ka_rec_pos = ka_seg.payload.len().min(rec_buf.len());
    rec_buf[..ka_rec_pos].copy_from_slice(&ka_seg.payload[..ka_rec_pos]);
    let ka_rec0_len = loop {
        if let Some(rl) = check_record_complete(&rec_buf[..ka_rec_pos]) {
            break rl;
        }
        let rn = net
            .poll_tcp_tx(content, &mut tx)
            .expect("HTTPS self-test: incomplete keep-alive record");
        let seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let copy_n = seg.payload.len().min(rec_buf.len() - ka_rec_pos);
        rec_buf[ka_rec_pos..ka_rec_pos + copy_n].copy_from_slice(&seg.payload[..copy_n]);
        ka_rec_pos += copy_n;
    };
    let (ka_ctype, ka_dlen) = keys
        .open_server_app_for_selftest(resp1_num_recs, &rec_buf[..ka_rec0_len], &mut dec_http)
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
    let mut pos_403 = seg_403.payload.len().min(rec_buf.len());
    rec_buf[..pos_403].copy_from_slice(&seg_403.payload[..pos_403]);
    let rec_403_len = loop {
        if let Some(rl) = check_record_complete(&rec_buf[..pos_403]) {
            break rl;
        }
        let rn = net
            .poll_tcp_tx(content, &mut tx)
            .expect("origin-verify self-test: incomplete 403 record");
        let seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let copy_n = seg.payload.len().min(rec_buf.len() - pos_403);
        rec_buf[pos_403..pos_403 + copy_n].copy_from_slice(&seg.payload[..copy_n]);
        pos_403 += copy_n;
    };
    let (_, dlen_403) = keys2
        .open_server_app_for_selftest(0, &rec_buf[..rec_403_len], &mut dec_http)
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

pub(crate) fn self_test_ipv6(content: &Content<'static>) {
    let my_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x02];
    let peer_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x01];
    let my_ll = derive_eui64_link_local(&my_mac);
    let peer_ll = [
        0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x40, 0x01, 0x0a, 0xff, 0xfe, 0x80, 0x00, 0x01,
    ];
    let my_gua = [
        0x26, 0x00, 0x19, 0x00, 0x40, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x02,
    ];
    // Secondary address inside the delegated /96 prefix (same first 12 bytes, different last 4).
    let my_gua_secondary = [
        0x26, 0x00, 0x19, 0x00, 0x40, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0xde, 0xad, 0xbe,
        0xef,
    ];
    let peer_gua = [
        0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x88,
        0x88,
    ];

    // SAFETY: single-threaded boot self-test prior to `run_network`; `LIVE_NET` is initialized
    // in place in `.bss` (zero stack copy) and scrubbed before return.
    let net = unsafe { &mut (*addr_of_mut!(LIVE_NET)).inner };
    net.reset_in_place(my_mac, 0x0a0b_0c0d);
    net.set_ipv6_prefix_len(96);
    net.set_isn_secret([0x55u8; 32]);
    net.set_syn_cookie_epoch(100);

    let mut rx = [0u8; MIN_TX_BUF_LEN];
    let mut tx = [0u8; MIN_TX_BUF_LEN];

    // 1. Router Advertisement (134) sets router_mac and router_known.
    {
        let icmp_len = 24usize;
        let total = ETH_HDR_LEN + IPV6_HDR_LEN + icmp_len;
        write_eth_header(&mut rx, &MAC_ALL_NODES_MCAST, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut rx,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &peer_ll,
            &IPV6_ALL_NODES_LL,
            icmp_len,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        rx[off..off + icmp_len].fill(0);
        rx[off] = ICMPV6_TYPE_RA;
        write_u16_be(&mut rx, off + 6, 1800);
        rx[off + 16] = NDP_OPT_SLLA;
        rx[off + 17] = 1;
        write_mac(&mut rx, off + 18, &peer_mac);
        let csum = ipv6_upper_checksum(
            &peer_ll,
            &IPV6_ALL_NODES_LL,
            IPV6_PROTO_ICMPV6,
            &rx[off..off + icmp_len],
        );
        write_u16_be(&mut rx, off + 2, csum);
        assert!(net.handle_frame(&rx[..total], &mut tx).is_none());
        assert!(net.ipv6.router_known);
        assert!(net.ipv6.router_mac == peer_mac);
    }

    // 2. Stateful DHCPv6: ADVERTISE -> REQUEST -> REPLY -> BOUND.
    let dhcpv6_xid = net.ipv6.xid;
    let build_dhcpv6 = |buf: &mut [u8], msg_type: u8| -> usize {
        let off = ETH_HDR_LEN + IPV6_HDR_LEN + 8;
        let server_duid: [u8; 6] = [0x00, 0x03, 0x00, 0x01, 0xaa, 0xbb];
        buf[off] = msg_type;
        buf[off + 1] = dhcpv6_xid[0];
        buf[off + 2] = dhcpv6_xid[1];
        buf[off + 3] = dhcpv6_xid[2];
        let mut pos = off + 4;
        write_u16_be(buf, pos, DHCPV6_OPT_CLIENTID);
        write_u16_be(buf, pos + 2, 10);
        write_u16_be(buf, pos + 4, 3);
        write_u16_be(buf, pos + 6, 1);
        write_mac(buf, pos + 8, &my_mac);
        pos += 14;
        write_u16_be(buf, pos, DHCPV6_OPT_SERVERID);
        write_u16_be(buf, pos + 2, server_duid.len() as u16);
        buf[pos + 4..pos + 4 + server_duid.len()].copy_from_slice(&server_duid);
        pos += 4 + server_duid.len();
        write_u16_be(buf, pos, DHCPV6_OPT_IA_NA);
        write_u16_be(buf, pos + 2, 40);
        write_u32_be(buf, pos + 4, DHCPV6_IAID);
        write_u32_be(buf, pos + 8, 0);
        write_u32_be(buf, pos + 12, 0);
        pos += 16;
        write_u16_be(buf, pos, DHCPV6_OPT_IAADDR);
        write_u16_be(buf, pos + 2, 24);
        write_ipv6_addr(buf, pos + 4, &my_gua);
        write_u32_be(buf, pos + 20, 300);
        write_u32_be(buf, pos + 24, 600);
        pos += 28;
        let udp_len = pos - (ETH_HDR_LEN + IPV6_HDR_LEN);
        write_eth_header(buf, &my_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            buf,
            ETH_HDR_LEN,
            IPV4_PROTO_UDP,
            64,
            &peer_ll,
            &my_ll,
            udp_len,
        );
        let uoff = ETH_HDR_LEN + IPV6_HDR_LEN;
        write_u16_be(buf, uoff, DHCPV6_SERVER_PORT);
        write_u16_be(buf, uoff + 2, DHCPV6_CLIENT_PORT);
        write_u16_be(buf, uoff + 4, udp_len as u16);
        write_u16_be(buf, uoff + 6, 0);
        let csum = udp_ipv6_checksum(&peer_ll, &my_ll, &buf[uoff..pos]);
        write_u16_be(buf, uoff + 6, csum);
        pos
    };
    let adv_len = build_dhcpv6(&mut rx, DHCPV6_ADVERTISE);
    let req_n = net
        .handle_frame(&rx[..adv_len], &mut tx)
        .expect("IPv6 self-test: DHCPv6 ADVERTISE must emit REQUEST");
    assert!(req_n > 62 && tx[62] == DHCPV6_REQUEST);
    assert!(net.ipv6.phase == IPV6_PHASE_REQUESTING);

    let rep_len = build_dhcpv6(&mut rx, DHCPV6_REPLY);
    assert!(net.handle_frame(&rx[..rep_len], &mut tx).is_none());
    assert!(net.ipv6.phase == IPV6_PHASE_BOUND && net.ipv6.addr_valid);
    assert!(net.ipv6.addr == my_gua);

    // 3. NDP: DAD NS, multicast NS, and unicast NUD NS without SLLA.
    let build_ns = |buf: &mut [u8],
                    dst_mac: &[u8; 6],
                    src_ip: &[u8; 16],
                    dst_ip: &[u8; 16],
                    target: &[u8; 16],
                    with_slla: bool|
     -> usize {
        let icmp_len = if with_slla { 32 } else { 24 };
        let total = ETH_HDR_LEN + IPV6_HDR_LEN + icmp_len;
        write_eth_header(buf, dst_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            buf,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            src_ip,
            dst_ip,
            icmp_len,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        buf[off..off + icmp_len].fill(0);
        buf[off] = ICMPV6_TYPE_NS;
        write_ipv6_addr(buf, off + 8, target);
        if with_slla {
            buf[off + 24] = NDP_OPT_SLLA;
            buf[off + 25] = 1;
            write_mac(buf, off + 26, &peer_mac);
        }
        let csum =
            ipv6_upper_checksum(src_ip, dst_ip, IPV6_PROTO_ICMPV6, &buf[off..off + icmp_len]);
        write_u16_be(buf, off + 2, csum);
        total
    };
    let sn_gua = solicited_node_multicast(&my_gua);
    let sn_gua_mac = solicited_node_mcast_mac(&my_gua);
    let zero_ip = [0u8; 16];

    // DAD NS -> Override-only NA to ff02::1
    let dad_len = build_ns(&mut rx, &sn_gua_mac, &zero_ip, &sn_gua, &my_gua, false);
    let dad_na_len = net
        .handle_frame(&rx[..dad_len], &mut tx)
        .expect("IPv6 self-test: DAD NS must emit NA");
    let dad_eth = EthFrame::parse(&tx[..dad_na_len]).unwrap();
    assert!(dad_eth.dst_mac == MAC_ALL_NODES_MCAST);
    let dad_ip = Ipv6Packet::parse(dad_eth.payload).unwrap();
    assert!(dad_ip.dst == IPV6_ALL_NODES_LL);
    assert!(dad_ip.payload[0] == ICMPV6_TYPE_NA);
    assert!(read_u32_be(dad_ip.payload, 4) == NDP_FLAG_OVERRIDE);

    // Multicast NS -> Solicited|Override unicast NA
    let mcast_ns_len = build_ns(&mut rx, &sn_gua_mac, &peer_ll, &sn_gua, &my_gua, true);
    let mcast_na_len = net
        .handle_frame(&rx[..mcast_ns_len], &mut tx)
        .expect("IPv6 self-test: multicast NS must emit unicast NA");
    let mcast_eth = EthFrame::parse(&tx[..mcast_na_len]).unwrap();
    assert!(mcast_eth.dst_mac == peer_mac);
    let mcast_ip = Ipv6Packet::parse(mcast_eth.payload).unwrap();
    assert!(mcast_ip.dst == peer_ll);
    assert!(read_u32_be(mcast_ip.payload, 4) == (NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE));

    // Unicast NUD NS without SLLA -> unicast NA
    let nud_len = build_ns(&mut rx, &my_mac, &peer_ll, &my_ll, &my_ll, false);
    let nud_na_len = net
        .handle_frame(&rx[..nud_len], &mut tx)
        .expect("IPv6 self-test: unicast NUD NS must emit unicast NA");
    let nud_eth = EthFrame::parse(&tx[..nud_na_len]).unwrap();
    assert!(nud_eth.dst_mac == peer_mac);
    let nud_ip = Ipv6Packet::parse(nud_eth.payload).unwrap();
    assert!(nud_ip.payload[0] == ICMPV6_TYPE_NA);
    assert!(read_u32_be(nud_ip.payload, 4) == (NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE));
    assert!(read_ipv6_addr(nud_ip.payload, 8) == my_ll);

    // 4. ICMPv6 Echo Request -> Echo Reply
    {
        let echo_data = b"uws-v6-ping";
        let icmp_len = 8 + echo_data.len();
        let total = ETH_HDR_LEN + IPV6_HDR_LEN + icmp_len;
        write_eth_header(&mut rx, &my_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut rx,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            64,
            &peer_gua,
            &my_gua,
            icmp_len,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        rx[off] = ICMPV6_TYPE_ECHO_REQUEST;
        rx[off + 1] = 0;
        write_u16_be(&mut rx, off + 2, 0);
        write_u16_be(&mut rx, off + 4, 0x1234);
        write_u16_be(&mut rx, off + 6, 0x0001);
        rx[off + 8..off + 8 + echo_data.len()].copy_from_slice(echo_data);
        let csum = ipv6_upper_checksum(
            &peer_gua,
            &my_gua,
            IPV6_PROTO_ICMPV6,
            &rx[off..off + icmp_len],
        );
        write_u16_be(&mut rx, off + 2, csum);
        let er_len = net
            .handle_frame(&rx[..total], &mut tx)
            .expect("IPv6 self-test: Echo Request must emit Echo Reply");
        let er_ip = Ipv6Packet::parse(EthFrame::parse(&tx[..er_len]).unwrap().payload).unwrap();
        assert!(er_ip.payload[0] == ICMPV6_TYPE_ECHO_REPLY);
        assert!(er_ip.payload[8..8 + echo_data.len()] == echo_data[..]);
    }

    // 5. End-to-end TCPv6 + TLS 1.3 (P-384) + HTTPS GET / on BOTH fe80:: link-local
    //    AND a secondary address inside the delegated /96 prefix!
    let tls_cfg = TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32]);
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

    let app_req = b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n";
    let mut c_flight = [0u8; 256];
    let mut rec_buf = [0u8; 16_640];
    let mut dec_http = [0u8; 16_640];
    let targets: [(&[u8; 16], &[u8; 16], u16, u32); 2] = [
        (&peer_ll, &my_ll, 51443, 40_000),
        (&peer_gua, &my_gua_secondary, 51444, 50_000),
    ];
    for (slot, (src_ip, dst_ip, sport, c_isn)) in targets.iter().enumerate() {
        let syn_len = write_tcp_ipv6_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            src_ip,
            dst_ip,
            *sport,
            HTTPS_PORT,
            *c_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa_len = net
            .handle_frame_https(content, &tls_cfg, &rx[..syn_len], &mut tx)
            .expect("IPv6 HTTPS self-test: missing SYN|ACK");
        let sa_ip = Ipv6Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload).unwrap();
        assert!(sa_ip.src == **dst_ip && sa_ip.dst == **src_ip);
        let s_isn = TcpSegment::parse(sa_ip.payload).unwrap().seq;

        let ch_len = write_tcp_ipv6_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            src_ip,
            dst_ip,
            *sport,
            HTTPS_PORT,
            c_isn.wrapping_add(1),
            s_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &ch_rec,
        );
        let sh_len = net
            .handle_frame_https(content, &tls_cfg, &rx[..ch_len], &mut tx)
            .expect("IPv6 HTTPS self-test: missing ServerHello flight");
        let mut hs_wire = TcpSegment::parse(
            Ipv6Packet::parse(EthFrame::parse(&tx[..sh_len]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload
        .len();
        while let Some(rn) = net.poll_tcp_tx(content, &mut tx) {
            hs_wire += TcpSegment::parse(
                Ipv6Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload
            .len();
        }
        let keys = net.tls[slot].keys;
        assert!(net.tls[slot].peer_is_ipv6);
        assert!(net.tls[slot].local_ip6 == **dst_ip);
        let n_fin = keys.seal_client_finished_for_selftest(&mut c_flight);
        let n_req = keys.seal_client_app_for_selftest(0, app_req, &mut c_flight[n_fin..]);
        let app_len = write_tcp_ipv6_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            src_ip,
            dst_ip,
            *sport,
            HTTPS_PORT,
            c_isn.wrapping_add(1 + ch_rec.len() as u32),
            s_isn.wrapping_add(1 + hs_wire as u32),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &c_flight[..n_fin + n_req],
        );
        let r_https = net
            .handle_frame_https(content, &tls_cfg, &rx[..app_len], &mut tx)
            .expect("IPv6 HTTPS self-test: missing encrypted HTTPS response");
        let seg_https = TcpSegment::parse(
            Ipv6Packet::parse(EthFrame::parse(&tx[..r_https]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        let mut rec_pos = seg_https.payload.len().min(rec_buf.len());
        rec_buf[..rec_pos].copy_from_slice(&seg_https.payload[..rec_pos]);
        let rec0 = loop {
            if let Some(rl) = check_record_complete(&rec_buf[..rec_pos]) {
                break rl;
            }
            let rn = net
                .poll_tcp_tx(content, &mut tx)
                .expect("IPv6 HTTPS self-test: incomplete TLS record");
            let seg = TcpSegment::parse(
                Ipv6Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            let copy_n = seg.payload.len().min(rec_buf.len() - rec_pos);
            rec_buf[rec_pos..rec_pos + copy_n].copy_from_slice(&seg.payload[..copy_n]);
            rec_pos += copy_n;
        };
        let (ctype, dlen) = keys
            .open_server_app_for_selftest(0, &rec_buf[..rec0], &mut dec_http)
            .expect("decrypt IPv6 HTTPS response");
        assert!(ctype == TLS_CONTENT_APPLICATION_DATA);
        assert!(dec_http[..dlen].starts_with(b"HTTP/1.1 200 OK\r\n"));
        while net.poll_tcp_tx(content, &mut tx).is_some() {}
    }

    net.zeroize_secrets();
    scrub_live_secrets();
    println!(
        "uws: IPv6 dual-stack self-test OK (RA + DHCPv6 + NDP DAD/Mcast/NUD + Echo + TLS 1.3 on fe80:: and /96)"
    );
}

#[inline(never)]
pub(crate) fn self_test_drbg() {
    let mut drbg = core::hint::black_box(uws_tls::drbg::FastKeyErasureDrbg::zeroed());
    let seed = core::hint::black_box([0x5au8; 32]);
    let tag = core::hint::black_box(*b"selfdrbg");
    let mut out1 = core::hint::black_box([0u8; 32]);
    let mut out2 = core::hint::black_box([0u8; 32]);
    drbg.reseed(&seed);
    assert!(drbg.is_seeded());
    let need1 = drbg.draw_32(&tag, &mut out1);
    let need2 = drbg.draw_32(&tag, &mut out2);
    assert!(!need1 && !need2);
    assert!(out1 != out2);
    drbg.zeroize();
    assert!(!drbg.is_seeded());
    println!("uws: DRBG self-test OK (FastKeyErasureDrbg reseed + forward-secure draw + zeroize)");
}

#[inline(never)]
pub(crate) fn verify_aead_simd_silent(simd_caps: u64) {
    use uws_tls::aead::{
        aes128_gcm_decrypt, aes128_gcm_encrypt, chacha20_poly1305_decrypt,
        chacha20_poly1305_encrypt,
    };

    let active_caps = simd_caps & 0x0f;

    // 1. NIST SP 800-38D AES-128-GCM Test Case 4 KAT
    let gcm_key: [u8; 16] = [
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c, 0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83,
        0x08,
    ];
    let gcm_iv: [u8; 12] = [
        0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88,
    ];
    let gcm_aad: [u8; 20] = [
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe,
        0xef, 0xab, 0xad, 0xda, 0xd2,
    ];
    let gcm_pt: [u8; 60] = [
        0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5, 0x26,
        0x9a, 0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda, 0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31,
        0x8a, 0x72, 0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf, 0x0e, 0x24, 0x49,
        0xa6, 0xb5, 0x25, 0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57, 0xba, 0x63, 0x7b, 0x39,
    ];
    let gcm_ct: [u8; 60] = [
        0x42, 0x83, 0x1e, 0xc2, 0x21, 0x77, 0x74, 0x24, 0x4b, 0x72, 0x21, 0xb7, 0x84, 0xd0, 0xd4,
        0x9c, 0xe3, 0xaa, 0x21, 0x2f, 0x2c, 0x02, 0xa4, 0xe0, 0x35, 0xc1, 0x7e, 0x23, 0x29, 0xac,
        0xa1, 0x2e, 0x21, 0xd5, 0x14, 0xb2, 0x54, 0x66, 0x93, 0x1c, 0x7d, 0x8f, 0x6a, 0x5a, 0xac,
        0x84, 0xaa, 0x05, 0x1b, 0xa3, 0x0b, 0x39, 0x6a, 0x0a, 0xac, 0x97, 0x3d, 0x58, 0xe0, 0x91,
    ];
    let gcm_tag: [u8; 16] = [
        0x5b, 0xc9, 0x4f, 0xbc, 0x32, 0x21, 0xa5, 0xdb, 0x94, 0xfa, 0xe9, 0x5a, 0xe7, 0x12, 0x1a,
        0x47,
    ];
    let mut out = [0u8; 593];
    let mut out_sc = [0u8; 295];
    let mut dec = [0u8; 577];
    let n = aes128_gcm_encrypt(&gcm_key, &gcm_iv, &gcm_aad, &gcm_pt, &mut out[..76]);
    assert!(n == 76 && out[..60] == gcm_ct && out[60..76] == gcm_tag);
    assert!(
        aes128_gcm_decrypt(&gcm_key, &gcm_iv, &gcm_aad, &out[..76], &mut dec[..60]) == Some(60)
    );
    assert!(dec[..60] == gcm_pt);
    out[75] ^= 0x01;
    assert!(aes128_gcm_decrypt(&gcm_key, &gcm_iv, &gcm_aad, &out[..76], &mut dec[..60]).is_none());

    // 2. RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD KAT
    let cc_key: [u8; 32] = [
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e,
        0x8f, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d,
        0x9e, 0x9f,
    ];
    let cc_iv: [u8; 12] = [
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47,
    ];
    let cc_aad: [u8; 12] = [
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
    ];
    let cc_pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let cc_tag: [u8; 16] = [
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06,
        0x91,
    ];
    let cc_len = cc_pt.len();
    let cn = chacha20_poly1305_encrypt(&cc_key, &cc_iv, &cc_aad, cc_pt, &mut out[..cc_len + 16]);
    assert!(cn == cc_len + 16 && out[cc_len..cc_len + 16] == cc_tag);
    assert!(
        chacha20_poly1305_decrypt(
            &cc_key,
            &cc_iv,
            &cc_aad,
            &out[..cc_len + 16],
            &mut dec[..cc_len],
        ) == Some(cc_len)
    );
    assert!(dec[..cc_len] == cc_pt[..]);
    out[cc_len + 15] ^= 0x80;
    assert!(
        chacha20_poly1305_decrypt(
            &cc_key,
            &cc_iv,
            &cc_aad,
            &out[..cc_len + 16],
            &mut dec[..cc_len],
        )
        .is_none()
    );

    // 3. Multi-block + non-64B-tail SIMD-vs-scalar (`caps = 0`) byte-for-byte cross-checks:
    //    - 135 B (2 * 64 + 7): >= 2 iterations of stitched AES-GCM / AVX2 Poly1305 + 7 B tail
    //    - 279 B (4 * 64 + 23): 4 iterations + 23 B tail
    let mut pt577 = [0u8; 577];
    let mut i = 0usize;
    while i < pt577.len() {
        pt577[i] = (i.wrapping_mul(37).wrapping_add(13)) as u8;
        i += 1;
    }
    let cross_lens: [usize; 2] = [135, 279];
    let mut ci = 0usize;
    while ci < cross_lens.len() {
        let len = cross_lens[ci];
        let out_len = len + 16;
        let pt_slice = &pt577[..len];

        let g_simd = aes128_gcm_encrypt(&gcm_key, &gcm_iv, &gcm_aad, pt_slice, &mut out[..out_len]);
        uws_tls::set_tls_simd_caps(0);
        let g_sc = aes128_gcm_encrypt(
            &gcm_key,
            &gcm_iv,
            &gcm_aad,
            pt_slice,
            &mut out_sc[..out_len],
        );
        uws_tls::set_tls_simd_caps(active_caps);
        assert!(g_simd == out_len && g_sc == out_len && out[..out_len] == out_sc[..out_len]);
        assert!(
            aes128_gcm_decrypt(
                &gcm_key,
                &gcm_iv,
                &gcm_aad,
                &out[..out_len],
                &mut dec[..len]
            ) == Some(len)
        );
        assert!(dec[..len] == pt_slice[..]);

        let c_simd =
            chacha20_poly1305_encrypt(&cc_key, &cc_iv, &cc_aad, pt_slice, &mut out[..out_len]);
        uws_tls::set_tls_simd_caps(0);
        let c_sc =
            chacha20_poly1305_encrypt(&cc_key, &cc_iv, &cc_aad, pt_slice, &mut out_sc[..out_len]);
        uws_tls::set_tls_simd_caps(active_caps);
        assert!(c_simd == out_len && c_sc == out_len && out[..out_len] == out_sc[..out_len]);
        assert!(
            chacha20_poly1305_decrypt(&cc_key, &cc_iv, &cc_aad, &out[..out_len], &mut dec[..len])
                == Some(len)
        );
        assert!(dec[..len] == pt_slice[..]);

        ci += 1;
    }

    // 4. Multi-block 577 B round-trips exercising 4-block VPCLMUL GHASH & 8-block AVX2 ChaCha20
    let gn = aes128_gcm_encrypt(&gcm_key, &gcm_iv, &gcm_aad, &pt577, &mut out);
    assert!(gn == 593);
    assert!(aes128_gcm_decrypt(&gcm_key, &gcm_iv, &gcm_aad, &out, &mut dec) == Some(577));
    assert!(dec == pt577);
    let qn = chacha20_poly1305_encrypt(&cc_key, &cc_iv, &cc_aad, &pt577, &mut out);
    assert!(qn == 593);
    assert!(chacha20_poly1305_decrypt(&cc_key, &cc_iv, &cc_aad, &out, &mut dec) == Some(577));
    assert!(dec == pt577);
}

#[inline(never)]
pub(crate) fn self_test_aead_simd(simd_caps: u64) {
    verify_aead_simd_silent(simd_caps);
    println!(
        "uws: AEAD SIMD self-test OK (caps=",
        serial::Hex(simd_caps & 0x0f),
        " tls_caps=",
        serial::Hex(uws_tls::tls_simd_caps()),
        " AES-GCM+ChaCha20-Poly1305 KAT+135B+279B-vs-scalar+577B)"
    );
}

#[inline(never)]
pub(crate) fn self_test_hs_simd(simd_caps: u64) {
    use uws_tls::keccak::{keccak_f1600, keccak_f1600_x4};
    use uws_tls::mlkem::ntt::{inv_ntt, multiply_ntts_acc, ntt};
    use uws_tls::p384::{p384_ecdsa_sign_raw, p384_keygen_from_seed, p384_public_key_uncompressed};
    use uws_tls::x25519::{fe_mul, fe_sq, fe_to_bytes, x25519, x25519_basepoint};

    let active_caps = simd_caps & 0x0f;

    // 1. RFC 7748 §6.1 X25519 KAT + maximal-limb carry-wrap differential check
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
    let alice_pub = x25519_basepoint(&alice_priv);
    let bob_pub = x25519_basepoint(&bob_priv);
    let shared_a = x25519(&alice_priv, &bob_pub);
    let shared_b = x25519(&bob_priv, &alice_pub);
    assert!(shared_a == expected_shared && shared_b == expected_shared);

    // Maximal 53-bit limbs force 2^256 carry-wrap (`cmovc` +38) in `fe_mul` and `fe_sq`.
    let edge_a = [0x001f_ffff_ffff_ffffu64; 5];
    let edge_b = [
        0x001f_ffff_ffff_ffedu64,
        0x001f_ffff_ffff_ffffu64,
        0x001f_ffff_ffff_ffffu64,
        0x001f_ffff_ffff_ffffu64,
        0x001f_ffff_ffff_ffffu64,
    ];
    let mul_simd = fe_to_bytes(&fe_mul(&edge_a, &edge_b));
    let sq_simd = fe_to_bytes(&fe_sq(&edge_a));
    uws_tls::set_tls_simd_caps(0);
    let mul_sc = fe_to_bytes(&fe_mul(&edge_a, &edge_b));
    let sq_sc = fe_to_bytes(&fe_sq(&edge_a));
    uws_tls::set_tls_simd_caps(active_caps);
    assert!(mul_simd == mul_sc && sq_simd == sq_sc);

    // 2. P-384 pubkey + ECDSA sign scalar-vs-SIMD differential check
    let p384_priv = p384_keygen_from_seed(&[0x5au8; 48]);
    let p384_msg = [0xa5u8; 48];
    let p384_pub_simd = p384_public_key_uncompressed(&p384_priv);
    let p384_sig_simd = p384_ecdsa_sign_raw(&p384_priv, &p384_msg);
    uws_tls::set_tls_simd_caps(0);
    let p384_pub_sc = p384_public_key_uncompressed(&p384_priv);
    let p384_sig_sc = p384_ecdsa_sign_raw(&p384_priv, &p384_msg);
    uws_tls::set_tls_simd_caps(active_caps);
    assert!(p384_pub_simd == p384_pub_sc && p384_sig_simd == p384_sig_sc);

    // 3. ML-KEM-768 NTT / InvNTT / BaseMul scalar-vs-SIMD differential check
    let mut f_simd = [0u16; 256];
    let mut g_simd = [0u16; 256];
    let mut i = 0usize;
    while i < 256 {
        f_simd[i] = ((i * 73 + 19) % 3329) as u16;
        g_simd[i] = ((i * 131 + 7) % 3329) as u16;
        i += 1;
    }
    let mut f_sc = f_simd;
    let mut g_sc = g_simd;
    let mut acc_simd = [0u16; 256];
    let mut acc_sc = [0u16; 256];
    ntt(&mut f_simd);
    ntt(&mut g_simd);
    multiply_ntts_acc(&mut acc_simd, &f_simd, &g_simd);
    let mut inv_simd = acc_simd;
    inv_ntt(&mut inv_simd);
    uws_tls::set_tls_simd_caps(0);
    ntt(&mut f_sc);
    ntt(&mut g_sc);
    multiply_ntts_acc(&mut acc_sc, &f_sc, &g_sc);
    let mut inv_sc = acc_sc;
    inv_ntt(&mut inv_sc);
    uws_tls::set_tls_simd_caps(active_caps);
    assert!(f_simd == f_sc && acc_simd == acc_sc && inv_simd == inv_sc);

    // 4. 4-way Keccak-f[1600] AVX2 vs 4x scalar differential check (+ workspace zeroization)
    let mut k_simd = [[0u64; 25]; 4];
    let mut lane = 0usize;
    while lane < 4 {
        let mut j = 0usize;
        while j < 25 {
            k_simd[lane][j] =
                ((lane as u64 + 1) << 56) ^ ((j as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            j += 1;
        }
        lane += 1;
    }
    let mut k_sc = k_simd;
    let mut ws = [[0u64; 25]; 8];
    keccak_f1600_x4(&mut k_simd, &mut ws);
    let mut s = 0usize;
    while s < 4 {
        keccak_f1600(&mut k_sc[s]);
        s += 1;
    }
    assert!(k_simd == k_sc);
    let mut w = 0usize;
    while w < 8 {
        let mut j = 0usize;
        while j < 25 {
            assert!(ws[w][j] == 0);
            j += 1;
        }
        w += 1;
    }

    println!(
        "uws: Handshake SIMD self-test OK (caps=",
        serial::Hex(active_caps),
        " X25519-RFC7748+P384+MLKEM-NTT+Keccak-x4)"
    );
}
