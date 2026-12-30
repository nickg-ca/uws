use core::mem::{offset_of, size_of};

use super::run_big_stack;
use crate::*;

const MY_MAC: [u8; 6] = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x02];
const PEER_MAC: [u8; 6] = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x01];
const MY_GUA: [u8; 16] = [
    0x26, 0x00, 0x19, 0x00, 0x40, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02,
];
const PEER_GUA: [u8; 16] = [
    0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x88, 0x88,
];
const PEER_LL: [u8; 16] = [
    0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x40, 0x01, 0x0a, 0xff, 0xfe, 0x80, 0x00, 0x01,
];

fn build_ns_frame(
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    target: &[u8; 16],
    hop_limit: u8,
    slla: Option<&[u8; 6]>,
    slla_len_override: Option<u8>,
) -> [u8; 128] {
    let mut f = [0u8; 128];
    let icmp_len = if slla.is_some() || slla_len_override.is_some() {
        32
    } else {
        24
    };
    write_eth_header(&mut f, dst_mac, src_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        &mut f,
        ETH_HDR_LEN,
        IPV6_PROTO_ICMPV6,
        hop_limit,
        src_ip,
        dst_ip,
        icmp_len,
    );
    let off = ETH_HDR_LEN + IPV6_HDR_LEN;
    f[off] = ICMPV6_TYPE_NS;
    f[off + 1] = 0;
    write_ipv6_addr(&mut f, off + 8, target);
    if let Some(m) = slla {
        f[off + 24] = NDP_OPT_SLLA;
        f[off + 25] = slla_len_override.unwrap_or(1);
        write_mac(&mut f, off + 26, m);
    } else if let Some(l) = slla_len_override {
        f[off + 24] = NDP_OPT_SLLA;
        f[off + 25] = l;
    }
    let csum = ipv6_upper_checksum(src_ip, dst_ip, IPV6_PROTO_ICMPV6, &f[off..off + icmp_len]);
    write_u16_be(&mut f, off + 2, csum);
    f
}

fn build_ra_frame(
    src_ip: &[u8; 16],
    hop_limit: u8,
    lifetime: u16,
    slla: Option<&[u8; 6]>,
) -> ([u8; 128], usize) {
    let mut f = [0u8; 128];
    let icmp_len = if slla.is_some() { 24 } else { 16 };
    let total = ETH_HDR_LEN + IPV6_HDR_LEN + icmp_len;
    write_eth_header(&mut f, &MAC_ALL_NODES_MCAST, &PEER_MAC, ETHERTYPE_IPV6);
    write_ipv6_header(
        &mut f,
        ETH_HDR_LEN,
        IPV6_PROTO_ICMPV6,
        hop_limit,
        src_ip,
        &IPV6_ALL_NODES_LL,
        icmp_len,
    );
    let off = ETH_HDR_LEN + IPV6_HDR_LEN;
    f[off] = ICMPV6_TYPE_RA;
    f[off + 1] = 0;
    write_u16_be(&mut f, off + 6, lifetime);
    if let Some(m) = slla {
        f[off + 16] = NDP_OPT_SLLA;
        f[off + 17] = 1;
        write_mac(&mut f, off + 18, m);
    }
    let csum = ipv6_upper_checksum(
        src_ip,
        &IPV6_ALL_NODES_LL,
        IPV6_PROTO_ICMPV6,
        &f[off..off + icmp_len],
    );
    write_u16_be(&mut f, off + 2, csum);
    (f, total)
}

#[test]
fn test_dual_stack_struct_layouts() {
    assert_eq!(offset_of!(TlsTcpConn, rx_buf), 0x00);
    assert_eq!(offset_of!(TlsTcpConn, hs_buf), 0x4108);
    assert_eq!(offset_of!(TlsTcpConn, http_req_buf), 0x5f08);
    assert_eq!(offset_of!(TlsTcpConn, origin_verify_token_buf), 0x9f08);
    assert_eq!(offset_of!(TlsTcpConn, keys), 0x9f48);

    assert_eq!(size_of::<TlsTcpConn>(), 0xa2e8);
    assert_eq!(offset_of!(TlsTcpConn, peer_ip6), 0xa2b0);
    assert_eq!(offset_of!(TlsTcpConn, local_ip6), 0xa2c0);
    assert_eq!(offset_of!(TlsTcpConn, peer_is_ipv6), 0xa2d0);
    assert_eq!(offset_of!(TlsTcpConn, peer_wscale), 0xa2d8);
    assert_eq!(offset_of!(TlsTcpConn, cwnd), 0xa2dc);
    assert_eq!(offset_of!(TlsTcpConn, ssthresh), 0xa2e0);
    assert_eq!(offset_of!(TlsTcpConn, cwnd_cnt), 0xa2e4);

    assert_eq!(size_of::<TcpConn>(), 0x4200);
    assert_eq!(offset_of!(TcpConn, rx_buf), 0x00);
    assert_eq!(offset_of!(TcpConn, rx_len), 0x4000);
    assert_eq!(offset_of!(TcpConn, peer_ip6), 0x41df);
    assert_eq!(offset_of!(TcpConn, local_ip6), 0x41ef);
    assert_eq!(offset_of!(TcpConn, peer_is_ipv6), 0x41ff);

    assert_eq!(size_of::<Ipv6NetState>(), 0xa8);

    assert_eq!(size_of::<NetState>(), 0x520978);
    assert_eq!(offset_of!(NetState, isn_secret), 0x00);
    assert_eq!(offset_of!(NetState, active_tx_slot), 0x20);
    assert_eq!(offset_of!(NetState, tls), 0x68);
    assert_eq!(offset_of!(NetState, tcp0), 0x517468);
    assert_eq!(offset_of!(NetState, tcp1), 0x51b668);
    assert_eq!(offset_of!(NetState, xid), 0x51f868);
    assert_eq!(offset_of!(NetState, ip_id), 0x51f876);
    assert_eq!(offset_of!(NetState, mac), 0x51f87c);
    assert_eq!(offset_of!(NetState, router_mac), 0x51f882);
    assert_eq!(offset_of!(NetState, conn_meta), 0x51f948);
    assert_eq!(offset_of!(NetState, active_lo), 0x520948);
    assert_eq!(offset_of!(NetState, active_hi), 0x520950);
    assert_eq!(offset_of!(NetState, tx_pending_lo), 0x520958);
    assert_eq!(offset_of!(NetState, tx_pending_hi), 0x520960);
    assert_eq!(offset_of!(NetState, tx_rr_quantum), 0x520968);
    assert_eq!(offset_of!(NetState, tx_offload_flags), 0x520969);
    assert_eq!(offset_of!(NetState, last_tx_meta), 0x520970);
    assert_eq!(offset_of!(NetState, ip), 0x51f888);
    assert_eq!(offset_of!(NetState, ipv6), 0x51f8a0);
    assert_eq!(size_of::<TlsTcpConn>() % 8, 0);
    assert_eq!(size_of::<TcpConn>() % 8, 0);
    assert_eq!(size_of::<Ipv6NetState>() % 8, 0);
    assert_eq!(size_of::<NetState>() % 8, 0);
}

#[test]
fn test_ipv6_address_classification_and_prefix() {
    let ll = derive_eui64_link_local(&MY_MAC);
    assert!(is_link_local_ipv6(&ll));
    assert!(is_valid_unicast_ipv6(&ll));
    assert_eq!(ll[0], 0xfe);
    assert_eq!(ll[1], 0x80);
    assert_eq!(ll[8], MY_MAC[0] ^ 0x02);
    assert_eq!(ll[11], 0xff);
    assert_eq!(ll[12], 0xfe);
    assert_eq!(ll[15], MY_MAC[5]);

    assert!(!is_valid_unicast_ipv6(&[0u8; 16])); // ::
    let mut loopback = [0u8; 16];
    loopback[15] = 1;
    assert!(!is_valid_unicast_ipv6(&loopback)); // ::1
    assert!(!is_valid_unicast_ipv6(&IPV6_ALL_NODES_LL)); // ff02::1
    let mut v4mapped = [0u8; 16];
    v4mapped[10] = 0xff;
    v4mapped[11] = 0xff;
    v4mapped[12] = 10;
    assert!(!is_valid_unicast_ipv6(&v4mapped)); // ::ffff:0:0/96
    assert!(is_valid_unicast_ipv6(&MY_GUA));

    let mut same64 = MY_GUA;
    same64[15] = 0x99;
    assert!(ipv6_prefix_eq(&MY_GUA, &same64, 64));
    assert!(!ipv6_prefix_eq(&MY_GUA, &same64, 128));
}

#[test]
fn test_ipv6_parse_strips_eth_padding_and_drops_ext_hdrs() {
    let mut buf = [0u8; 96];
    write_ipv6_header(&mut buf, 0, IPV6_PROTO_ICMPV6, 255, &PEER_LL, &MY_GUA, 12);
    let p = Ipv6Packet::parse(&buf).expect("valid IPv6");
    assert_eq!(p.payload.len(), 12);
    assert_eq!(p.hop_limit, 255);

    // Reject Hop-by-Hop extension header (next_header = 0)
    buf[6] = 0;
    assert!(Ipv6Packet::parse(&buf).is_none());

    // Reject IPv4 version
    buf[0] = 0x45;
    buf[6] = IPV6_PROTO_ICMPV6;
    assert!(Ipv6Packet::parse(&buf).is_none());
}

#[test]
fn test_udpv6_rejects_zero_checksum_and_validates_payload() {
    let mut udp = [0u8; 16];
    write_u16_be(&mut udp, 0, 547);
    write_u16_be(&mut udp, 2, 546);
    write_u16_be(&mut udp, 4, 16);
    write_u16_be(&mut udp, 6, 0);
    // Inbound zero checksum MUST be rejected for IPv6
    assert!(!udp_ipv6_checksum_valid(&PEER_LL, &MY_GUA, &udp));

    let csum = udp_ipv6_checksum(&PEER_LL, &MY_GUA, &udp);
    assert_ne!(csum, 0);
    write_u16_be(&mut udp, 6, csum);
    assert!(udp_ipv6_checksum_valid(&PEER_LL, &MY_GUA, &udp));

    udp[15] ^= 1;
    assert!(!udp_ipv6_checksum_valid(&PEER_LL, &MY_GUA, &udp));
}

#[test]
fn test_ndp_ns_dad_multicast_unicast_and_ra() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x1234_5678);
        let my_ll = net.ipv6.ll;
        let sn_ll = solicited_node_multicast(&my_ll);
        let sn_mac = solicited_node_mcast_mac(&my_ll);
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // 1. Valid DAD NS (src == ::, no SLLA) -> reply to ff02::1 with Override ONLY (S=0)
        let dad = build_ns_frame(
            &sn_mac, &PEER_MAC, &[0u8; 16], &sn_ll, &my_ll, 255, None, None,
        );
        let n = net.handle_frame(&dad[..78], &mut tx).expect("DAD NA");
        assert_eq!(n, NDP_NA_FRAME_LEN);
        assert_eq!(&tx[0..6], &MAC_ALL_NODES_MCAST);
        assert_eq!(&tx[38..54], &IPV6_ALL_NODES_LL);
        assert_eq!(read_u32_be(&tx, 58), NDP_FLAG_OVERRIDE);

        // 2. DAD NS with SLLA MUST be rejected
        let bad_dad = build_ns_frame(
            &sn_mac,
            &PEER_MAC,
            &[0u8; 16],
            &sn_ll,
            &my_ll,
            255,
            Some(&PEER_MAC),
            None,
        );
        assert!(net.handle_frame(&bad_dad[..86], &mut tx).is_none());

        // 3. Opt len == 0 MUST be rejected
        let bad_opt = build_ns_frame(
            &sn_mac,
            &PEER_MAC,
            &PEER_LL,
            &sn_ll,
            &my_ll,
            255,
            None,
            Some(0),
        );
        assert!(net.handle_frame(&bad_opt[..86], &mut tx).is_none());

        // 4. Hop limit != 255 MUST be rejected
        let bad_hl = build_ns_frame(
            &sn_mac,
            &PEER_MAC,
            &PEER_LL,
            &sn_ll,
            &my_ll,
            64,
            Some(&PEER_MAC),
            None,
        );
        assert!(net.handle_frame(&bad_hl[..86], &mut tx).is_none());

        // 5. Multicast NS with valid SLLA -> unicast NA with S|O
        let mns = build_ns_frame(
            &sn_mac,
            &PEER_MAC,
            &PEER_LL,
            &sn_ll,
            &my_ll,
            255,
            Some(&PEER_MAC),
            None,
        );
        let n = net.handle_frame(&mns[..86], &mut tx).expect("mcast NA");
        assert_eq!(n, NDP_NA_FRAME_LEN);
        assert_eq!(&tx[0..6], &PEER_MAC);
        assert_eq!(read_u32_be(&tx, 58), NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE);

        // 6. Unicast NUD NS without SLLA -> reply to eth.src_mac with S|O
        let uns = build_ns_frame(
            &MY_MAC, &PEER_MAC, &PEER_LL, &my_ll, &my_ll, 255, None, None,
        );
        let n = net.handle_frame(&uns[..78], &mut tx).expect("unicast NA");
        assert_eq!(n, NDP_NA_FRAME_LEN);
        assert_eq!(&tx[0..6], &PEER_MAC);
        assert_eq!(read_u32_be(&tx, 58), NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE);

        // 7. Router Advertisement installs router_ll/router_mac; lifetime == 0 clears it
        let (ra_on, ra_on_len) = build_ra_frame(&PEER_LL, 255, 1800, Some(&PEER_MAC));
        assert!(net.handle_frame(&ra_on[..ra_on_len], &mut tx).is_none());
        assert!(net.ipv6.router_known);
        assert_eq!(net.ipv6.router_mac, PEER_MAC);
        assert_eq!(net.ipv6.router_ll, PEER_LL);

        let (ra_off, ra_off_len) = build_ra_frame(&PEER_LL, 255, 0, Some(&PEER_MAC));
        assert!(net.handle_frame(&ra_off[..ra_off_len], &mut tx).is_none());
        assert!(!net.ipv6.router_known);
    });
}

#[test]
fn test_icmpv6_echo_and_scope_parity() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x2233_4455);
        let my_ll = net.ipv6.ll;
        net.ipv6.addr = MY_GUA;
        net.ipv6.addr_valid = true;

        let build_echo = |dst_mac: &[u8; 6], src_ip: &[u8; 16], dst_ip: &[u8; 16]| -> [u8; 80] {
            let mut f = [0u8; 80];
            let payload = b"ping6";
            let icmp_len = 8 + payload.len();
            write_eth_header(&mut f, dst_mac, &PEER_MAC, ETHERTYPE_IPV6);
            write_ipv6_header(
                &mut f,
                ETH_HDR_LEN,
                IPV6_PROTO_ICMPV6,
                64,
                src_ip,
                dst_ip,
                icmp_len,
            );
            let off = ETH_HDR_LEN + IPV6_HDR_LEN;
            f[off] = ICMPV6_TYPE_ECHO_REQUEST;
            f[off + 1] = 0;
            write_u16_be(&mut f, off + 4, 0x1234);
            write_u16_be(&mut f, off + 6, 0x0001);
            f[off + 8..off + 8 + payload.len()].copy_from_slice(payload);
            let csum =
                ipv6_upper_checksum(src_ip, dst_ip, IPV6_PROTO_ICMPV6, &f[off..off + icmp_len]);
            write_u16_be(&mut f, off + 2, csum);
            f
        };

        let mut tx = [0u8; MIN_TX_BUF_LEN];
        // Multicast L2 dst MUST be rejected for Echo
        let mcast = build_echo(&MAC_ALL_NODES_MCAST, &PEER_GUA, &MY_GUA);
        assert!(net.handle_frame(&mcast[..67], &mut tx).is_none());

        // Cross-scope (link-local src -> global dst) MUST be rejected
        let xscope = build_echo(&MY_MAC, &PEER_LL, &MY_GUA);
        assert!(net.handle_frame(&xscope[..67], &mut tx).is_none());

        // Valid global echo -> reply
        let good = build_echo(&MY_MAC, &PEER_GUA, &MY_GUA);
        let n = net.handle_frame(&good[..67], &mut tx).expect("echo reply");
        assert_eq!(n, 67);
        assert_eq!(tx[54], ICMPV6_TYPE_ECHO_REPLY);
        assert_eq!(net.ipv6.icmpv6_echo_replies_sent, 1);

        // Valid link-local echo -> reply
        let good_ll = build_echo(&MY_MAC, &PEER_LL, &my_ll);
        let n = net
            .handle_frame(&good_ll[..67], &mut tx)
            .expect("ll echo reply");
        assert_eq!(n, 67);
        assert_eq!(net.ipv6.icmpv6_echo_replies_sent, 2);
    });
}

#[test]
fn test_dhcpv6_solicit_advertise_request_reply_and_renew() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x00ab_cdef);
        let my_ll = net.ipv6.ll;
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        let n_sol = net.write_dhcpv6_retry(&mut tx).expect("SOLICIT");
        assert_eq!(n_sol, DHCPV6_SOLICIT_FRAME_LEN);
        assert_eq!(&tx[0..6], &MAC_ALL_DHCP_MCAST);
        assert_eq!(tx[62], DHCPV6_SOLICIT);

        let my_xid = net.ipv6.xid;
        let build_dhcpv6_resp =
            |msg_type: u8, t1: u32, t2: u32, pref: u32, valid: u32| -> ([u8; 256], usize) {
                let mut f = [0u8; 256];
                let server_duid = [0u8, 3, 0, 1, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
                let mut pos = ETH_HDR_LEN + IPV6_HDR_LEN + UDP_HDR_LEN;
                f[pos] = msg_type;
                f[pos + 1..pos + 4].copy_from_slice(&my_xid);
                pos += 4;
                // CLIENTID (DUID-LL)
                write_u16_be(&mut f, pos, DHCPV6_OPT_CLIENTID);
                write_u16_be(&mut f, pos + 2, 10);
                write_u16_be(&mut f, pos + 4, 3);
                write_u16_be(&mut f, pos + 6, 1);
                write_mac(&mut f, pos + 8, &MY_MAC);
                pos += 14;
                // SERVERID
                write_u16_be(&mut f, pos, DHCPV6_OPT_SERVERID);
                write_u16_be(&mut f, pos + 2, server_duid.len() as u16);
                f[pos + 4..pos + 4 + server_duid.len()].copy_from_slice(&server_duid);
                pos += 4 + server_duid.len();
                // IA_NA with IAADDR
                write_u16_be(&mut f, pos, DHCPV6_OPT_IA_NA);
                write_u16_be(&mut f, pos + 2, 40);
                write_u32_be(&mut f, pos + 4, DHCPV6_IAID);
                write_u32_be(&mut f, pos + 8, t1);
                write_u32_be(&mut f, pos + 12, t2);
                pos += 16;
                write_u16_be(&mut f, pos, DHCPV6_OPT_IAADDR);
                write_u16_be(&mut f, pos + 2, 24);
                write_ipv6_addr(&mut f, pos + 4, &MY_GUA);
                write_u32_be(&mut f, pos + 20, pref);
                write_u32_be(&mut f, pos + 24, valid);
                pos += 28;

                let udp_len = pos - (ETH_HDR_LEN + IPV6_HDR_LEN);
                write_eth_header(&mut f, &MY_MAC, &PEER_MAC, ETHERTYPE_IPV6);
                write_ipv6_header(
                    &mut f,
                    ETH_HDR_LEN,
                    IPV4_PROTO_UDP,
                    64,
                    &PEER_LL,
                    &my_ll,
                    udp_len,
                );
                let uoff = ETH_HDR_LEN + IPV6_HDR_LEN;
                write_u16_be(&mut f, uoff, DHCPV6_SERVER_PORT);
                write_u16_be(&mut f, uoff + 2, DHCPV6_CLIENT_PORT);
                write_u16_be(&mut f, uoff + 4, udp_len as u16);
                let csum = udp_ipv6_checksum(&PEER_LL, &my_ll, &f[uoff..pos]);
                write_u16_be(&mut f, uoff + 6, csum);
                (f, pos)
            };

        // Invalid T2 < T1 rejected
        let (bad, bad_len) = build_dhcpv6_resp(DHCPV6_ADVERTISE, 200, 100, 300, 600);
        assert!(net.handle_frame(&bad[..bad_len], &mut tx).is_none());
        assert_eq!(net.ipv6.phase, IPV6_PHASE_DISCOVERING);

        // Valid ADVERTISE with T1=0, T2=0 -> sends REQUEST
        let (adv, adv_len) = build_dhcpv6_resp(DHCPV6_ADVERTISE, 0, 0, 300, 600);
        let n_req = net.handle_frame(&adv[..adv_len], &mut tx).expect("REQUEST");
        assert!(n_req > DHCPV6_SOLICIT_FRAME_LEN);
        assert_eq!(tx[62], DHCPV6_REQUEST);
        assert_eq!(net.ipv6.phase, IPV6_PHASE_REQUESTING);

        // Valid REPLY -> BOUND with computed defaults T1=150, T2=240
        let (rep, rep_len) = build_dhcpv6_resp(DHCPV6_REPLY, 0, 0, 300, 600);
        assert!(net.handle_frame(&rep[..rep_len], &mut tx).is_none());
        assert_eq!(net.ipv6.phase, IPV6_PHASE_BOUND);
        assert!(net.ipv6.addr_valid);
        assert_eq!(net.ipv6.addr, MY_GUA);
        assert_eq!(net.ipv6.t1_secs, 150);
        assert_eq!(net.ipv6.t2_secs, 240);
        assert_eq!(net.ipv6.lease_gen, 1);

        // RENEW includes SERVERID; REBIND omits SERVERID
        let n_ren = net.write_dhcpv6_renew(&mut tx, false).expect("RENEW");
        assert_eq!(tx[62], DHCPV6_RENEW);
        let n_reb = net.write_dhcpv6_renew(&mut tx, true).expect("REBIND");
        assert_eq!(tx[62], DHCPV6_REBIND);
        assert!(n_ren > n_reb);

        // expire_ipv6_lease clears addr_valid & returns to DISCOVERING
        net.expire_ipv6_lease();
        assert!(!net.ipv6.addr_valid);
        assert_eq!(net.ipv6.phase, IPV6_PHASE_DISCOVERING);
    });
}

#[test]
fn test_syn_cookie_v6_and_pool_isolation() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x9988_7766);
        let secret = [0x42u8; 32];
        net.set_isn_secret(secret);
        net.set_syn_cookie_epoch(10);
        let d6 = encode_syn_cookie_data6(TCP_MSS as u16, Some(7), true);
        let c1 =
            compute_syn_cookie_v6(&secret, &PEER_GUA, 54321, &MY_GUA, HTTPS_PORT, 1000, 10, d6);
        assert!(verify_syn_cookie_v6(
            &secret, &PEER_GUA, 54321, &MY_GUA, HTTPS_PORT, 1000, c1, 10
        ));
        assert!(verify_syn_cookie_v6(
            &secret, &PEER_GUA, 54321, &MY_GUA, HTTPS_PORT, 1000, c1, 11
        ));
        assert!(!verify_syn_cookie_v6(
            &secret, &PEER_GUA, 54321, &MY_GUA, HTTPS_PORT, 1000, c1, 12
        ));
        assert_eq!(
            decode_syn_cookie_data6((c1 & 0x3f) as u8, true),
            (7, true, 1220)
        );
        // Tampering ANY bit in `data6` MUST fail MAC verification.
        for bit in 0..6u32 {
            let tampered = c1 ^ (1u32 << bit);
            assert!(
                !verify_syn_cookie_v6(
                    &secret, &PEER_GUA, 54321, &MY_GUA, HTTPS_PORT, 1000, tampered, 10
                ),
                "tampered IPv6 data6 bit {bit} must be rejected"
            );
        }

        // Family isolation + /64 fair-share handshake limit (`MAX_HANDSHAKE_SLOTS_PER_IP` slots)
        for i in 0..MAX_HANDSHAKE_SLOTS_PER_IP {
            let mut peer = PEER_GUA;
            peer[15] = i as u8;
            net.tls[i].state = TCP_ESTABLISHED;
            net.tls[i].tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
            net.tls[i].peer_is_ipv6 = true;
            net.tls[i].peer_ip6 = peer;
            net.tls[i].cycle_age_ticks = (i as u16) + 1;
        }
        net.rebuild_conn_meta();
        // New peer in same /64 MUST evict oldest incomplete handshake (slot MAX_HANDSHAKE_SLOTS_PER_IP - 1)
        let mut peer_new = PEER_GUA;
        peer_new[15] = 0xfe;
        assert_eq!(
            net.find_allocatable_tls_slot_for_ip6(&peer_new),
            Some(MAX_HANDSHAKE_SLOTS_PER_IP - 1)
        );

        // IPv4 lookup MUST NOT match IPv6 slots
        assert_eq!(
            net.find_matching_tls_slot(&[0, 0, 0, 0], 0, HTTPS_PORT),
            None
        );
    });
}

#[test]
fn test_ipv6_prefix96_multi_local_ip_simultaneous_tls_slots() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x3344_5566);
        let secret = [0x5au8; 32];
        net.set_isn_secret(secret);
        net.set_syn_cookie_epoch(42);
        net.ipv6.addr = MY_GUA;
        net.ipv6.prefix_len = 96;
        net.ipv6.addr_valid = true;
        net.ipv6.router_ll = PEER_LL;
        net.ipv6.router_mac = PEER_MAC;
        net.ipv6.router_known = true;

        let mut local_b = MY_GUA;
        local_b[15] = 0x99;
        assert!(net.ipv6.owns_local_ip(&MY_GUA));
        assert!(net.ipv6.owns_local_ip(&local_b));

        // Same peer_ip6 + same peer_port connecting simultaneously to two local /128s in /96.
        let peer_port: u16 = 50001;
        let client_isn_a: u32 = 0x1000_0001;
        let client_isn_b: u32 = 0x2000_0001;
        let mut tx = [0u8; MIN_TX_BUF_LEN];
        let mut frame = [0u8; MIN_TX_BUF_LEN];
        let empty: [u8; 0] = [];
        let blob = uws_content_format::encode(&[]).expect("encode empty content");
        let content = uws_content_format::Content::parse(&blob).expect("empty content");
        let tls_cfg =
            TlsServerConfig::new_self_signed_p384([0x33u8; 48], [0x22u8; 32], [0xbbu8; 32]);

        // 1. SYN to MY_GUA -> SYN-ACK with cookie A
        let syn_a_len = write_tcp_ipv6_frame(
            &mut frame,
            &MY_MAC,
            &PEER_MAC,
            &PEER_GUA,
            &MY_GUA,
            peer_port,
            HTTPS_PORT,
            client_isn_a,
            0,
            TCP_SYN,
            TCP_ADV_WND,
            false,
            &empty,
        );
        let sa_a_len = net
            .handle_frame_https(&content, &tls_cfg, &frame[..syn_a_len], &mut tx)
            .expect("SYN-ACK A");
        assert!(sa_a_len >= 74);
        let cookie_a = read_u32_be(&tx, ETH_HDR_LEN + IPV6_HDR_LEN + 4);
        assert!(verify_syn_cookie_v6(
            &secret,
            &PEER_GUA,
            peer_port,
            &MY_GUA,
            HTTPS_PORT,
            client_isn_a,
            cookie_a,
            42
        ));

        // 2. SYN to local_b -> SYN-ACK with cookie B (distinct local_ip6)
        let syn_b_len = write_tcp_ipv6_frame(
            &mut frame,
            &MY_MAC,
            &PEER_MAC,
            &PEER_GUA,
            &local_b,
            peer_port,
            HTTPS_PORT,
            client_isn_b,
            0,
            TCP_SYN,
            TCP_ADV_WND,
            false,
            &empty,
        );
        let sa_b_len = net
            .handle_frame_https(&content, &tls_cfg, &frame[..syn_b_len], &mut tx)
            .expect("SYN-ACK B");
        assert!(sa_b_len >= 74);
        let cookie_b = read_u32_be(&tx, ETH_HDR_LEN + IPV6_HDR_LEN + 4);
        assert_ne!(cookie_a, cookie_b);

        // 3. Complete both 3-way handshakes -> must allocate TWO distinct slots with matching local_ip6
        let ack_a_len = write_tcp_ipv6_frame(
            &mut frame,
            &MY_MAC,
            &PEER_MAC,
            &PEER_GUA,
            &MY_GUA,
            peer_port,
            HTTPS_PORT,
            seq_add(client_isn_a, 1),
            seq_add(cookie_a, 1),
            TCP_ACK,
            TCP_ADV_WND,
            false,
            &empty,
        );
        let _ = net.handle_frame_https(&content, &tls_cfg, &frame[..ack_a_len], &mut tx);
        let ack_b_len = write_tcp_ipv6_frame(
            &mut frame,
            &MY_MAC,
            &PEER_MAC,
            &PEER_GUA,
            &local_b,
            peer_port,
            HTTPS_PORT,
            seq_add(client_isn_b, 1),
            seq_add(cookie_b, 1),
            TCP_ACK,
            TCP_ADV_WND,
            false,
            &empty,
        );
        let _ = net.handle_frame_https(&content, &tls_cfg, &frame[..ack_b_len], &mut tx);

        let slot_a = net
            .find_matching_tls_slot_v6(&PEER_GUA, &MY_GUA, peer_port, HTTPS_PORT)
            .expect("slot A");
        let slot_b = net
            .find_matching_tls_slot_v6(&PEER_GUA, &local_b, peer_port, HTTPS_PORT)
            .expect("slot B");
        assert_ne!(slot_a, slot_b);
        assert_eq!(net.tls[slot_a].local_ip6, MY_GUA);
        assert_eq!(net.tls[slot_b].local_ip6, local_b);
    });
}

#[test]
fn test_ndp_multicast_ns_secondary_prefix96_and_trailing_garbage_rejection() {
    run_big_stack(|| {
        let mut net = NetState::new(MY_MAC, 0x5566_7788);
        net.ipv6.addr = MY_GUA;
        net.ipv6.addr_valid = true;
        let my_ll = net.ipv6.ll;
        let mut secondary = MY_GUA;
        secondary[13] = 0x12;
        secondary[14] = 0x34;
        secondary[15] = 0x56;
        let sn_sec = solicited_node_multicast(&secondary);
        let sn_sec_mac = solicited_node_mcast_mac(&secondary);
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // 1. With prefix_len == 128, multicast NS for secondary /128 MUST be ignored
        net.ipv6.prefix_len = 128;
        let mns_sec = build_ns_frame(
            &sn_sec_mac,
            &PEER_MAC,
            &PEER_LL,
            &sn_sec,
            &secondary,
            255,
            Some(&PEER_MAC),
            None,
        );
        assert!(net.handle_frame(&mns_sec[..86], &mut tx).is_none());

        // 2. With prefix_len == 96, multicast NS for secondary /128 MUST reply with NA targeting secondary
        net.ipv6.prefix_len = 96;
        let n = net
            .handle_frame(&mns_sec[..86], &mut tx)
            .expect("secondary /96 NA");
        assert_eq!(n, NDP_NA_FRAME_LEN);
        assert_eq!(&tx[0..6], &PEER_MAC);
        assert_eq!(&tx[22..38], &secondary);
        assert_eq!(&tx[62..78], &secondary);
        assert_eq!(read_u32_be(&tx, 58), NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE);

        // 3. 1-byte trailing garbage MUST be rejected on DAD NS, unicast NUD NS, and RA
        let sn_ll = solicited_node_multicast(&my_ll);
        let sn_ll_mac = solicited_node_mcast_mac(&my_ll);

        // 3a. DAD NS with 1 extra trailing byte (icmp_len = 25)
        let mut dad_bad = [0u8; 96];
        write_eth_header(&mut dad_bad, &sn_ll_mac, &PEER_MAC, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut dad_bad,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &[0u8; 16],
            &sn_ll,
            25,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        dad_bad[off] = ICMPV6_TYPE_NS;
        write_ipv6_addr(&mut dad_bad, off + 8, &my_ll);
        dad_bad[off + 24] = 0xaa;
        let csum = ipv6_upper_checksum(
            &[0u8; 16],
            &sn_ll,
            IPV6_PROTO_ICMPV6,
            &dad_bad[off..off + 25],
        );
        write_u16_be(&mut dad_bad, off + 2, csum);
        assert!(net.handle_frame(&dad_bad[..off + 25], &mut tx).is_none());

        // 3b. Unicast NUD NS with 1 extra trailing byte (icmp_len = 25)
        let mut nud_bad = [0u8; 96];
        write_eth_header(&mut nud_bad, &MY_MAC, &PEER_MAC, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut nud_bad,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &PEER_LL,
            &my_ll,
            25,
        );
        nud_bad[off] = ICMPV6_TYPE_NS;
        write_ipv6_addr(&mut nud_bad, off + 8, &my_ll);
        nud_bad[off + 24] = 0xbb;
        let csum =
            ipv6_upper_checksum(&PEER_LL, &my_ll, IPV6_PROTO_ICMPV6, &nud_bad[off..off + 25]);
        write_u16_be(&mut nud_bad, off + 2, csum);
        assert!(net.handle_frame(&nud_bad[..off + 25], &mut tx).is_none());

        // 3c. RA with SLLA + 1 extra trailing byte (icmp_len = 25)
        let mut ra_bad = [0u8; 96];
        write_eth_header(&mut ra_bad, &MAC_ALL_NODES_MCAST, &PEER_MAC, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut ra_bad,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &PEER_LL,
            &IPV6_ALL_NODES_LL,
            25,
        );
        ra_bad[off] = ICMPV6_TYPE_RA;
        write_u16_be(&mut ra_bad, off + 6, 1800);
        ra_bad[off + 16] = NDP_OPT_SLLA;
        ra_bad[off + 17] = 1;
        write_mac(&mut ra_bad, off + 18, &PEER_MAC);
        ra_bad[off + 24] = 0xcc;
        let csum = ipv6_upper_checksum(
            &PEER_LL,
            &IPV6_ALL_NODES_LL,
            IPV6_PROTO_ICMPV6,
            &ra_bad[off..off + 25],
        );
        write_u16_be(&mut ra_bad, off + 2, csum);
        assert!(!net.ipv6.router_known);
        assert!(net.handle_frame(&ra_bad[..off + 25], &mut tx).is_none());
        assert!(!net.ipv6.router_known);
    });
}
