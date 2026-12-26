use super::run_big_stack;
use super::std;
use crate::*;

#[test]
fn be_roundtrip_and_checksum() {
    let mut buf = [0u8; 8];
    write_u16_be(&mut buf, 0, 0x1234);
    write_u32_be(&mut buf, 2, 0xdead_beef);
    assert_eq!(read_u16_be(&buf, 0), 0x1234);
    assert_eq!(read_u32_be(&buf, 2), 0xdead_beef);

    // RFC 1071 sample header: checksum over a valid IPv4 header is 0.
    let mut ip = [0u8; 20];
    write_ipv4_header(
        &mut ip,
        0,
        IPV4_PROTO_ICMP,
        &[10, 0, 2, 15],
        &[10, 0, 2, 2],
        42,
        64,
    );
    assert_eq!(internet_checksum(&ip), 0);

    // Verify 8-byte unrolled `internet_checksum` matches reference 16-bit RFC 1071 across all tail lengths 0..=41.
    let mut pattern = [0u8; 41];
    for (i, b) in pattern.iter_mut().enumerate() {
        *b = ((i * 73 + 0xa5) & 0xff) as u8;
    }
    for len in 0..=pattern.len() {
        let slice = &pattern[..len];
        let mut ref_sum: u32 = 0;
        let mut k = 0usize;
        while k + 1 < slice.len() {
            ref_sum += u16::from_be_bytes([slice[k], slice[k + 1]]) as u32;
            k += 2;
        }
        if k < slice.len() {
            ref_sum += (slice[k] as u32) << 8;
        }
        while (ref_sum >> 16) != 0 {
            ref_sum = (ref_sum & 0xffff) + (ref_sum >> 16);
        }
        let expected = !(ref_sum as u16);
        assert_eq!(
            internet_checksum(slice),
            expected,
            "checksum mismatch at len={len}"
        );
    }
}

#[test]
fn arp_roundtrip() {
    let mut frame = [0u8; ARP_FRAME_LEN];
    let dst = [0xff; 6];
    let sha = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let spa = [10, 0, 2, 15];
    let tha = [0; 6];
    let tpa = [10, 0, 2, 2];
    let n = write_arp_frame(
        &mut frame,
        &dst,
        &sha,
        ARP_OP_REQUEST,
        &sha,
        &spa,
        &tha,
        &tpa,
    );
    assert_eq!(n, ARP_FRAME_LEN);
    let eth = EthFrame::parse(&frame[..n]).expect("valid eth");
    assert_eq!(eth.ethertype, ETHERTYPE_ARP);
    assert_eq!(eth.src_mac, sha);
    let arp = ArpPacket::parse(eth.payload).expect("valid arp");
    assert_eq!(arp.oper, ARP_OP_REQUEST);
    assert_eq!(arp.sha, sha);
    assert_eq!(arp.spa, spa);
    assert_eq!(arp.tpa, tpa);
}

#[test]
fn icmp_echo_request_and_reply() {
    let dst_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let src_mac = [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
    let src_ip = [10, 0, 2, 2];
    let dst_ip = [10, 0, 2, 15];
    let payload = b"hello uws ping";

    // Build an incoming Echo Request frame.
    let mut req_frame = [0u8; 128];
    let icmp_len = ICMP_HDR_LEN + payload.len();
    let total = ETH_HDR_LEN + IPV4_HDR_LEN + icmp_len;
    write_eth_header(&mut req_frame, &dst_mac, &src_mac, ETHERTYPE_IPV4);
    write_ipv4_header(
        &mut req_frame,
        ETH_HDR_LEN,
        IPV4_PROTO_ICMP,
        &src_ip,
        &dst_ip,
        7,
        icmp_len,
    );
    let ioff = ETH_HDR_LEN + IPV4_HDR_LEN;
    req_frame[ioff] = ICMP_TYPE_ECHO_REQUEST;
    req_frame[ioff + 1] = 0;
    write_u16_be(&mut req_frame, ioff + 4, 0xbeef);
    write_u16_be(&mut req_frame, ioff + 6, 3);
    req_frame[ioff + 8..total].copy_from_slice(payload);
    let csum = internet_checksum(&req_frame[ioff..total]);
    write_u16_be(&mut req_frame, ioff + 2, csum);

    // Parse Ethernet -> IPv4 -> ICMP Echo Request.
    let eth = EthFrame::parse(&req_frame[..total]).unwrap();
    assert_eq!(eth.ethertype, ETHERTYPE_IPV4);
    let ip = Ipv4Packet::parse(eth.payload).unwrap();
    assert_eq!(ip.proto, IPV4_PROTO_ICMP);
    assert_eq!(ip.src, src_ip);
    assert_eq!(ip.dst, dst_ip);
    let echo = IcmpEcho::parse_request(ip.payload).unwrap();
    assert_eq!(echo.id, 0xbeef);
    assert_eq!(echo.seq, 3);
    assert_eq!(echo.data, payload);

    // Build the Echo Reply frame and verify its headers & checksums.
    let mut reply = [0u8; 128];
    let rlen = write_icmp_echo_reply_frame(
        &mut reply,
        &eth.src_mac,
        &dst_mac,
        &dst_ip,
        &ip.src,
        8,
        &echo,
    )
    .unwrap();
    assert_eq!(rlen, total);
    let reth = EthFrame::parse(&reply[..rlen]).unwrap();
    assert_eq!(reth.dst_mac, src_mac);
    assert_eq!(reth.src_mac, dst_mac);
    let rip = Ipv4Packet::parse(reth.payload).unwrap();
    assert_eq!(rip.src, dst_ip);
    assert_eq!(rip.dst, src_ip);
    assert_eq!(rip.payload[0], ICMP_TYPE_ECHO_REPLY);
    assert_eq!(internet_checksum(rip.payload), 0);
    assert_eq!(&rip.payload[8..], payload);
}

#[test]
fn dhcp_discover_and_offer_parse() {
    let mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x02];
    let xid = 0x1122_3344;
    let mut tx = [0u8; DHCP_TX_FRAME_LEN];
    let n = write_dhcp_client_frame(&mut tx, &mac, xid, DHCP_DISCOVER, &[0; 4], &[0; 4]);
    assert_eq!(n, DHCP_TX_FRAME_LEN);
    let eth = EthFrame::parse(&tx).unwrap();
    let ip = Ipv4Packet::parse(eth.payload).unwrap();
    let udp = UdpPacket::parse(ip.payload).unwrap();
    assert_eq!(udp.src_port, DHCP_CLIENT_PORT);
    assert_eq!(udp.dst_port, DHCP_SERVER_PORT);

    // Construct a GCE-style DHCP ACK (/32 subnet mask + off-link router + MTU 1460).
    let mut rx = [0u8; 300];
    rx[0] = 2; // BOOTREPLY
    rx[1] = 1;
    rx[2] = 6;
    write_u32_be(&mut rx, 4, xid);
    write_ipv4_addr(&mut rx, 16, &[10, 128, 0, 2]);
    write_mac(&mut rx, 28, &mac);
    write_u32_be(&mut rx, 236, DHCP_MAGIC_COOKIE);
    let opts = [
        53, 1, DHCP_ACK, // Message Type = ACK
        54, 4, 169, 254, 169, 254, // Server ID
        1, 4, 255, 255, 255, 255, // /32 Subnet Mask (GCE)
        3, 4, 10, 128, 0, 1, // Router
        6, 4, 169, 254, 169, 254, // DNS
        26, 2, 0x05, 0xb4, // MTU = 1460
        255,
    ];
    rx[240..240 + opts.len()].copy_from_slice(&opts);
    let lease = parse_dhcp_reply(&rx, xid, &mac).expect("valid dhcp ack");
    assert_eq!(lease.msg_type, DHCP_ACK);
    assert_eq!(lease.yiaddr, [10, 128, 0, 2]);
    assert_eq!(lease.subnet_mask, [255, 255, 255, 255]);
    assert_eq!(lease.router, [10, 128, 0, 1]);
    assert_eq!(lease.mtu, 1460);
    assert_eq!(lease.lease_secs, 86_400);
}

#[test]
fn dhcp_option51_and_bound_renewal_roundtrip() {
    run_big_stack(|| {
        let my_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x02];
        let gw_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x01];
        let my_ip = [10, 128, 0, 2];
        let gw_ip = [10, 128, 0, 1];
        let srv_ip = [169, 254, 169, 254];
        let xid = 0x5566_7799;

        // Parse Option 51 across 0 (default), 10 (clamped to 60), 3600, and infinite (u32::MAX).
        let parse_with_lease = |opt51: Option<u32>| -> u32 {
            let mut rx = [0u8; 300];
            rx[0] = 2;
            rx[1] = 1;
            rx[2] = 6;
            write_u32_be(&mut rx, 4, xid);
            write_ipv4_addr(&mut rx, 16, &my_ip);
            write_mac(&mut rx, 28, &my_mac);
            write_u32_be(&mut rx, 236, DHCP_MAGIC_COOKIE);
            let mut off = 240;
            rx[off..off + 3].copy_from_slice(&[53, 1, DHCP_ACK]);
            off += 3;
            if let Some(secs) = opt51 {
                rx[off] = 51;
                rx[off + 1] = 4;
                write_u32_be(&mut rx, off + 2, secs);
                off += 6;
            }
            rx[off] = 255;
            parse_dhcp_reply(&rx, xid, &my_mac)
                .expect("valid dhcp ack")
                .lease_secs
        };
        assert_eq!(parse_with_lease(None), 86_400);
        assert_eq!(parse_with_lease(Some(0)), 86_400);
        assert_eq!(parse_with_lease(Some(10)), 60);
        assert_eq!(parse_with_lease(Some(3600)), 3600);
        assert_eq!(parse_with_lease(Some(u32::MAX)), u32::MAX);

        // End-to-end PHASE_BOUND renewal (unicast T1 -> broadcast T2 -> DHCPACK refresh).
        let mut state = NetState::new(my_mac, xid);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.subnet_mask = [255, 255, 255, 255];
        state.router = gw_ip;
        state.router_mac = gw_mac;
        state.router_mac_known = true;
        state.dns = srv_ip;
        state.server_id = srv_ip;
        state.dhcp_lease_secs = 3600;
        let gen0 = state.dhcp_lease_gen;
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // T1 unicast renew
        let n1 = state
            .write_dhcp_renew(&mut tx, false)
            .expect("unicast renew");
        assert_eq!(n1, DHCP_TX_FRAME_LEN);
        let eth1 = EthFrame::parse(&tx[..n1]).unwrap();
        assert_eq!(eth1.dst_mac, gw_mac);
        let ip1 = Ipv4Packet::parse(eth1.payload).unwrap();
        assert_eq!(ip1.src, my_ip);
        assert_eq!(ip1.dst, srv_ip);
        assert!(udp_ipv4_checksum_valid(&ip1.src, &ip1.dst, ip1.payload));
        let udp1 = UdpPacket::parse(ip1.payload).unwrap();
        assert_eq!(read_ipv4_addr(udp1.payload, 12), my_ip); // ciaddr
        assert_eq!(read_u16_be(udp1.payload, 10), 0); // unicast flags
        assert_eq!(udp1.payload[249], 255); // no opt 50/54

        // T2 broadcast rebind
        let n2 = state
            .write_dhcp_renew(&mut tx, true)
            .expect("broadcast rebind");
        assert_eq!(n2, DHCP_TX_FRAME_LEN);
        let eth2 = EthFrame::parse(&tx[..n2]).unwrap();
        assert_eq!(eth2.dst_mac, [0xff; 6]);
        let ip2 = Ipv4Packet::parse(eth2.payload).unwrap();
        assert_eq!(ip2.dst, [255, 255, 255, 255]);
        let udp2 = UdpPacket::parse(ip2.payload).unwrap();
        assert_eq!(read_u16_be(udp2.payload, 10), 0x8000); // broadcast flag

        // Matching DHCPACK refreshes lease_secs and bumps dhcp_lease_gen while keeping router_mac_known.
        let build_ack =
            |src_ip: [u8; 4], server_id: [u8; 4], router: [u8; 4], lease: u32| -> [u8; 342] {
                let mut f = [0u8; 342];
                write_eth_header(&mut f, &my_mac, &gw_mac, ETHERTYPE_IPV4);
                write_ipv4_header(
                    &mut f,
                    ETH_HDR_LEN,
                    IPV4_PROTO_UDP,
                    &src_ip,
                    &my_ip,
                    1,
                    8 + 300,
                );
                let uoff = ETH_HDR_LEN + IPV4_HDR_LEN;
                write_u16_be(&mut f, uoff, DHCP_SERVER_PORT);
                write_u16_be(&mut f, uoff + 2, DHCP_CLIENT_PORT);
                write_u16_be(&mut f, uoff + 4, 308);
                let doff = uoff + UDP_HDR_LEN;
                f[doff] = 2;
                f[doff + 1] = 1;
                f[doff + 2] = 6;
                write_u32_be(&mut f, doff + 4, xid);
                write_ipv4_addr(&mut f, doff + 16, &my_ip);
                write_mac(&mut f, doff + 28, &my_mac);
                write_u32_be(&mut f, doff + 236, DHCP_MAGIC_COOKIE);
                let mut opts = [0u8; 38];
                opts[0..3].copy_from_slice(&[53, 1, DHCP_ACK]);
                opts[3..5].copy_from_slice(&[54, 4]);
                opts[5..9].copy_from_slice(&server_id);
                opts[9..15].copy_from_slice(&[1, 4, 255, 255, 255, 255]);
                opts[15..17].copy_from_slice(&[3, 4]);
                opts[17..21].copy_from_slice(&router);
                opts[21..27].copy_from_slice(&[6, 4, 169, 254, 169, 254]);
                opts[27..29].copy_from_slice(&[51, 4]);
                opts[29..33].copy_from_slice(&lease.to_be_bytes());
                opts[33] = 255;
                f[doff + 240..doff + 240 + 34].copy_from_slice(&opts[..34]);
                f
            };

        // Rogue server attempting to change router must be ignored.
        let rogue_ack = build_ack(
            [198, 51, 100, 99],
            [198, 51, 100, 99],
            [198, 51, 100, 1],
            7200,
        );
        assert_eq!(state.handle_frame(&rogue_ack, &mut tx), None);
        assert_eq!(state.router, gw_ip);
        assert_eq!(state.dhcp_lease_secs, 3600);
        assert_eq!(state.dhcp_lease_gen, gen0);

        // Valid renewal ACK from server_id updates lease_secs and increments dhcp_lease_gen.
        let renew_ack = build_ack(srv_ip, srv_ip, gw_ip, 7200);
        assert_eq!(state.handle_frame(&renew_ack, &mut tx), None);
        assert_eq!(state.dhcp_lease_secs, 7200);
        assert_eq!(state.dhcp_lease_gen, gen0.wrapping_add(1));
        assert!(state.router_mac_known);
        assert_eq!(state.router_mac, gw_mac);
    });
}

#[test]
fn net_state_machine_end_to_end() {
    run_big_stack(|| {
        let my_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x02];
        let gw_mac = [0x42, 0x01, 0x0a, 0x80, 0x00, 0x01];
        let my_ip = [10, 128, 0, 2];
        let gw_ip = [10, 128, 0, 1];
        let xid = 0x5566_7788;
        let mut state = NetState::new(my_mac, xid);
        let mut tx = [0u8; 1514];

        // 1. Send DISCOVER.
        let n = state.write_discover(&mut tx);
        assert_eq!(n, DHCP_TX_FRAME_LEN);
        assert_eq!(state.phase, PHASE_DISCOVERING);

        // 2. Receive DHCP OFFER -> expect DHCP REQUEST.
        let build_dhcp_frame = |msg_type: u8| -> [u8; 342] {
            let mut f = [0u8; 342];
            write_eth_header(&mut f, &my_mac, &gw_mac, ETHERTYPE_IPV4);
            write_ipv4_header(
                &mut f,
                ETH_HDR_LEN,
                IPV4_PROTO_UDP,
                &gw_ip,
                &my_ip,
                1,
                8 + 300,
            );
            let uoff = ETH_HDR_LEN + IPV4_HDR_LEN;
            write_u16_be(&mut f, uoff, DHCP_SERVER_PORT);
            write_u16_be(&mut f, uoff + 2, DHCP_CLIENT_PORT);
            write_u16_be(&mut f, uoff + 4, 308);
            let doff = uoff + UDP_HDR_LEN;
            f[doff] = 2;
            f[doff + 1] = 1;
            f[doff + 2] = 6;
            write_u32_be(&mut f, doff + 4, xid);
            write_ipv4_addr(&mut f, doff + 16, &my_ip);
            write_mac(&mut f, doff + 28, &my_mac);
            write_u32_be(&mut f, doff + 236, DHCP_MAGIC_COOKIE);
            let opts = [
                53, 1, msg_type, 54, 4, 169, 254, 169, 254, 1, 4, 255, 255, 255, 255, 3, 4, 10,
                128, 0, 1, 6, 4, 169, 254, 169, 254, 26, 2, 0x05, 0xb4, 255,
            ];
            f[doff + 240..doff + 240 + opts.len()].copy_from_slice(&opts);
            f
        };

        let offer = build_dhcp_frame(DHCP_OFFER);
        let r = state.handle_frame(&offer, &mut tx);
        assert_eq!(r, Some(DHCP_TX_FRAME_LEN));
        assert_eq!(state.phase, PHASE_REQUESTING);

        // 3. Receive DHCP ACK -> state becomes BOUND and router MAC is learned.
        let ack = build_dhcp_frame(DHCP_ACK);
        let r = state.handle_frame(&ack, &mut tx);
        assert_eq!(r, None);
        assert_eq!(state.phase, PHASE_BOUND);
        assert_eq!(state.ip, my_ip);
        assert_eq!(state.router, gw_ip);
        assert!(state.router_mac_known);
        assert_eq!(state.router_mac, gw_mac);

        // 4. Receive ARP Request for our IP -> expect 42-byte ARP Reply.
        let mut arp_req = [0u8; ARP_FRAME_LEN];
        write_arp_frame(
            &mut arp_req,
            &[0xff; 6],
            &gw_mac,
            ARP_OP_REQUEST,
            &gw_mac,
            &gw_ip,
            &[0; 6],
            &my_ip,
        );
        let r = state.handle_frame(&arp_req, &mut tx).expect("arp reply");
        assert_eq!(r, ARP_FRAME_LEN);
        assert_eq!(state.arp_replies_sent, 1);

        // 5. Receive ICMP Echo Request -> expect ICMP Echo Reply.
        let mut ping_req = [0u8; 98];
        let plen = write_icmp_echo_request_frame(
            &mut ping_req,
            &my_mac,
            &gw_mac,
            &[203, 0, 113, 9],
            &my_ip,
            99,
            0x1234,
            1,
            b"ping-from-internet",
        )
        .unwrap();
        let r = state
            .handle_frame(&ping_req[..plen], &mut tx)
            .expect("icmp echo reply");
        assert_eq!(r, plen);
        assert_eq!(state.icmp_echo_replies_sent, 1);
        let eth = EthFrame::parse(&tx[..r]).unwrap();
        assert_eq!(eth.dst_mac, gw_mac);
        let ip = Ipv4Packet::parse(eth.payload).unwrap();
        assert_eq!(ip.src, my_ip);
        assert_eq!(ip.dst, [203, 0, 113, 9]);
        assert_eq!(ip.payload[0], ICMP_TYPE_ECHO_REPLY);
        assert_eq!(internet_checksum(ip.payload), 0);
    });
}

#[test]
fn dns_a_query_and_response_roundtrip() {
    let mut tx = [0u8; 1514];
    let dst_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x03];
    let src_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let src_ip = [10, 0, 2, 15];
    let dns_ip = [169, 254, 169, 254];
    let tx_id = 0xabcd;

    let frame_len = write_dns_a_query_frame(
        &mut tx,
        &dst_mac,
        &src_mac,
        &src_ip,
        &dns_ip,
        42,
        53000,
        tx_id,
        b"secretmanager.googleapis.com",
    )
    .expect("DNS query frame");

    let eth = EthFrame::parse(&tx[..frame_len]).unwrap();
    let ip = Ipv4Packet::parse(eth.payload).unwrap();
    assert_eq!(ip.proto, IPV4_PROTO_UDP);
    assert_eq!(udp_ipv4_checksum(&ip.src, &ip.dst, ip.payload), 0xffff);
    let udp = UdpPacket::parse(ip.payload).unwrap();
    assert_eq!(udp.dst_port, 53);

    // Construct a synthetic DNS A response echoing the question + 1 compressed A record
    let mut resp = std::vec::Vec::from(udp.payload);
    resp[2] = 0x81; // QR=1, RD=1
    resp[3] = 0x80; // RA=1, RCODE=0
    resp[6] = 0x00;
    resp[7] = 0x01; // ANCOUNT = 1
    // Answer RR: pointer 0xc00c, TYPE=1, CLASS=1, TTL=300, RDLENGTH=4, RDATA=142.250.190.42
    resp.extend_from_slice(&[
        0xc0, 0x0c, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x01, 0x2c, 0x00, 0x04, 142, 250, 190, 42,
    ]);
    let resolved = parse_dns_a_response(&resp, tx_id, b"secretmanager.googleapis.com")
        .expect("parse DNS A response");
    assert_eq!(resolved, [142, 250, 190, 42]);
    assert_eq!(
        parse_dns_a_response(&resp, tx_id, b"evil.example.com"),
        None
    );

    // Multi-hop CNAME + A response (matching Let's Encrypt / Cloudflare DNSSEC AD=1 response)
    let cname_qlen = write_dns_a_query_frame(
        &mut tx,
        &dst_mac,
        &src_mac,
        &src_ip,
        &dns_ip,
        43,
        53001,
        0x4242,
        b"acme-staging-v02.api.letsencrypt.org",
    )
    .expect("ACME DNS query frame");
    let udp2 = UdpPacket::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..cname_qlen]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap();
    let mut cname_resp = std::vec::Vec::from(udp2.payload);
    cname_resp[2] = 0x81; // QR=1, RD=1
    cname_resp[3] = 0xa0; // RA=1, AD=1 (DNSSEC), RCODE=0
    cname_resp[6] = 0x00;
    cname_resp[7] = 0x03; // ANCOUNT = 3 (CNAME -> CNAME -> A)
    cname_resp[10] = 0x00;
    cname_resp[11] = 0x01; // ARCOUNT = 1
    // Answer 1: 0xc00c -> CNAME (TYPE=5, CLASS=1) "staging.api.letsencrypt.org."
    let rdata1 = b"\x07staging\x03api\x0bletsencrypt\x03org\x00";
    cname_resp.extend_from_slice(&[0xc0, 0x0c, 0x00, 0x05, 0x00, 0x01, 0x00, 0x00, 0x1c, 0x20]);
    cname_resp.extend_from_slice(&(rdata1.len() as u16).to_be_bytes());
    let cname1_target_off = cname_resp.len() as u16;
    cname_resp.extend_from_slice(rdata1);
    // Answer 2: pointer to Answer 1 target -> CNAME "edge.pacloudflare.com."
    let rdata2 = b"\x04edge\x0cpacloudflare\x03com\x00";
    cname_resp.extend_from_slice(&[
        0xc0 | ((cname1_target_off >> 8) as u8),
        (cname1_target_off & 0xff) as u8,
        0x00,
        0x05,
        0x00,
        0x01,
        0x00,
        0x00,
        0x01,
        0x2c,
    ]);
    cname_resp.extend_from_slice(&(rdata2.len() as u16).to_be_bytes());
    let cname2_target_off = cname_resp.len() as u16;
    cname_resp.extend_from_slice(rdata2);
    // Answer 3: pointer to Answer 2 target -> A (TYPE=1, CLASS=1) 172.65.46.172
    cname_resp.extend_from_slice(&[
        0xc0 | ((cname2_target_off >> 8) as u8),
        (cname2_target_off & 0xff) as u8,
        0x00,
        0x01,
        0x00,
        0x01,
        0x00,
        0x00,
        0x01,
        0x2c,
        0x00,
        0x04,
        172,
        65,
        46,
        172,
    ]);
    // Trailing EDNS0 OPT record in Additional section
    cname_resp.extend_from_slice(&[
        0x00, 0x00, 0x29, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    ]);
    assert_eq!(
        parse_dns_a_response(&cname_resp, 0x4242, b"acme-staging-v02.api.letsencrypt.org"),
        Some([172, 65, 46, 172])
    );
}

#[test]
fn virtio_hdr_len_validation() {
    assert!(!validate_virtio_hdr_len(0));
    assert!(!validate_virtio_hdr_len(9));
    assert!(validate_virtio_hdr_len(VIRTIO_MIN_HDR_LEN));
    assert!(validate_virtio_hdr_len(11));
    assert!(validate_virtio_hdr_len(VIRTIO_MAX_HDR_LEN));
    assert!(!validate_virtio_hdr_len(13));
    assert!(!validate_virtio_hdr_len(usize::MAX));
}

#[test]
fn virtio_queue_layout_validation() {
    // Positive cases: min modern (1), legacy chain_hdr (2), QEMU modern cap (256), max (4096).
    assert!(validate_virtio_queue_layout(1, 16, 4096, 1));
    assert!(validate_virtio_queue_layout(2, 32, 4096, 2));
    assert!(validate_virtio_queue_layout(256, 4096, 8192, 1));
    assert!(validate_virtio_queue_layout(
        VIRTIO_MAX_QUEUE_SIZE,
        VIRTIO_MAX_AVAIL_OFF,
        77_824,
        1
    ));
    assert!(validate_virtio_queue_layout(
        VIRTIO_MAX_QUEUE_SIZE,
        VIRTIO_MAX_AVAIL_OFF,
        VIRTIO_MAX_USED_OFF,
        1
    ));

    // Invalid min_size / size bounds.
    assert!(!validate_virtio_queue_layout(1, 16, 4096, 0));
    assert!(!validate_virtio_queue_layout(0, 0, 4096, 1));
    assert!(!validate_virtio_queue_layout(4097, 16 * 4097, 81_920, 1));
    // Legacy `chain_hdr` requires `min_size = 2`, rejecting `qsize = 1`.
    assert!(!validate_virtio_queue_layout(1, 16, 4096, 2));

    // Invalid avail_off / used_off alignment, overlap, and upper bounds.
    assert!(!validate_virtio_queue_layout(256, 4095, 8192, 1));
    assert!(!validate_virtio_queue_layout(256, 4097, 8192, 1));
    assert!(!validate_virtio_queue_layout(256, 4096, 4096, 1));
    assert!(!validate_virtio_queue_layout(256, 4096, 8190, 1));
    assert!(!validate_virtio_queue_layout(256, 4096, 86_016, 1));
    assert!(!validate_virtio_queue_layout(
        VIRTIO_MAX_QUEUE_SIZE,
        VIRTIO_MAX_AVAIL_OFF,
        73_728,
        1
    ));
}

#[test]
fn virtio_modern_notify_validation() {
    // Valid baseline & boundary cases.
    assert!(validate_virtio_modern_notify(
        0xfe00_3000,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        1
    ));
    assert!(validate_virtio_modern_notify(
        4096,
        2,
        VIRTIO_NOTIFY_MAP_BYTES,
        0,
        u16::MAX,
        u16::MAX
    ));
    assert!(validate_virtio_modern_notify(
        0xfe00_0000,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        VIRTIO_MAX_NOTIFY_MULT,
        255,
        255
    ));
    assert!(validate_virtio_modern_notify(
        0xfe00_0000,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        2,
        2047,
        0
    ));
    assert!(validate_virtio_modern_notify(
        0xfe00_0000,
        18,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        4
    ));
    assert!(validate_virtio_modern_notify(
        usize::MAX - VIRTIO_NOTIFY_MAP_BYTES,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        1
    ));

    // Invalid base address / wraparound / mapped_len / cap_len / mult.
    assert!(!validate_virtio_modern_notify(
        0,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        4095,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        usize::MAX - VIRTIO_NOTIFY_MAP_BYTES + 1,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_3000,
        4096,
        4095,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_3000,
        4096,
        8192,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_3000,
        4096,
        2 * 1024 * 1024,
        4,
        0,
        1
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_3000,
        1,
        VIRTIO_NOTIFY_MAP_BYTES,
        0,
        0,
        0
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_3000,
        4096,
        VIRTIO_NOTIFY_MAP_BYTES,
        17,
        0,
        1
    ));

    // RX / TX notify offsets exceeding `mapped_len = 4096` or `cap_len`.
    assert!(!validate_virtio_modern_notify(
        0xfe00_0000,
        8192,
        VIRTIO_NOTIFY_MAP_BYTES,
        16,
        256,
        0
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_0000,
        8192,
        VIRTIO_NOTIFY_MAP_BYTES,
        16,
        0,
        256
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_0000,
        16,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        4,
        0
    ));
    assert!(!validate_virtio_modern_notify(
        0xfe00_0000,
        16,
        VIRTIO_NOTIFY_MAP_BYTES,
        4,
        0,
        4
    ));
}

#[test]
fn test_inbound_tcp_udp_checksum_validation() {
    let src_ip = [10, 0, 2, 2];
    let dst_ip = [10, 0, 2, 15];

    // Valid UDP packet (8-byte header + 4-byte payload)
    let mut udp = [0u8; 12];
    write_u16_be(&mut udp, 0, 67);
    write_u16_be(&mut udp, 2, 68);
    write_u16_be(&mut udp, 4, 12);
    udp[8..12].copy_from_slice(b"test");
    let csum = udp_ipv4_checksum(&src_ip, &dst_ip, &udp);
    write_u16_be(&mut udp, 6, csum);
    assert!(udp_ipv4_checksum_valid(&src_ip, &dst_ip, &udp));

    // Corrupt nonzero UDP checksum -> rejected
    let mut bad_udp = udp;
    bad_udp[7] ^= 0x01;
    assert!(!udp_ipv4_checksum_valid(&src_ip, &dst_ip, &bad_udp));

    // UDP checksum 0x0000 (omitted per RFC 768) -> accepted
    let mut zero_udp = udp;
    zero_udp[6] = 0;
    zero_udp[7] = 0;
    assert!(udp_ipv4_checksum_valid(&src_ip, &dst_ip, &zero_udp));

    // Valid TCP segment (20-byte header)
    let mut tcp = [0u8; 20];
    write_u16_be(&mut tcp, 0, 12345);
    write_u16_be(&mut tcp, 2, 443);
    tcp[12] = 5 << 4;
    tcp[13] = TCP_SYN;
    write_u16_be(&mut tcp, 14, 65535);
    let tsum = tcp_ipv4_checksum(&src_ip, &dst_ip, &tcp);
    write_u16_be(&mut tcp, 16, tsum);
    assert!(tcp_ipv4_checksum_valid(&src_ip, &dst_ip, &tcp));

    // Corrupt TCP checksum -> rejected
    let mut bad_tcp = tcp;
    bad_tcp[17] ^= 0x01;
    assert!(!tcp_ipv4_checksum_valid(&src_ip, &dst_ip, &bad_tcp));
}

#[test]
fn test_dns_question_matches_hostname() {
    // DNS header (12 bytes) + QNAME "\x04ACME\x07Example\x03COM\x00" + QTYPE(1) + QCLASS(1)
    let pkt: [u8; 34] = [
        0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, b'A', b'C',
        b'M', b'E', 0x07, b'E', b'x', b'a', b'm', b'p', b'l', b'e', 0x03, b'C', b'O', b'M', 0x00,
        0x00, 0x01, 0x00, 0x01,
    ];
    assert!(dns_question_matches_hostname(&pkt, b"acme.example.com"));
    assert!(!dns_question_matches_hostname(&pkt, b"other.example.com"));

    // Wrong QTYPE (AAAA = 28)
    let mut bad_qtype = pkt;
    bad_qtype[31] = 28;
    assert!(!dns_question_matches_hostname(
        &bad_qtype,
        b"acme.example.com"
    ));

    // qdcount == 0
    let mut zero_qd = pkt;
    zero_qd[5] = 0;
    assert!(!dns_question_matches_hostname(
        &zero_qd,
        b"acme.example.com"
    ));

    // Compressed QNAME pointer
    let comp: [u8; 18] = [
        0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc0, 0x0c, 0x00,
        0x01, 0x00, 0x01,
    ];
    assert!(!dns_question_matches_hostname(&comp, b"acme.example.com"));

    // qdcount == 2 -> rejected (prevents unverified second question smuggling)
    let mut two_qd = pkt;
    two_qd[5] = 2;
    assert!(!dns_question_matches_hostname(&two_qd, b"acme.example.com"));
}

#[test]
fn test_parse_dns_a_response_hardening() {
    let tx_id = 0x5678u16;
    let base_resp = |flags: u16, qdcount: u16, ip: [u8; 4]| -> std::vec::Vec<u8> {
        let mut pkt = std::vec::Vec::new();
        pkt.extend_from_slice(&tx_id.to_be_bytes());
        pkt.extend_from_slice(&flags.to_be_bytes());
        pkt.extend_from_slice(&qdcount.to_be_bytes());
        pkt.extend_from_slice(&1u16.to_be_bytes()); // ANCOUNT=1
        pkt.extend_from_slice(&0u16.to_be_bytes());
        pkt.extend_from_slice(&0u16.to_be_bytes());
        // Question: example.com A IN
        pkt.extend_from_slice(b"\x07example\x03com\x00\x00\x01\x00\x01");
        // Answer: ptr 0xc00c, A IN, TTL 60, RDLEN 4, ip
        pkt.extend_from_slice(&[0xc0, 0x0c, 0x00, 0x01, 0x00, 0x01, 0, 0, 0, 60, 0, 4]);
        pkt.extend_from_slice(&ip);
        pkt
    };
    let good = base_resp(0x8180, 1, [10, 0, 2, 20]);
    assert_eq!(
        parse_dns_a_response(&good, tx_id, b"example.com"),
        Some([10, 0, 2, 20])
    );
    // Truncated (TC=1) -> rejected
    assert_eq!(
        parse_dns_a_response(&base_resp(0x8380, 1, [10, 0, 2, 20]), tx_id, b"example.com"),
        None
    );
    // Non-QUERY opcode (OPCODE=1) -> rejected
    assert_eq!(
        parse_dns_a_response(&base_resp(0x8980, 1, [10, 0, 2, 20]), tx_id, b"example.com"),
        None
    );
    // QDCOUNT == 2 -> rejected
    assert_eq!(
        parse_dns_a_response(&base_resp(0x8180, 2, [10, 0, 2, 20]), tx_id, b"example.com"),
        None
    );
    // Special/non-unicast A records -> rejected
    for bad_ip in [
        [0, 0, 0, 0],
        [127, 0, 0, 1],
        [169, 254, 169, 254],
        [224, 0, 0, 1],
        [255, 255, 255, 255],
    ] {
        assert_eq!(
            parse_dns_a_response(&base_resp(0x8180, 1, bad_ip), tx_id, b"example.com"),
            None,
            "should reject special IP {bad_ip:?}"
        );
    }
}
