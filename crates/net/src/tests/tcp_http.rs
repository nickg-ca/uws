use super::std;
use uws_content_format::Content;

use super::run_big_stack;
use crate::*;

#[test]
fn tcp_http_end_to_end_and_multisegment() {
    run_big_stack(|| {
        use uws_content_format::{Content, EncodeEntry, encode};

        let big_body = [b'X'; 3000];
        let entries = [
        EncodeEntry {
            path: b"/big.txt",
            headers: b"Content-Type: text/plain; charset=utf-8\r\nETag: \"bigetag\"\r\n",
            identity: &big_body,
            gzip: None,
            br: None,
        },
        EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"idxetag\"\r\nVary: Accept-Encoding\r\n",
            identity: b"<!doctype html><html>ok</html>",
            gzip: None,
            br: Some(b"BR_INDEX"),
        },
    ];
        let blob = encode(&entries).unwrap();
        let content = Content::parse(&blob).unwrap();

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

        // 1. Client sends SYN to port 80.
        let c_isn = 1000u32;
        let syn_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            49152,
            80,
            c_isn,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let r = state
            .handle_frame_http(&content, &rx[..syn_len], &mut tx)
            .expect("SYN|ACK");
        let eth = EthFrame::parse(&tx[..r]).unwrap();
        let ip = Ipv4Packet::parse(eth.payload).unwrap();
        assert_eq!(tcp_ipv4_checksum(&ip.src, &ip.dst, ip.payload), 0);
        let syn_ack = TcpSegment::parse(ip.payload).unwrap();
        assert_eq!(syn_ack.flags, TCP_SYN | TCP_ACK);
        assert_eq!(syn_ack.ack, c_isn + 1);
        let s_isn = syn_ack.seq;

        // 2. Client sends ACK + HTTP GET /big.txt request.
        let http_req = b"GET /big.txt HTTP/1.1\r\nHost: localhost\r\n\r\n";
        let req_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            49152,
            80,
            c_isn + 1,
            s_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            http_req,
        );
        let mut collected = std::vec::Vec::new();
        let r1 = state
            .handle_frame_http(&content, &rx[..req_len], &mut tx)
            .expect("seg 1");
        let seg1 = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg1.seq, s_isn.wrapping_add(1));
        assert_eq!(seg1.payload.len(), TCP_MSS);
        collected.extend_from_slice(seg1.payload);

        // 3. `poll_tcp_tx` streams remaining segments of the 3000-byte response.
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            let seg = TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap();
            collected.extend_from_slice(seg.payload);
        }
        assert!(collected.starts_with(b"HTTP/1.1 200 OK\r\n"));
        assert!(collected.ends_with(&big_body));
        assert_eq!(state.http_requests_served, 1);
        assert_eq!(state.last_http_status, 200);
    });
}

#[test]
fn test_client_tcp_assembler_50k_random_streams_wraparound_and_overlaps() {
    let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    let mut stream = [0u8; 4096];
    let mut out_buf = [0u8; 4096];

    for trial in 0..50_000usize {
        let stream_len = if trial % 25 == 0 {
            0
        } else {
            (next_u64() as usize % 3200) + 1
        };
        for b in &mut stream[..stream_len] {
            *b = (next_u64() & 0xff) as u8;
        }
        // Bias 25% of streams across `u32::MAX` wraparound
        let isn: u32 = if trial % 4 == 0 {
            0xffff_ffffu32.wrapping_sub((next_u64() as u32) % 2048)
        } else {
            next_u64() as u32
        };
        let separate_fin = (next_u64() & 3) == 0 || stream_len == 0;

        // Partition `stream[..stream_len]` into segments `(start_off, end_off, fin)`
        let mut segs: std::vec::Vec<(usize, usize, bool)> = std::vec::Vec::with_capacity(32);
        let mut pos = 0usize;
        while pos < stream_len {
            let max_chunk = (stream_len - pos).min(512);
            let clen = ((next_u64() as usize) % max_chunk) + 1;
            let end = pos + clen;
            let fin = !separate_fin && end == stream_len;
            segs.push((pos, end, fin));
            pos = end;
        }
        if separate_fin {
            segs.push((stream_len, stream_len, true));
        }

        // Inject duplicates, partial RFC 793 §3.3 overlaps, and equal-length non-FIN before FIN
        let base_count = segs.len();
        for idx in 0..base_count {
            let (s, e, fin) = segs[idx];
            let r = next_u64() & 15;
            if r == 0 {
                // Exact duplicate
                segs.push((s, e, fin));
            } else if r == 1 && fin && e > s {
                // Equal-length non-FIN segment arriving before FIN retransmission
                segs.insert(idx, (s, e, false));
            } else if r <= 4 && s > 0 && e > s {
                // Overlapping segment starting earlier in `stream`
                let back = ((next_u64() as usize) % s.min(180)) + 1;
                if (e - (s - back)) <= CLIENT_OOO_MTU {
                    segs.push((s - back, e, fin));
                }
            }
        }

        // Locally shuffle nearby segments (up to window of 6 to exercise >4 OOO slot eviction)
        for idx in 0..segs.len() {
            let span = (segs.len() - idx).min(6);
            let swap_with = idx + ((next_u64() as usize) % span);
            segs.swap(idx, swap_with);
        }

        let mut asm = ClientTcpAssembler::new();
        let mut rcv_nxt = isn;
        let mut out_len = 0usize;
        let mut fin_done = false;

        for &(s, e, fin) in &segs {
            // Randomly drop ~15% of initial delivery attempts
            if (next_u64() % 7) == 0 {
                continue;
            }
            let seg_seq = isn.wrapping_add(s as u32);
            let (_app, fin_now, _ack) = asm.ingest(
                &mut rcv_nxt,
                seg_seq,
                &stream[s..e],
                fin,
                &mut out_buf,
                &mut out_len,
            );
            assert_eq!(
                rcv_nxt,
                isn.wrapping_add(out_len as u32),
                "trial {trial}: rcv_nxt desynchronized from out_len"
            );
            assert_eq!(
                &out_buf[..out_len],
                &stream[..out_len],
                "trial {trial}: prefix corruption at out_len={out_len}"
            );
            if fin_now {
                assert_eq!(
                    out_len, stream_len,
                    "trial {trial}: premature FIN at {out_len} < {stream_len}"
                );
                fin_done = true;
                break;
            }
        }

        // Retransmit from current `rcv_nxt` (simulating TCP RTO recovery for dropped/evicted segments)
        let mut safety = 0usize;
        while !fin_done {
            safety += 1;
            assert!(
                safety <= stream_len + 8,
                "trial {trial}: RTO recovery stalled"
            );
            let cur_off = seq_sub(rcv_nxt, isn) as usize;
            assert!(cur_off <= stream_len);
            // Occasionally start slightly before `cur_off` to test overlapping RTO retransmission
            let back = if cur_off > 0 && (next_u64() & 1) == 0 {
                ((next_u64() as usize) % cur_off.min(64)) + 1
            } else {
                0
            };
            let send_start = cur_off - back;
            let send_end = (cur_off + 384).min(stream_len);
            let fin = send_end == stream_len;
            let (_app, fin_now, _ack) = asm.ingest(
                &mut rcv_nxt,
                isn.wrapping_add(send_start as u32),
                &stream[send_start..send_end],
                fin,
                &mut out_buf,
                &mut out_len,
            );
            assert_eq!(rcv_nxt, isn.wrapping_add(out_len as u32));
            if fin_now {
                fin_done = true;
            }
        }

        assert_eq!(out_len, stream_len, "trial {trial}: final length mismatch");
        assert_eq!(
            &out_buf[..out_len],
            &stream[..stream_len],
            "trial {trial}: reassembled stream mismatch"
        );
    }
}

#[test]
fn test_poll_tcp_retransmit_only_no_duplicates() {
    run_big_stack(|| {
        let mut state = NetState::new([0x52, 0x54, 0x00, 0x12, 0x34, 0x56], 0x1234_5678);
        state.phase = PHASE_BOUND;
        state.ip = [10, 0, 2, 15];
        state.router = [10, 0, 2, 2];
        state.router_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
        state.router_mac_known = true;

        let blob = uws_content_format::encode(&[uws_content_format::EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/plain\r\n",
            identity: b"ok",
            gzip: None,
            br: None,
        }])
        .unwrap();
        let content = Content::parse(&blob).unwrap();
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // 1 stalled slot: poll_tcp_retransmit emits once, poll_tcp_retransmit_only emits 0 more.
        state.tls[0].state = TCP_SYN_RCVD;
        state.tls[0].peer_ip = [10, 0, 2, 100];
        state.tls[0].peer_port = 50000;
        state.tls[0].local_port = 443;
        state.tls[0].iss = 1000;
        state.tls[0].rcv_nxt = 2000;
        state.rebuild_conn_meta();
        assert!(state.poll_tcp_retransmit(&content, &mut tx).is_some());
        let mut rem1 = TLS_POOL_SIZE - 1;
        let opt1 = state.poll_tcp_retransmit_only(&mut rem1, &content, &mut tx);
        assert!(opt1.is_none());
        assert_eq!(rem1, 0);

        // 2 stalled slots: emits both distinct slots without repeating either.
        state.tls[5].state = TCP_SYN_RCVD;
        state.tls[5].peer_ip = [10, 0, 2, 101];
        state.tls[5].peer_port = 50001;
        state.tls[5].local_port = 443;
        state.tls[5].iss = 3000;
        state.tls[5].rcv_nxt = 4000;
        state.rebuild_conn_meta();
        assert!(state.poll_tcp_retransmit(&content, &mut tx).is_some());
        let mut rem2 = TLS_POOL_SIZE - 1;
        let opt2 = state.poll_tcp_retransmit_only(&mut rem2, &content, &mut tx);
        assert!(opt2.is_some());
        let opt3 = state.poll_tcp_retransmit_only(&mut rem2, &content, &mut tx);
        assert!(opt3.is_none());
        assert_eq!(rem2, 0);
    });
}

#[test]
fn test_peer_wnd_flow_control_and_zero_window_probe() {
    run_big_stack(|| {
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
            TlsServerConfig::new_self_signed_p384([0x11u8; 48], [0x22u8; 32], [0x33u8; 32]);

        let mut conn = TlsTcpConn::new();
        conn.accept_syn_cookie(&peer_mac, &peer_ip, 50000, 443, 1000, 2000);
        conn.peer_mss = TCP_MSS as u16;
        conn.hs_len = 6100; // 5 * TCP_MSS (1220)
        conn.tx_len = 6100;
        conn.tx_sent = 0;
        conn.tx_max_sent = 0;
        conn.tx_acked = 0;
        conn.peer_wnd = 2440; // 2 * TCP_MSS

        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // poll_tx emits at most 2 segments (2440 B), then stops at peer_wnd.
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 1, &mut tx)
                .is_some()
        );
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 2, &mut tx)
                .is_some()
        );
        assert_eq!(conn.tx_sent, 2440);
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 3, &mut tx)
                .is_none()
        );

        // RFC 5681 3-dup-ACK fast retransmit: dup-ACKs 1 & 2 stay silent, dup-ACK 3 rewinds &
        // retransmits segment 1, dup-ACK 4 replays segment 2 up to eff_wnd (2440), and dup-ACK 5
        // MUST NOT bypass eff_wnd!
        let dup_ack = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000,
            ack: 1001,
            flags: TCP_ACK,
            window: 2440,
            payload: &[],
        };
        for ip_id in 4..6 {
            let (r, _, _, _) = conn.handle_segment(
                &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, ip_id, &dup_ack, &mut tx,
            );
            assert!(r.is_none());
        }
        let (r3, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 6, &dup_ack, &mut tx,
        );
        assert!(r3.is_some());
        assert_eq!(conn.tx_sent, 1220);
        assert_eq!(conn.tx_max_sent, 2440);
        let (r4, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 7, &dup_ack, &mut tx,
        );
        assert!(r4.is_some());
        assert_eq!(conn.tx_sent, 2440);
        let (r5, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 8, &dup_ack, &mut tx,
        );
        assert!(r5.is_none());
        assert_eq!(conn.tx_sent, 2440);

        // Peer advertises zero window (window == 0): ACK advances tx_acked to 2440,
        // but neither handle_segment_parts nor poll_tx may transmit.
        let zw_ack = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(2440),
            flags: TCP_ACK,
            window: 0,
            payload: &[],
        };
        let (r_zw, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 10, &zw_ack, &mut tx,
        );
        assert!(r_zw.is_none());
        assert_eq!(conn.peer_wnd, 0);
        assert_eq!(conn.tx_acked, 2440);
        assert!(
            conn.poll_tx(&content, &my_mac, &my_ip, 11, &mut tx)
                .is_none()
        );

        // 500ms tick emit_retransmit MUST emit a 1-byte zero-window probe when peer_wnd == 0.
        let probe_len = conn
            .emit_retransmit(&content, &my_mac, &my_ip, 12, &mut tx)
            .expect("zero-window probe must be emitted on retransmit");
        let probe_seg = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..probe_len]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(probe_seg.payload.len(), 1);
        assert_eq!(conn.tx_sent, 2441);

        // Peer reopens window and ACKs the 1-byte probe -> handle_segment resumes streaming.
        let open_ack = TcpSegment {
            src_port: 50000,
            dst_port: 443,
            seq: 2000,
            ack: 1001u32.wrapping_add(2441),
            flags: TCP_ACK,
            window: 65535,
            payload: &[],
        };
        let (r_open, _, _, _) = conn.handle_segment(
            &content, &tls_cfg, 0, &peer_mac, &my_mac, &my_ip, 13, &open_ack, &mut tx,
        );
        assert!(r_open.is_some());
        assert_eq!(conn.peer_wnd, 65535);
    });
}

#[test]
fn test_tcp_close_last_ack_flags_syn_icmp_dhcp_hardening() {
    run_big_stack(|| {
        let my_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
        let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x02];
        let bcast_mac = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
        let mcast_mac = [0x01, 0x00, 0x5e, 0x00, 0x00, 0x01];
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

        let mut state = NetState::new(my_mac, 0x1234_5678);
        state.phase = PHASE_BOUND;
        state.ip = my_ip;
        state.router = [10, 0, 2, 2];
        state.router_mac = peer_mac;
        state.router_mac_known = true;

        let mut rx = [0u8; MIN_TX_BUF_LEN];
        let mut tx = [0u8; MIN_TX_BUF_LEN];

        // 1. Idle FIN transitions to TCP_LAST_ACK and final 4WHS ACK closes cleanly without RST.
        state.tls[0].accept_syn_cookie(&peer_mac, &peer_ip, 52000, 443, 1000, 2000);
        state.tls[0].tls_stage = TLS_STAGE_APP_DATA;
        state.rebuild_conn_meta();
        let fin_frame = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            52000,
            443,
            2000,
            1001,
            TCP_FIN | TCP_ACK,
            65535,
            false,
            &[],
        );
        let r_fin = state
            .handle_frame_https(&content, &tls_cfg, &rx[..fin_frame], &mut tx)
            .expect("idle FIN must elicit FIN|ACK");
        let seg_fin = TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..r_fin]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap();
        assert_eq!(seg_fin.flags, TCP_FIN | TCP_ACK);
        assert_eq!(state.tls[0].state, TCP_LAST_ACK);
        assert!(state.tls[0].fin_sent);

        // Client sends final 4WHS ACK -> slot closes cleanly, NO spurious RST!
        let final_ack = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            52000,
            443,
            2001,
            1002,
            TCP_ACK,
            65535,
            false,
            &[],
        );
        let r_ack = state.handle_frame_https(&content, &tls_cfg, &rx[..final_ack], &mut tx);
        assert!(r_ack.is_none(), "final 4WHS ACK must NOT elicit TCP_RST");
        assert_eq!(state.tls[0].state, TCP_CLOSED);

        // 2. ACK-less segment in TCP_ESTABLISHED is dropped.
        state.tls[1].accept_syn_cookie(&peer_mac, &peer_ip, 52001, 443, 3000, 4000);
        state.rebuild_conn_meta();
        let no_ack = write_tcp_ipv4_frame(
            &mut rx, &my_mac, &peer_mac, &peer_ip, &my_ip, 3, 52001, 443, 4000, 3001, TCP_PSH,
            65535, false, b"abc",
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..no_ack], &mut tx)
                .is_none()
        );
        assert_eq!(state.tls[1].rcv_nxt, 4000);

        // 3. SYN|RST on :443 rejected.
        let syn_rst = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            4,
            52002,
            443,
            100,
            0,
            TCP_SYN | TCP_RST,
            65535,
            false,
            &[],
        );
        assert!(
            state
                .handle_frame_https(&content, &tls_cfg, &rx[..syn_rst], &mut tx)
                .is_none()
        );

        // 4. Non-unicast :443 SYN rejected (bcast dst_mac, mcast src_mac, invalid src_ip).
        for (dst_m, src_m, src_i) in [
            (bcast_mac, peer_mac, peer_ip),
            (my_mac, mcast_mac, peer_ip),
            (my_mac, peer_mac, [0, 0, 0, 0]),
            (my_mac, peer_mac, [255, 255, 255, 255]),
            (my_mac, peer_mac, [224, 0, 0, 1]),
        ] {
            let bad_syn = write_tcp_ipv4_frame(
                &mut rx,
                &dst_m,
                &src_m,
                &src_i,
                &my_ip,
                5,
                52003,
                443,
                100,
                0,
                TCP_SYN,
                65535,
                true,
                &[],
            );
            assert!(
                state
                    .handle_frame_https(&content, &tls_cfg, &rx[..bad_syn], &mut tx)
                    .is_none()
            );
        }

        // 5. Non-unicast ICMP Echo rejected.
        for (dst_m, src_m, src_i) in [
            (bcast_mac, peer_mac, peer_ip),
            (my_mac, mcast_mac, peer_ip),
            (my_mac, peer_mac, [224, 0, 0, 1]),
        ] {
            let n_icmp = write_icmp_echo_request_frame(
                &mut rx, &dst_m, &src_m, &src_i, &my_ip, 6, 1, 1, b"ping",
            )
            .unwrap();
            assert!(state.handle_frame(&rx[..n_icmp], &mut tx).is_none());
        }

        // 6. DHCP_ACK requires PHASE_REQUESTING and non-zero router.
        let build_dhcp_ack = |router: [u8; 4]| -> [u8; 342] {
            let mut f = [0u8; 342];
            write_eth_header(&mut f, &my_mac, &peer_mac, ETHERTYPE_IPV4);
            write_ipv4_header(
                &mut f,
                ETH_HDR_LEN,
                IPV4_PROTO_UDP,
                &[10, 0, 2, 2],
                &my_ip,
                1,
                8 + 300,
            );
            let uoff = ETH_HDR_LEN + IPV4_HDR_LEN;
            write_u16_be(&mut f, uoff, DHCP_SERVER_PORT);
            write_u16_be(&mut f, uoff + 2, DHCP_CLIENT_PORT);
            write_u16_be(&mut f, uoff + 4, 308);
            let doff = uoff + UDP_HDR_LEN;
            f[doff] = 2; // BOOTREPLY
            f[doff + 1] = 1;
            f[doff + 2] = 6;
            write_u32_be(&mut f, doff + 4, 0x1122_3344);
            write_ipv4_addr(&mut f, doff + 16, &my_ip);
            write_mac(&mut f, doff + 28, &my_mac);
            write_u32_be(&mut f, doff + 236, DHCP_MAGIC_COOKIE);
            let opts = [
                53, 1, DHCP_ACK, 54, 4, 10, 0, 2, 2, 1, 4, 255, 255, 255, 0, 3, 4, router[0],
                router[1], router[2], router[3], 6, 4, 10, 0, 2, 3, 26, 2, 0x05, 0xdc, 255,
            ];
            f[doff + 240..doff + 240 + opts.len()].copy_from_slice(&opts);
            f
        };

        let mut dhcp_state = NetState::new(my_mac, 0x1122_3344);
        assert_eq!(dhcp_state.phase, PHASE_DISCOVERING);
        let ack_good = build_dhcp_ack([10, 0, 2, 2]);
        // Rejected in PHASE_DISCOVERING
        assert!(dhcp_state.handle_frame(&ack_good, &mut tx).is_none());
        assert_eq!(dhcp_state.phase, PHASE_DISCOVERING);

        // Rejected in PHASE_REQUESTING when router == 0.0.0.0
        dhcp_state.phase = PHASE_REQUESTING;
        let ack_zero_router = build_dhcp_ack([0, 0, 0, 0]);
        assert!(dhcp_state.handle_frame(&ack_zero_router, &mut tx).is_none());
        assert_eq!(dhcp_state.phase, PHASE_REQUESTING);

        // Accepted in PHASE_REQUESTING with valid router
        let _ = dhcp_state.handle_frame(&ack_good, &mut tx);
        assert_eq!(dhcp_state.phase, PHASE_BOUND);

        // 7. Layout check: verify TlsTcpConn secret offsets & size remain pinned!
        assert_eq!(core::mem::offset_of!(TlsTcpConn, http_req_buf), 0x5f08);
        assert_eq!(
            core::mem::offset_of!(TlsTcpConn, origin_verify_token_buf),
            0x9f08
        );
        assert_eq!(core::mem::offset_of!(TlsTcpConn, keys), 0x9f48);
        assert_eq!(core::mem::size_of::<TlsTcpConn>(), 0xa2d8);
    });
}

#[test]
fn http_req_buf_tail_zero_invariant_and_close() {
    run_big_stack(|| {
        let mut conn = TlsTcpConn::new();
        assert_eq!(conn.http_req_len, 0);
        assert!(conn.http_req_buf.iter().all(|&b| b == 0));

        // Populate two pipelined HTTP requests (68 bytes).
        let req =
            b"GET /a HTTP/1.1\r\nHost: example\r\n\r\nGET /b HTTP/1.1\r\nHost: example\r\n\r\n";
        let req_len = req.len();
        conn.http_req_buf[..req_len].copy_from_slice(req);
        conn.http_req_len = req_len;
        conn.http_req_consumed = 34;

        // Consume first request (34 bytes); remaining bytes shift left, [rem..16384] are all zero.
        conn.consume_http_req(34);
        let rem = req_len - 34;
        assert_eq!(conn.http_req_len, rem);
        assert_eq!(conn.http_req_consumed, 0);
        assert_eq!(&conn.http_req_buf[..rem], &req[34..req_len]);
        assert!(conn.http_req_buf[rem..].iter().all(|&b| b == 0));

        // Consume remaining bytes; entire 16,384 B buffer is zero.
        conn.consume_http_req(rem);
        assert_eq!(conn.http_req_len, 0);
        assert_eq!(conn.http_req_consumed, 0);
        assert!(conn.http_req_buf.iter().all(|&b| b == 0));

        // Populate active request bytes + non-zero rx_buf, then close_and_zeroize():
        // http_req_buf is fully scrubbed while public rx_buf is left untouched with rx_len == 0.
        let req2 = b"GET /secret-path HTTP/1.1\r\nHost: example\r\n\r\n";
        conn.http_req_buf[..req2.len()].copy_from_slice(req2);
        conn.http_req_len = req2.len();
        conn.rx_buf[0] = 0x17;
        conn.rx_len = 1;
        conn.close_and_zeroize();
        assert_eq!(conn.state, TCP_CLOSED);
        assert_eq!(conn.rx_len, 0);
        assert_eq!(conn.http_req_len, 0);
        assert_eq!(conn.rx_buf[0], 0x17);
        assert!(conn.http_req_buf.iter().all(|&b| b == 0));

        // reset_and_zeroize() scrubs even when wf() tail-zero invariant was violated.
        conn.http_req_buf[16383] = 0xaa;
        conn.http_req_len = 0;
        conn.reset_and_zeroize();
        assert_eq!(conn.state, TCP_CLOSED);
        assert_eq!(conn.http_req_len, 0);
        assert!(conn.http_req_buf.iter().all(|&b| b == 0));
    });
}
