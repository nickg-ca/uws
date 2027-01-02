//! Adversarial state-machine attack suite and protocol-state-guided mutation fuzzer for `uws`.
//!
//! Exercises every untrusted network, TLS 1.3, X.509, HTTP/1.1, content-table, client TCP
//! reassembly, and ACME parser and state machine in-process at native release speed with zero
//! external dependencies, retaining mutated inputs that reach novel protocol/parser state tuples.

use std::collections::HashSet;
use std::time::Instant;

use uws_content_format::{Content, EncodeEntry, encode};
use uws_gcp_codecs::{
    base64_decode_strict_ct, cert_entries_contain_staging_ca, encode_tls_secret_bundle_v2,
    http_copy_body_from_desc, http_deframe_ct, json_extract_string_field_ct,
    parse_tls_secret_bundle_v2, validate_tls_secret_bundle_hdr_v2_ct,
};
use uws_http::{
    MAX_HEADER_BYTES, PARSE_INCOMPLETE, PARSE_OK, parse_request, plan_cached_response,
    plan_cached_response_authenticated,
};
use uws_net::{
    ARP_OP_REQUEST, ClientTcpAssembler, DHCPV6_ADVERTISE, DHCPV6_CLIENT_PORT, DHCPV6_IAID,
    DHCPV6_OPT_CLIENTID, DHCPV6_OPT_IA_NA, DHCPV6_OPT_IAADDR, DHCPV6_OPT_SERVERID, DHCPV6_REPLY,
    DHCPV6_SERVER_PORT, ETH_HDR_LEN, ETHERTYPE_IPV6, EthFrame, HTTPS_PORT,
    ICMPV6_TYPE_ECHO_REQUEST, ICMPV6_TYPE_NS, ICMPV6_TYPE_RA, IPV4_PROTO_ICMP, IPV4_PROTO_UDP,
    IPV6_ALL_NODES_LL, IPV6_HDR_LEN, IPV6_PROTO_ICMPV6, Ipv4Packet, Ipv6Packet,
    MAC_ALL_NODES_MCAST, MIN_TX_BUF_LEN, NDP_OPT_SLLA, NetState, PHASE_BOUND, TCP_ACK, TCP_FIN,
    TCP_PSH, TCP_RST, TCP_SYN, TlsServerConfig, derive_eui64_link_local, internet_checksum,
    ipv6_upper_checksum, parse_dhcpv6_reply, parse_icmpv6_ra, seq_add, solicited_node_mcast_mac,
    solicited_node_multicast, udp_ipv6_checksum, write_arp_frame, write_eth_header,
    write_ipv4_header, write_ipv6_addr, write_ipv6_header, write_mac, write_tcp_ipv4_frame,
    write_tcp_ipv6_frame, write_u16_be, write_u32_be,
};
use uws_tls::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256};
use uws_tls::p256::p256_ecdsa_verify_der;
use uws_tls::p384::{build_self_signed_p384_cert_der, p384_ecdsa_sign_der, p384_keygen_from_seed};
use uws_tls::sha256::{Sha256, hkdf_expand_label, hmac_sha256, sha256};
use uws_tls::x509::{
    p384_ecdsa_verify_der, rsa_pss_sha256_verify, sha384, verify_tls13_server_cert_and_cv,
    x509_extract_not_after_unix, x509_parse_cert,
};
use uws_tls::x25519::x25519_basepoint;
use uws_tls::{
    DEFAULT_TICKET_LIFETIME_SECS, STATELESS_TICKET_LEN, TLS_CERT_KEY_P384,
    TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE, TLS_HS_FINISHED,
    Tls13ResumableSessionKeys, build_client_hello_record,
    build_server_handshake_flight_resumable_into, check_record_complete, decrypt_tls13_record,
    derive_client_handshake_keys, derive_traffic_keys, encode_tls13_cert_chain_entries,
    encrypt_tls13_record, open_resumption_ticket, parse_client_hello_record,
    parse_server_hello_record, seal_resumption_ticket, verify_client_finished_and_issue_ticket,
    verify_psk_binder_ct, verify_server_finished_and_derive_app_keys,
};

type Result<T = ()> = std::result::Result<T, String>;

const DEFAULT_SEED: u64 = 0x5557_535f_4655_5a5a;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { DEFAULT_SEED } else { seed })
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_u8(&mut self) -> u8 {
        self.next_u64() as u8
    }

    #[inline]
    fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i + 8 <= buf.len() {
            buf[i..i + 8].copy_from_slice(&self.next_u64().to_le_bytes());
            i += 8;
        }
        while i < buf.len() {
            buf[i] = self.next_u8();
            i += 1;
        }
    }

    /// Structure-aware byte mutator: bit flips, interesting boundary integers, slice
    /// truncation/extension, byte insertion/deletion, and block splats.
    fn mutate(&mut self, seed: &[u8], out: &mut Vec<u8>, max_len: usize) {
        out.clear();
        out.extend_from_slice(seed);
        let rounds = 1 + self.gen_range(5);
        for _ in 0..rounds {
            match self.gen_range(8) {
                0 if !out.is_empty() => {
                    let idx = self.gen_range(out.len());
                    out[idx] ^= 1u8 << self.gen_range(8);
                }
                1 if !out.is_empty() => {
                    let idx = self.gen_range(out.len());
                    const INTERESTING_U8: [u8; 9] =
                        [0x00, 0x01, 0x02, 0x14, 0x15, 0x16, 0x17, 0x7f, 0xff];
                    out[idx] = INTERESTING_U8[self.gen_range(INTERESTING_U8.len())];
                }
                2 if out.len() >= 2 => {
                    let idx = self.gen_range(out.len() - 1);
                    const INTERESTING_U16: [u16; 10] =
                        [0, 1, 5, 32, 0x0303, 0x0304, 0x1301, 0x1303, 16640, 0xffff];
                    let v = INTERESTING_U16[self.gen_range(INTERESTING_U16.len())];
                    if self.next_u8() & 1 == 0 {
                        out[idx..idx + 2].copy_from_slice(&v.to_be_bytes());
                    } else {
                        out[idx..idx + 2].copy_from_slice(&v.to_le_bytes());
                    }
                }
                3 if out.len() >= 4 => {
                    let idx = self.gen_range(out.len() - 3);
                    const INTERESTING_U32: [u32; 8] = [
                        0,
                        1,
                        0x4353_5755,
                        0x6382_5363,
                        0x7fff_ffff,
                        0x8000_0000,
                        0xffff_fffe,
                        0xffff_ffff,
                    ];
                    let v = INTERESTING_U32[self.gen_range(INTERESTING_U32.len())];
                    if self.next_u8() & 1 == 0 {
                        out[idx..idx + 4].copy_from_slice(&v.to_be_bytes());
                    } else {
                        out[idx..idx + 4].copy_from_slice(&v.to_le_bytes());
                    }
                }
                4 if !out.is_empty() => {
                    let new_len = self.gen_range(out.len());
                    out.truncate(new_len);
                }
                5 if out.len() < max_len => {
                    let add = 1 + self.gen_range((max_len - out.len()).min(64));
                    let pos = self.gen_range(out.len() + 1);
                    let fill = self.next_u8();
                    out.splice(pos..pos, std::iter::repeat_n(fill, add));
                }
                6 if out.len() > 2 => {
                    let start = self.gen_range(out.len() - 1);
                    let del = 1 + self.gen_range((out.len() - start).min(32));
                    out.drain(start..start + del);
                }
                _ => {
                    let len = self.gen_range(max_len.min(512) + 1);
                    out.resize(len, 0);
                    self.fill_bytes(out);
                }
            }
        }
        if out.len() > max_len {
            out.truncate(max_len);
        }
    }
}

/// Bounded dynamic corpus driven by protocol/parser state-transition feedback:
/// whenever a mutated input reaches a previously unseen state signature `sig`, it is added to
/// `entries` (up to `max_entries`) so future mutations evolve deeper multi-step inputs.
struct FeedbackCorpus {
    entries: Vec<Vec<u8>>,
    seen_states: HashSet<u64>,
    max_entries: usize,
}

impl FeedbackCorpus {
    fn from_seeds(seeds: Vec<Vec<u8>>, max_entries: usize) -> Self {
        Self {
            entries: seeds,
            seen_states: HashSet::with_capacity(256),
            max_entries,
        }
    }

    #[inline]
    fn pick<'a>(&'a self, rng: &mut Rng) -> &'a [u8] {
        &self.entries[rng.gen_range(self.entries.len())]
    }

    #[inline]
    fn record_state(&mut self, sig: u64, candidate: &[u8]) {
        if self.seen_states.insert(sig) && self.entries.len() < self.max_entries {
            self.entries.push(candidate.to_vec());
        }
    }

    fn discovered_states(&self) -> usize {
        self.seen_states.len()
    }
}

#[inline]
fn mix_sig(tag: u64, fields: &[u64]) -> u64 {
    let mut h = tag ^ 0x9e37_79b9_7f4a_7c15;
    for &v in fields {
        h ^= v.wrapping_add(0x517c_c1b7_2722_0a95);
        h = h.rotate_left(17).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    }
    h
}

/// RFC 7748 small-order Curve25519 points (canonical + non-canonical encodings) that MUST yield
/// an all-zero shared secret and be rejected by both TLS 1.3 server and client handshakes.
const LOW_ORDER_X25519_POINTS: [[u8; 32]; 7] = [
    [0u8; 32],
    [
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0,
    ],
    [
        0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4,
        0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49,
        0xb8, 0x00,
    ],
    [
        0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef,
        0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f,
        0x11, 0x57,
    ],
    [
        0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    [
        0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    [
        0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
];

fn build_sample_content_blob() -> Vec<u8> {
    let entries = [
        EncodeEntry {
            path: b"/atoms.xml",
            headers: b"Content-Type: application/atom+xml\r\nETag: \"a1\"\r\n",
            identity: b"<feed/>",
            gzip: None,
            br: None,
        },
        EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"idx\"\r\n",
            identity: b"<!doctype html><h1>uws fuzz</h1>",
            gzip: Some(&[0x1f, 0x8b, 0x08, 0x00]),
            br: Some(&[0x0b, 0x02, 0x80]),
        },
    ];
    encode(&entries).expect("encode sample content blob")
}

/// Complete a full legitimate TLS 1.3 handshake + `GET / HTTP/1.1` against `state` and verify
/// `HTTP/1.1 200 OK` is returned (proving zero connection-pool wedging after hostile storms).
fn assert_live_https_probe(
    state: &mut NetState,
    content: &Content<'_>,
    tls_cfg: &TlsServerConfig,
    src_port: u16,
    c_isn: u32,
) -> Result {
    let my_mac = state.mac;
    let peer_mac = state.router_mac;
    let my_ip = state.ip;
    let peer_ip = [198, 51, 100, (src_port & 0xff) as u8];
    let mut rx = [0u8; MIN_TX_BUF_LEN];
    let mut tx = [0u8; MIN_TX_BUF_LEN];

    let syn_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        1,
        src_port,
        HTTPS_PORT,
        c_isn,
        0,
        TCP_SYN,
        65535,
        true,
        &[],
    );
    let sa_len = state
        .handle_frame_https(content, tls_cfg, &rx[..syn_len], &mut tx)
        .ok_or("liveness probe: missing SYN+ACK")?;
    let s_isn = uws_net::TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).ok_or("eth")?.payload)
            .ok_or("ipv4")?
            .payload,
    )
    .ok_or("tcp")?
    .seq;

    let c_priv = [0x33u8; 32];
    let c_pub = x25519_basepoint(&c_priv);
    let mut ch = [0u8; 256];
    let ch_len = build_client_hello_record(
        b"uws.test",
        &[0x12u8; 32],
        &[0x34u8; 32],
        &c_pub,
        true,
        &mut ch,
    );
    let ch_frame = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        2,
        src_port,
        HTTPS_PORT,
        c_isn.wrapping_add(1),
        s_isn.wrapping_add(1),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &ch[..ch_len],
    );

    let mut flight = Vec::new();
    let rf1 = state
        .handle_frame_https(content, tls_cfg, &rx[..ch_frame], &mut tx)
        .ok_or("liveness probe: missing ServerHello flight")?;
    flight.extend_from_slice(
        uws_net::TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rf1]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload,
    );
    while let Some(rn) = state.poll_tcp_tx(content, &mut tx) {
        flight.extend_from_slice(
            uws_net::TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload,
        );
    }

    let sh = parse_server_hello_record(&flight).ok_or("liveness probe: parse ServerHello")?;
    let mut tr = Sha256::new();
    tr.update(&ch[5..ch_len]);
    tr.update(&flight[5..sh.record_len]);
    let c_hs =
        derive_client_handshake_keys(&ch[5..ch_len], &flight[5..sh.record_len], &sh, &c_priv);

    let mut fpos = sh.record_len + 6;
    let mut hs_seq = 0u64;
    let mut hs_stream = Vec::new();
    while fpos < flight.len() {
        let rlen = check_record_complete(&flight[fpos..]).ok_or("liveness probe: hs rec")?;
        let mut pt = [0u8; 2048];
        let (_, plen) =
            decrypt_tls13_record(&c_hs.s_hs_keys, hs_seq, &flight[fpos..fpos + rlen], &mut pt)
                .ok_or("liveness probe: decrypt hs")?;
        hs_stream.extend_from_slice(&pt[..plen]);
        hs_seq += 1;
        fpos += rlen;
    }

    let mut m_off = 0usize;
    let mut c_fin_rec = [0u8; 64];
    let mut c_fin_len = 0usize;
    let mut c_ap_opt = None;
    let mut s_ap_opt = None;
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
            .ok_or("liveness probe: verify ServerFinished")?;
            c_fin_len = fl;
            c_ap_opt = Some(cap);
            s_ap_opt = Some(sap);
            break;
        }
        tr.update(&hs_stream[m_off..m_off + mlen]);
        m_off += mlen;
    }
    let c_ap = c_ap_opt.ok_or("liveness probe: missing ServerFinished")?;
    let s_ap = s_ap_opt.unwrap();

    let req = b"GET / HTTP/1.1\r\nHost: uws.test\r\n\r\n";
    let mut req_enc = [0u8; 128];
    let req_enc_len =
        encrypt_tls13_record(&c_ap, 0, TLS_CONTENT_APPLICATION_DATA, req, &mut req_enc);
    let mut f2 = Vec::with_capacity(c_fin_len + req_enc_len);
    f2.extend_from_slice(&c_fin_rec[..c_fin_len]);
    f2.extend_from_slice(&req_enc[..req_enc_len]);
    let f2_frame = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        3,
        src_port,
        HTTPS_PORT,
        c_isn.wrapping_add(1).wrapping_add(ch_len as u32),
        s_isn.wrapping_add(1).wrapping_add(flight.len() as u32),
        TCP_PSH | TCP_ACK,
        65535,
        false,
        &f2,
    );

    let mut post = Vec::new();
    let rp = state
        .handle_frame_https(content, tls_cfg, &rx[..f2_frame], &mut tx)
        .ok_or("liveness probe: missing HTTP response")?;
    post.extend_from_slice(
        uws_net::TcpSegment::parse(
            Ipv4Packet::parse(EthFrame::parse(&tx[..rp]).unwrap().payload)
                .unwrap()
                .payload,
        )
        .unwrap()
        .payload,
    );
    while let Some(rn) = state.poll_tcp_tx(content, &mut tx) {
        post.extend_from_slice(
            uws_net::TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload,
        );
    }

    let mut pos = 0usize;
    let mut seq = 0u64;
    let mut saw_200 = false;
    while pos < post.len() {
        let rlen = check_record_complete(&post[pos..]).ok_or("liveness probe: app record")?;
        let mut pt = [0u8; 2048];
        let (ct, plen) = decrypt_tls13_record(&s_ap, seq, &post[pos..pos + rlen], &mut pt)
            .ok_or("liveness probe: decrypt post-hs record")?;
        if ct == TLS_CONTENT_APPLICATION_DATA && pt[..plen].starts_with(b"HTTP/1.1 200 OK\r\n") {
            saw_200 = true;
        }
        seq += 1;
        pos += rlen;
    }
    if !saw_200 {
        return Err("liveness probe did not receive HTTP/1.1 200 OK".into());
    }
    Ok(())
}

/// Target 1: Adversarial Ethernet/IPv4/TCP/SYN-cookie/TLS-pool state-machine attacks + fuzzing.
fn fuzz_net_stack(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let blob = build_sample_content_blob();
    let content = Content::parse(&blob).ok_or("parse sample content")?;
    let mut tls_cfg =
        TlsServerConfig::new_self_signed_p384([0x41u8; 48], [0x42u8; 32], [0x43u8; 32])
            .with_ticket_key(Some([0x44u8; 32]));
    tls_cfg
        .vault
        .set_mlkem_encaps_m(uws_tls::Secret::new([0x5au8; 32]));

    let my_mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let peer_mac = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
    let my_ip = [10, 0, 2, 15];
    let peer_ip = [10, 0, 2, 2];

    let mut state = super::alloc_boxed_net_state();
    state.reset_in_place(my_mac, 0x1234_5678);
    state.phase = PHASE_BOUND;
    state.ip = my_ip;
    state.router = peer_ip;
    state.router_mac = peer_mac;
    state.router_mac_known = true;
    state.set_isn_secret([0x99u8; 32]);
    state.set_syn_cookie_epoch(28_000_000);

    let mut rx = [0u8; MIN_TX_BUF_LEN];
    let mut tx = [0u8; MIN_TX_BUF_LEN];
    let mut ops = 0usize;

    // 1A. Spoofed 500-packet SYN flood from distinct source IPs/ports must not consume pool slots.
    for i in 0..500u16 {
        let spoof_ip = [203, 0, 113, (i & 0xff) as u8];
        let syn_len = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &spoof_ip,
            &my_ip,
            i,
            40_000 + i,
            HTTPS_PORT,
            0x1000_0000u32.wrapping_add((i as u32) * 1024),
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        let sa = state
            .handle_frame_https(&content, &tls_cfg, &rx[..syn_len], &mut tx)
            .ok_or("SYN cookie reply missing during flood")?;
        assert!(sa <= MIN_TX_BUF_LEN);
        ops += 1;
    }
    assert_eq!(
        state.tls_handshakes_started, 0,
        "stateless SYN cookies must allocate 0 TLS slots before cookie-validated ACK"
    );

    // 1B. 1-byte TCP-segmented ClientHello + blind RFC 5961 off-window RST/SYN injection + overlap.
    let seg_port = 51_111u16;
    let c_isn = 0x2200_0000u32;
    let syn_len = write_tcp_ipv4_frame(
        &mut rx,
        &my_mac,
        &peer_mac,
        &peer_ip,
        &my_ip,
        10,
        seg_port,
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
        .ok_or("1-byte test SYN+ACK")?;
    let s_isn = uws_net::TcpSegment::parse(
        Ipv4Packet::parse(EthFrame::parse(&tx[..sa_len]).unwrap().payload)
            .unwrap()
            .payload,
    )
    .unwrap()
    .seq;

    let c_priv = [0x51u8; 32];
    let c_pub = x25519_basepoint(&c_priv);
    let mut ch = [0u8; 256];
    let ch_len = build_client_hello_record(
        b"uws.test",
        &[0x61u8; 32],
        &[0x62u8; 32],
        &c_pub,
        true,
        &mut ch,
    );

    let mut server_flight = Vec::new();
    for (idx, &byte) in ch[..ch_len].iter().enumerate() {
        // Inject blind off-window RST and SYN mid-ClientHello to verify RFC 5961 resilience!
        if idx == 10 {
            for bad_seq in [
                c_isn.wrapping_add(1 + idx as u32 + 500),
                c_isn.wrapping_sub(77),
                0xffff_ffff,
            ] {
                let rst_len = write_tcp_ipv4_frame(
                    &mut rx,
                    &my_mac,
                    &peer_mac,
                    &peer_ip,
                    &my_ip,
                    99,
                    seg_port,
                    HTTPS_PORT,
                    bad_seq,
                    s_isn.wrapping_add(1),
                    TCP_RST,
                    65535,
                    false,
                    &[],
                );
                let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..rst_len], &mut tx);
                ops += 1;
                let fin_len = write_tcp_ipv4_frame(
                    &mut rx,
                    &my_mac,
                    &peer_mac,
                    &peer_ip,
                    &my_ip,
                    99,
                    seg_port,
                    HTTPS_PORT,
                    bad_seq,
                    s_isn.wrapping_add(1),
                    TCP_FIN | TCP_ACK,
                    65535,
                    false,
                    &[],
                );
                let fin_res = state.handle_frame_https(&content, &tls_cfg, &rx[..fin_len], &mut tx);
                assert!(fin_res.is_none(), "blind off-window FIN must be ignored");
                ops += 1;
            }
            let blind_syn = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                100,
                seg_port,
                HTTPS_PORT,
                c_isn.wrapping_add(9999),
                0,
                TCP_SYN,
                65535,
                false,
                &[],
            );
            let _ = state.handle_frame_https(&content, &tls_cfg, &rx[..blind_syn], &mut tx);
            ops += 1;
        }
        // Also send overlapping duplicate retransmission of previous byte when idx > 0.
        if idx > 0 && idx % 17 == 0 {
            let dup = [ch[idx - 1], byte];
            let dup_len = write_tcp_ipv4_frame(
                &mut rx,
                &my_mac,
                &peer_mac,
                &peer_ip,
                &my_ip,
                200 + (idx as u16),
                seg_port,
                HTTPS_PORT,
                c_isn.wrapping_add(idx as u32),
                s_isn.wrapping_add(1),
                TCP_PSH | TCP_ACK,
                65535,
                false,
                &dup,
            );
            if let Some(rn) = state.handle_frame_https(&content, &tls_cfg, &rx[..dup_len], &mut tx)
            {
                let pl = uws_net::TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload;
                server_flight.extend_from_slice(pl);
            }
            while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
                let pl = uws_net::TcpSegment::parse(
                    Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                        .unwrap()
                        .payload,
                )
                .unwrap()
                .payload;
                server_flight.extend_from_slice(pl);
            }
            ops += 1;
            continue;
        }

        let one = [byte];
        let flen = write_tcp_ipv4_frame(
            &mut rx,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            300 + (idx as u16),
            seg_port,
            HTTPS_PORT,
            c_isn.wrapping_add(1 + idx as u32),
            s_isn.wrapping_add(1),
            TCP_PSH | TCP_ACK,
            65535,
            false,
            &one,
        );
        if let Some(rn) = state.handle_frame_https(&content, &tls_cfg, &rx[..flen], &mut tx) {
            let pl = uws_net::TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload;
            server_flight.extend_from_slice(pl);
        }
        while let Some(rn) = state.poll_tcp_tx(&content, &mut tx) {
            let pl = uws_net::TcpSegment::parse(
                Ipv4Packet::parse(EthFrame::parse(&tx[..rn]).unwrap().payload)
                    .unwrap()
                    .payload,
            )
            .unwrap()
            .payload;
            server_flight.extend_from_slice(pl);
        }
        ops += 1;
    }
    if parse_server_hello_record(&server_flight).is_none() {
        return Err(
            "1-byte fragmented ClientHello + blind RST/SYN injection failed to produce ServerHello"
                .into(),
        );
    }

    // 1C. Build a rich seed corpus of Ethernet frames and mutate `iters` times with optional
    //     IPv4 checksum fixup so mutated TCP/UDP/ICMP/TLS payloads penetrate deep into L4/L7!
    let mut seeds: Vec<Vec<u8>> = Vec::new();
    {
        let mut arp = [0u8; 64];
        write_arp_frame(
            &mut arp,
            &[0xff; 6],
            &peer_mac,
            ARP_OP_REQUEST,
            &peer_mac,
            &peer_ip,
            &[0; 6],
            &my_ip,
        );
        seeds.push(arp[..42].to_vec());

        let mut icmp_frame = vec![0u8; 64];
        icmp_frame[0..6].copy_from_slice(&my_mac);
        icmp_frame[6..12].copy_from_slice(&peer_mac);
        icmp_frame[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
        write_ipv4_header(
            &mut icmp_frame,
            14,
            IPV4_PROTO_ICMP,
            &peer_ip,
            &my_ip,
            7,
            16,
        );
        icmp_frame[34] = 8; // Echo Request
        let csum = internet_checksum(&icmp_frame[34..50]);
        icmp_frame[36..38].copy_from_slice(&csum.to_be_bytes());
        seeds.push(icmp_frame[..50].to_vec());

        let mut syn_buf = [0u8; 128];
        let sl = write_tcp_ipv4_frame(
            &mut syn_buf,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            1,
            54321,
            HTTPS_PORT,
            1000,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        seeds.push(syn_buf[..sl].to_vec());

        let mut ch_pkt = [0u8; 512];
        let cl = write_tcp_ipv4_frame(
            &mut ch_pkt,
            &my_mac,
            &peer_mac,
            &peer_ip,
            &my_ip,
            2,
            seg_port,
            HTTPS_PORT,
            c_isn.wrapping_add(1 + ch_len as u32),
            s_isn.wrapping_add(1 + server_flight.len() as u32),
            TCP_PSH | TCP_ACK | TCP_FIN,
            65535,
            false,
            &[
                0x14, 0x03, 0x03, 0x00, 0x01, 0x01, 0x17, 0x03, 0x03, 0x00, 0x10,
            ],
        );
        seeds.push(ch_pkt[..cl].to_vec());

        // UDP packet targeting DHCP client port 68 with BOOTP magic cookie
        let mut dhcp = vec![0u8; 300];
        dhcp[0..6].copy_from_slice(&my_mac);
        dhcp[6..12].copy_from_slice(&peer_mac);
        dhcp[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
        write_ipv4_header(&mut dhcp, 14, IPV4_PROTO_UDP, &peer_ip, &my_ip, 8, 266);
        dhcp[34..36].copy_from_slice(&67u16.to_be_bytes());
        dhcp[36..38].copy_from_slice(&68u16.to_be_bytes());
        dhcp[38..40].copy_from_slice(&266u16.to_be_bytes());
        dhcp[42] = 2; // BOOTREPLY
        dhcp[46..50].copy_from_slice(&0x1234_5678u32.to_be_bytes());
        dhcp[278..282].copy_from_slice(&0x6382_5363u32.to_be_bytes());
        seeds.push(dhcp);
    }

    let mut corpus = FeedbackCorpus::from_seeds(seeds, 192);
    let mut mutated = Vec::with_capacity(2048);
    for step in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, 1520);
        // Half the time, repair the outer IPv4 header checksum so malformed TCP/UDP/ICMP/TLS
        // payloads bypass IPv4 header rejection and hit the inner state machines directly.
        if mutated.len() >= 34 && (rng.next_u8() & 1 == 0) {
            mutated[0..6].copy_from_slice(&my_mac);
            mutated[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
            mutated[14] = 0x45;
            let ip_tot = (mutated.len() - 14) as u16;
            mutated[16..18].copy_from_slice(&ip_tot.to_be_bytes());
            mutated[20..22].copy_from_slice(&[0x40, 0x00]); // DF, non-fragment
            mutated[30..34].copy_from_slice(&my_ip);
            mutated[24..26].copy_from_slice(&[0, 0]);
            let hdr_csum = internet_checksum(&mutated[14..34]);
            mutated[24..26].copy_from_slice(&hdr_csum.to_be_bytes());
        }
        let hs_before = state.tls_handshakes_started;
        let req_before = state.https_requests_served;
        let icmp_before = state.icmp_echo_replies_sent;
        let reply_bucket = match state.handle_frame_https(&content, &tls_cfg, &mutated, &mut tx) {
            Some(n) => {
                assert!(n <= MIN_TX_BUF_LEN);
                (n / 64).min(31) as u64 + 1
            }
            None => 0,
        };
        let mut drained = 0u64;
        while let Some(n) = state.poll_tcp_tx(&content, &mut tx) {
            assert!(n <= MIN_TX_BUF_LEN);
            drained += 1;
        }
        if step % 64 == 0
            && let Some(n) = state.poll_tcp_retransmit(&content, &mut tx)
        {
            assert!(n <= MIN_TX_BUF_LEN);
        }
        let mut slot_sig = 0u64;
        for (idx, slot) in state.tls.iter().take(4).enumerate() {
            slot_sig |= ((slot.state as u64) & 0x7) << (idx * 6);
            slot_sig |= (((slot.tls_stage as u64) & 0x7) << 3) << (idx * 6);
        }
        let sig = mix_sig(
            1,
            &[
                state.phase as u64,
                reply_bucket,
                drained.min(8),
                slot_sig,
                u64::from(state.tls_handshakes_started != hs_before),
                u64::from(state.https_requests_served != req_before),
                u64::from(state.icmp_echo_replies_sent != icmp_before),
                state.last_https_status as u64,
            ],
        );
        corpus.record_state(sig, &mutated);
        ops += 1;
    }

    // Prove the server is STILL healthy and completes a full TLS 1.3 handshake + HTTP 200 OK!
    assert_live_https_probe(&mut state, &content, &tls_cfg, 60_123, 0x7700_0000)?;
    Ok((ops, corpus.discovered_states()))
}

/// Target 2: TLS 1.3 Server Record Layer, Low-Order X25519 Rejection, & Ticket/Binder Forgery.
fn fuzz_tls13_server_and_tickets(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let mut ops = 0usize;
    let cert_priv = [0x22u8; 48];
    let mut cert_der = [0u8; 512];
    let cert_len = build_self_signed_p384_cert_der(&cert_priv, &mut cert_der);
    let mut chain_entries = [0u8; 6144];
    let chain_len = encode_tls13_cert_chain_entries(&cert_der[..cert_len], &[], &mut chain_entries)
        .ok_or("encode cert entries")?;
    let server_x25519 = [0x33u8; 32];
    let server_random = [0x44u8; 32];
    let ticket_key = [0x55u8; 32];
    let epoch: u32 = 28_000_000;

    let mlkem_m = [0x5au8; 32];
    // 2A. All 7 RFC 7748 low-order X25519 public points (+ MSB-set aliases) MUST be rejected!
    let mut flight_out = [0u8; 9216];
    for low_pt in &LOW_ORDER_X25519_POINTS {
        for msb in [0u8, 0x80u8] {
            let mut share = *low_pt;
            share[31] ^= msb;
            let mut ch = [0u8; 256];
            let ch_len = build_client_hello_record(
                b"uws.test",
                &[0x01u8; 32],
                &[0x02u8; 32],
                &share,
                true,
                &mut ch,
            );
            let parsed =
                parse_client_hello_record(&ch[..ch_len]).ok_or("low-order CH should parse")?;
            let mut keys_tmp = Tls13ResumableSessionKeys::zeroed();
            let server_x25519_pub = x25519_basepoint(&server_x25519);
            let hs_res = build_server_handshake_flight_resumable_into(
                &ch[5..ch_len],
                &parsed,
                &server_random,
                &server_x25519,
                &server_x25519_pub,
                &mlkem_m,
                &chain_entries[..chain_len],
                TLS_CERT_KEY_P384,
                &cert_priv,
                Some(&ticket_key),
                epoch,
                &mut keys_tmp,
                &mut flight_out,
            );
            let flen = hs_res.flight_len;
            if flen != 0 {
                return Err("TLS 1.3 server accepted low-order X25519 share!".into());
            }
            ops += 1;
        }
    }

    // 2B. Stateless resumption ticket & PSK binder exhaustive bit-flip forgery checks.
    let psk = [0xa5u8; 32];
    let nonce = [0x11u8; 12];
    let mut ticket = [0u8; STATELESS_TICKET_LEN];
    seal_resumption_ticket(
        &ticket_key,
        &nonce,
        &psk,
        &mut ticket,
        TLS_CHACHA20_POLY1305_SHA256,
        epoch,
    );
    let mut out_psk = [0u8; 32];
    if !open_resumption_ticket(
        &ticket_key,
        &ticket,
        &mut out_psk,
        TLS_CHACHA20_POLY1305_SHA256,
        epoch + 100,
        DEFAULT_TICKET_LIFETIME_SECS,
    ) || out_psk != psk
    {
        return Err("valid resumption ticket failed to open".into());
    }
    // Wrong cipher suite, expired age, and future issued_epoch (clock skew) MUST fail closed.
    if open_resumption_ticket(
        &ticket_key,
        &ticket,
        &mut out_psk,
        TLS_AES_128_GCM_SHA256,
        epoch + 100,
        DEFAULT_TICKET_LIFETIME_SECS,
    ) {
        return Err("resumption ticket accepted mismatched cipher suite".into());
    }
    if open_resumption_ticket(
        &ticket_key,
        &ticket,
        &mut out_psk,
        TLS_CHACHA20_POLY1305_SHA256,
        epoch + DEFAULT_TICKET_LIFETIME_SECS + 1,
        DEFAULT_TICKET_LIFETIME_SECS,
    ) {
        return Err("resumption ticket accepted expired lifetime".into());
    }
    if open_resumption_ticket(
        &ticket_key,
        &ticket,
        &mut out_psk,
        TLS_CHACHA20_POLY1305_SHA256,
        epoch - 1,
        DEFAULT_TICKET_LIFETIME_SECS,
    ) {
        return Err("resumption ticket accepted future issued_epoch".into());
    }
    // Every single bit-flip across all 560 bits of the 70-byte ticket MUST fail authentication!
    for byte_idx in 0..STATELESS_TICKET_LEN {
        for bit in 0..8 {
            let mut forged = ticket;
            forged[byte_idx] ^= 1u8 << bit;
            if open_resumption_ticket(
                &ticket_key,
                &forged,
                &mut out_psk,
                TLS_CHACHA20_POLY1305_SHA256,
                epoch + 100,
                DEFAULT_TICKET_LIFETIME_SECS,
            ) {
                return Err(format!(
                    "forged ticket bit ({byte_idx}, {bit}) passed AEAD verification"
                ));
            }
            ops += 1;
        }
    }

    // Valid binder computation vs 256 single-bit binder flips.
    let trunc_hash = [0x77u8; 32];
    let early = uws_tls::sha256::hkdf_extract(&[0u8; 32], &psk);
    let empty_h = sha256(&[]);
    let binder_key = uws_tls::sha256::derive_secret(&early, b"res binder", &empty_h);
    let mut fin_key = [0u8; 32];
    hkdf_expand_label(&binder_key, b"finished", &[], &mut fin_key);
    let valid_binder = hmac_sha256(&fin_key, &trunc_hash);
    if !verify_psk_binder_ct(&psk, &trunc_hash, &valid_binder) {
        return Err("valid PSK binder rejected".into());
    }
    for byte_idx in 0..32 {
        for bit in 0..8 {
            let mut bad = valid_binder;
            bad[byte_idx] ^= 1u8 << bit;
            if verify_psk_binder_ct(&psk, &trunc_hash, &bad) {
                return Err("forged PSK binder accepted".into());
            }
            ops += 1;
        }
    }

    // 2C. Record layer edge cases: 0-byte inner plaintext (all-zeros padding without content-type)
    //     and wrong sequence numbers across both AES-128-GCM and ChaCha20-Poly1305.
    for suite in [TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256] {
        let keys = derive_traffic_keys(suite, &[0x88u8; 32]);
        let mut rec = [0u8; 128];
        let rlen = encrypt_tls13_record(&keys, 7, TLS_CONTENT_APPLICATION_DATA, b"hello", &mut rec);
        let mut pt = [0u8; 2048];
        if decrypt_tls13_record(&keys, 6, &rec[..rlen], &mut pt).is_some() {
            return Err("decrypt_tls13_record accepted wrong sequence number".into());
        }
        let mut flipped = rec;
        flipped[rlen - 1] ^= 0x01;
        if decrypt_tls13_record(&keys, 7, &flipped[..rlen], &mut pt).is_some() {
            return Err("decrypt_tls13_record accepted tampered AEAD tag".into());
        }
        let zlen = encrypt_tls13_record(&keys, 8, 0x00, &[0u8; 16], &mut rec);
        if decrypt_tls13_record(&keys, 8, &rec[..zlen], &mut pt).is_some() {
            return Err(
                "decrypt_tls13_record accepted all-zero inner plaintext without content-type"
                    .into(),
            );
        }
        ops += 3;
    }

    // 2D. Mutate ClientHello & Finished records `iters` times.
    let c_pub = x25519_basepoint(&[0x91u8; 32]);
    let mut valid_ch = [0u8; 256];
    let valid_ch_len = build_client_hello_record(
        b"uws.test",
        &[0x11u8; 32],
        &[0x22u8; 32],
        &c_pub,
        true,
        &mut valid_ch,
    );
    let parsed_valid = parse_client_hello_record(&valid_ch[..valid_ch_len]).unwrap();
    let mut base_sess_keys = Tls13ResumableSessionKeys::zeroed();
    let server_x25519_pub = x25519_basepoint(&server_x25519);
    let base_res = build_server_handshake_flight_resumable_into(
        &valid_ch[5..valid_ch_len],
        &parsed_valid,
        &server_random,
        &server_x25519,
        &server_x25519_pub,
        &mlkem_m,
        &chain_entries[..chain_len],
        TLS_CERT_KEY_P384,
        &cert_priv,
        Some(&ticket_key),
        epoch,
        &mut base_sess_keys,
        &mut flight_out,
    );
    let base_flen = base_res.flight_len;
    assert!(base_flen > 0);

    let mut corpus = FeedbackCorpus::from_seeds(vec![valid_ch[..valid_ch_len].to_vec()], 128);
    let mut mutated = Vec::with_capacity(512);
    let mut pt_buf = [0u8; 2048];
    for _ in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, 512);
        let mut ch_ok = 0u64;
        let mut sh_ok = 0u64;
        let mut suite_sig = 0u64;
        if let Some(ch_parsed) = parse_client_hello_record(&mutated) {
            ch_ok = 1 + u64::from(ch_parsed.has_offered_psk);
            suite_sig = ch_parsed.cipher_suite as u64;
            let hs_slice = &mutated[5..ch_parsed.record_len];
            let mut keys_tmp = Tls13ResumableSessionKeys::zeroed();
            let hs_res = build_server_handshake_flight_resumable_into(
                hs_slice,
                &ch_parsed,
                &server_random,
                &server_x25519,
                &server_x25519_pub,
                &mlkem_m,
                &chain_entries[..chain_len],
                TLS_CERT_KEY_P384,
                &cert_priv,
                Some(&ticket_key),
                epoch,
                &mut keys_tmp,
                &mut flight_out,
            );
            let flen = hs_res.flight_len;
            sh_ok = u64::from(flen > 0);
        }
        let dec_ok = u64::from(
            decrypt_tls13_record(&base_sess_keys.c_hs_keys, 0, &mutated, &mut pt_buf).is_some(),
        );
        let mut sess_copy = base_sess_keys;
        let fin_ok = u64::from(
            verify_client_finished_and_issue_ticket(
                &mut sess_copy,
                &mutated,
                Some(&ticket_key),
                &[0xaau8; 32],
                epoch,
            )
            .is_some(),
        );
        corpus.record_state(
            mix_sig(2, &[ch_ok, suite_sig, sh_ok, dec_ok, fin_ok]),
            &mutated,
        );
        ops += 1;
    }
    Ok((ops, corpus.discovered_states()))
}

/// Target 3: TLS 1.3 Client Handshake, Low-Order Server Share Attack, & X.509 / Signature Fuzzing.
fn fuzz_tls13_client_and_x509(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let mut ops = 0usize;

    // 3A. Active MitM forcing low-order X25519 ServerHello share: even if the attacker computes
    //     the exact `server_verify_data` for the resulting all-zero ECDH secret, our client MUST
    //     reject `verify_server_finished_and_derive_app_keys`!
    let mut sh_rec = vec![
        TLS_CONTENT_HANDSHAKE,
        0x03,
        0x03,
        0x00,
        90, // record payload = 90
        0x02,
        0x00,
        0x00,
        86, // ServerHello body = 40 + 46 = 86
        0x03,
        0x03,
    ];
    sh_rec.extend_from_slice(&[0x42u8; 32]); // server_random
    sh_rec.push(0); // session_id len = 0
    sh_rec.extend_from_slice(&TLS_CHACHA20_POLY1305_SHA256.to_be_bytes());
    sh_rec.push(0); // comp = 0
    sh_rec.extend_from_slice(&46u16.to_be_bytes()); // extensions len = 6 + 40 = 46
    sh_rec.extend_from_slice(&[0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]); // supported_versions = 0x0304
    sh_rec.extend_from_slice(&[0x00, 0x33, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20]); // X25519 share
    let share_off = sh_rec.len();
    sh_rec.extend_from_slice(&[0u8; 32]);

    for low_pt in &LOW_ORDER_X25519_POINTS {
        sh_rec[share_off..share_off + 32].copy_from_slice(low_pt);
        let sh = parse_server_hello_record(&sh_rec).ok_or("parse crafted ServerHello")?;
        let hs = derive_client_handshake_keys(b"ch", &sh_rec[5..], &sh, &[0x77u8; 32]);
        if hs.valid_shared_secret {
            return Err("TLS 1.3 client marked low-order X25519 shared secret as valid!".into());
        }
        let th_before = [0x11u8; 32];
        let mut s_fin_key = [0u8; 32];
        hkdf_expand_label(&hs.s_hs_traffic, b"finished", &[], &mut s_fin_key);
        let forged_svd = hmac_sha256(&s_fin_key, &th_before);
        let mut out_cfin = [0u8; 64];
        if verify_server_finished_and_derive_app_keys(
            &hs,
            &th_before,
            &forged_svd,
            &[0x22u8; 32],
            &mut out_cfin,
        )
        .is_some()
        {
            return Err(
                "TLS 1.3 client accepted ServerFinished under low-order X25519 shared secret!"
                    .into(),
            );
        }
        ops += 1;
    }

    // 3B. Build a valid self-signed `uws.test` TLS 1.3 P-384 Certificate + CertificateVerify flight
    //     and assert positive check + negative clock/SAN/signature/off-curve attacks.
    let leaf_priv = p384_keygen_from_seed(&[0x29u8; 48]);
    let mut leaf_der = [0u8; 512];
    let leaf_len = build_self_signed_p384_cert_der(&leaf_priv, &mut leaf_der);
    let mut entries = [0u8; 6144];
    let entries_len =
        encode_tls13_cert_chain_entries(&leaf_der[..leaf_len], &[], &mut entries).unwrap();
    let mut cert_hs_body = Vec::with_capacity(4 + entries_len);
    cert_hs_body.push(0); // request_context len = 0
    cert_hs_body.push(((entries_len >> 16) & 0xff) as u8);
    cert_hs_body.push(((entries_len >> 8) & 0xff) as u8);
    cert_hs_body.push((entries_len & 0xff) as u8);
    cert_hs_body.extend_from_slice(&entries[..entries_len]);

    let th_cert = [0x5au8; 32];
    let mut cv_input = [0x20u8; 130];
    cv_input[64..97].copy_from_slice(b"TLS 1.3, server CertificateVerify");
    cv_input[97] = 0;
    cv_input[98..130].copy_from_slice(&th_cert);
    let cv_hash_384 = sha384(&cv_input);
    let mut sig_der = [0u8; 104];
    let sig_len = p384_ecdsa_sign_der(&leaf_priv, &cv_hash_384, &mut sig_der);
    let mut cv_hs_body = Vec::with_capacity(4 + sig_len);
    cv_hs_body.extend_from_slice(&0x0503u16.to_be_bytes());
    cv_hs_body.extend_from_slice(&(sig_len as u16).to_be_bytes());
    cv_hs_body.extend_from_slice(&sig_der[..sig_len]);

    let leaf_pub: [u8; 65] = [
        0x04, 0x51, 0xa7, 0x58, 0x08, 0x33, 0x89, 0x8e, 0xa1, 0xb1, 0x83, 0xcb, 0xd7, 0x35, 0x0a,
        0x40, 0x99, 0x07, 0x8c, 0x6e, 0xf1, 0xc1, 0xe1, 0x8e, 0x97, 0x0c, 0xd7, 0x68, 0x30, 0x35,
        0xf2, 0x5e, 0x7d, 0x01, 0x10, 0x52, 0x27, 0x12, 0xb0, 0xb5, 0xa7, 0xcf, 0xf0, 0x81, 0x68,
        0x54, 0x86, 0x98, 0x4a, 0x94, 0xe6, 0x83, 0x1e, 0xda, 0xc4, 0x6e, 0x73, 0x60, 0xfa, 0x9d,
        0x83, 0x4a, 0x7a, 0x81, 0xa1,
    ];
    let cv_hash = [0xaau8; 32];

    let valid_now = 1_800_000_000u64;
    if !verify_tls13_server_cert_and_cv(
        &cert_hs_body,
        b"uws.test",
        &th_cert,
        &cv_hs_body,
        valid_now,
    ) {
        return Err("baseline uws.test Certificate + CertificateVerify failed".into());
    }
    for bad_now in [0u64, 1_500_000_000, 4_200_000_000] {
        if verify_tls13_server_cert_and_cv(
            &cert_hs_body,
            b"uws.test",
            &th_cert,
            &cv_hs_body,
            bad_now,
        ) {
            return Err(format!("X.509 verifier accepted invalid clock {bad_now}"));
        }
    }
    for bad_host in [
        &b"evil.test"[..],
        &b"uws.test\0.evil.com"[..],
        &b"a.b.uws.test"[..],
        &b""[..],
    ] {
        if verify_tls13_server_cert_and_cv(
            &cert_hs_body,
            bad_host,
            &th_cert,
            &cv_hs_body,
            valid_now,
        ) {
            return Err("X.509 verifier accepted invalid hostname".into());
        }
    }
    let mut off_curve_p256 = leaf_pub;
    off_curve_p256[64] ^= 0x01;
    if p256_ecdsa_verify_der(&off_curve_p256, &cv_hash, &sig_der[..sig_len]) {
        return Err("P-256 ECDSA verifier accepted off-curve public key!".into());
    }
    let mut off_curve_p384 = [0x04u8; 97];
    off_curve_p384[96] = 0x05;
    if p384_ecdsa_verify_der(&off_curve_p384, &[0x11u8; 48], &sig_der[..sig_len]) {
        return Err("P-384 ECDSA verifier accepted off-curve public key!".into());
    }

    // 3C. Mutate X.509 DER certificates, ServerHello records (X25519 + X25519MLKEM768 + HRR),
    //     and DER/RSA-PSS signatures `iters` times.
    let make_fuzz_sh = |srv_rand: &[u8; 32], grp: u16, share: &[u8]| -> Vec<u8> {
        let ks_ext_len = 4 + share.len();
        let exts_len = 6 + (4 + ks_ext_len);
        let body_len = 40 + exts_len;
        let hs_len = 4 + body_len;
        let mut rec = Vec::with_capacity(5 + hs_len);
        rec.extend_from_slice(&[TLS_CONTENT_HANDSHAKE, 0x03, 0x03]);
        rec.extend_from_slice(&(hs_len as u16).to_be_bytes());
        rec.push(0x02);
        rec.push(0);
        rec.extend_from_slice(&(body_len as u16).to_be_bytes());
        rec.extend_from_slice(&[0x03, 0x03]);
        rec.extend_from_slice(srv_rand);
        rec.push(0);
        rec.extend_from_slice(&TLS_CHACHA20_POLY1305_SHA256.to_be_bytes());
        rec.push(0);
        rec.extend_from_slice(&(exts_len as u16).to_be_bytes());
        rec.extend_from_slice(&[0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]);
        rec.extend_from_slice(&0x0033u16.to_be_bytes());
        rec.extend_from_slice(&(ks_ext_len as u16).to_be_bytes());
        rec.extend_from_slice(&grp.to_be_bytes());
        rec.extend_from_slice(&(share.len() as u16).to_be_bytes());
        rec.extend_from_slice(share);
        rec
    };
    let hrr_random: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    let sh_hybrid = make_fuzz_sh(
        &[0x42u8; 32],
        uws_tls::TLS_GROUP_X25519MLKEM768,
        &[0x55u8; 1120],
    );
    if parse_server_hello_record(&sh_hybrid).is_none() {
        return Err("baseline hybrid X25519MLKEM768 ServerHello rejected".into());
    }
    let sh_hrr = make_fuzz_sh(&hrr_random, uws_tls::TLS_GROUP_X25519, &[0x55u8; 32]);
    if parse_server_hello_record(&sh_hrr).is_some() {
        return Err("HRR ServerHello accepted!".into());
    }
    let sh_bad_len = make_fuzz_sh(
        &[0x42u8; 32],
        uws_tls::TLS_GROUP_X25519MLKEM768,
        &[0x55u8; 1119],
    );
    if parse_server_hello_record(&sh_bad_len).is_some() {
        return Err("malformed X25519MLKEM768 ServerHello accepted!".into());
    }
    let sh_bad_grp = make_fuzz_sh(&[0x42u8; 32], 0x0017, &[0x55u8; 65]);
    if parse_server_hello_record(&sh_bad_grp).is_some() {
        return Err("unsupported group ServerHello accepted!".into());
    }

    let mut corpus_cert = FeedbackCorpus::from_seeds(
        vec![leaf_der[..leaf_len].to_vec(), cert_hs_body.clone()],
        128,
    );
    let mut corpus_sig = FeedbackCorpus::from_seeds(
        vec![
            cv_hs_body.clone(),
            sh_rec.clone(),
            sh_hybrid,
            sh_hrr,
            sh_bad_len,
            sh_bad_grp,
        ],
        128,
    );
    let mut mut_a = Vec::with_capacity(2048);
    let mut mut_b = Vec::with_capacity(2048);
    for _ in 0..iters {
        let seed_a = corpus_cert.pick(rng);
        rng.mutate(seed_a, &mut mut_a, 2048);
        let c_ok = u64::from(x509_parse_cert(&mut_a).is_some());
        let exp_ok = u64::from(x509_extract_not_after_unix(&mut_a).is_some());

        let seed_b = corpus_sig.pick(rng);
        rng.mutate(seed_b, &mut mut_b, 2048);
        let cv_ok = u64::from(verify_tls13_server_cert_and_cv(
            &mut_a,
            b"uws.test",
            &th_cert,
            &mut_b,
            valid_now,
        ));
        let p256_ok = u64::from(p256_ecdsa_verify_der(&leaf_pub, &cv_hash, &mut_b));
        let pss_ok = u64::from(rsa_pss_sha256_verify(&mut_a, &cv_hash, &mut_b));
        let sh_parsed = parse_server_hello_record(&mut_b);
        if let Some(sh) = sh_parsed {
            if sh.key_share_group != uws_tls::TLS_GROUP_X25519
                && sh.key_share_group != uws_tls::TLS_GROUP_X25519MLKEM768
            {
                return Err("fuzz ServerHello accepted invalid key_share_group".into());
            }
            if sh.server_random == hrr_random {
                return Err("fuzz ServerHello accepted HRR magic random".into());
            }
        }
        let sh_ok = u64::from(sh_parsed.is_some());

        corpus_cert.record_state(mix_sig(31, &[c_ok, exp_ok, cv_ok, pss_ok]), &mut_a);
        corpus_sig.record_state(mix_sig(32, &[cv_ok, p256_ok, pss_ok, sh_ok]), &mut_b);
        ops += 1;
    }
    Ok((
        ops,
        corpus_cert.discovered_states() + corpus_sig.discovered_states(),
    ))
}

/// Target 4: HTTP/1.1 Request Parser, Path Traversal Rejection, & `X-Origin-Verify` Gate.
fn fuzz_http_and_origin_auth(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let blob = build_sample_content_blob();
    let content = Content::parse(&blob).unwrap();
    let expected_tok = [b'K'; 64];
    let mut ops = 0usize;

    let hostile_http: &[&[u8]] = &[
        b"GET /../index.html HTTP/1.1\r\nHost: x\r\n\r\n",
        b"GET /.. HTTP/1.1\r\nHost: x\r\n\r\n",
        b"GET /posts/../../etc/passwd HTTP/1.1\r\nHost: x\r\n\r\n",
        b"GET index.html HTTP/1.1\r\nHost: x\r\n\r\n",
        b"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nhello",
        b"GET / HTTP/1.1\nHost: x\n\n",
        b"GET /\0 HTTP/1.1\r\nHost: x\r\n\r\n",
    ];
    for &req in hostile_http {
        let p = parse_request(req);
        if p.status == PARSE_OK {
            let path = p.path;
            if path.windows(2).any(|w| w == b"..") || !path.starts_with(b"/") || path.contains(&0) {
                return Err(format!("HTTP parser accepted unsafe path: {path:?}"));
            }
        }
        if p.status != PARSE_INCOMPLETE {
            let cached = plan_cached_response_authenticated(&content, &p, Some(&expected_tok));
            if cached.status_code == 200 || cached.status_code == 304 {
                return Err(format!(
                    "unauthenticated hostile HTTP request bypassed X-Origin-Verify with status {}",
                    cached.status_code
                ));
            }
        }
        ops += 1;
    }

    // Valid authenticated request vs every single-byte mutation of the 64-byte token:
    let mut auth_req = b"GET / HTTP/1.1\r\nHost: x\r\nX-Origin-Verify: ".to_vec();
    auth_req.extend_from_slice(&expected_tok);
    auth_req.extend_from_slice(b"\r\nAccept-Encoding: br, gzip\r\n\r\n");
    let p_auth = parse_request(&auth_req);
    let ok_plan = plan_cached_response_authenticated(&content, &p_auth, Some(&expected_tok));
    if ok_plan.status_code != 200 {
        return Err(format!(
            "expected 200 for valid token, got {}",
            ok_plan.status_code
        ));
    }
    let tok_offset = b"GET / HTTP/1.1\r\nHost: x\r\nX-Origin-Verify: ".len();
    for i in 0..64 {
        let mut forged_req = auth_req.clone();
        forged_req[tok_offset + i] ^= 0x01;
        let p_forged = parse_request(&forged_req);
        let plan = plan_cached_response_authenticated(&content, &p_forged, Some(&expected_tok));
        if plan.status_code != 403 {
            return Err(format!(
                "forged X-Origin-Verify byte {i} returned {} != 403",
                plan.status_code
            ));
        }
        ops += 1;
    }

    let mut corpus = FeedbackCorpus::from_seeds(
        vec![
            auth_req,
            b"HEAD /atoms.xml?x=1 HTTP/1.1\r\nHost: x\r\nIf-None-Match: \"a1\"\r\n\r\n".to_vec(),
            b"GET /nonexistent HTTP/1.0\r\nAccept-Encoding: gzip\r\n\r\n".to_vec(),
        ],
        192,
    );
    let mut mutated = Vec::with_capacity(MAX_HEADER_BYTES + 256);
    let mut stream_buf = [0u8; 256];
    for _ in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, MAX_HEADER_BYTES + 128);
        let parsed = parse_request(&mutated);
        if parsed.status == PARSE_OK {
            assert!(parsed.path.starts_with(b"/"));
            assert!(!parsed.path.windows(2).any(|w| w == b".."));
            assert!(parsed.path.iter().all(|&b| (0x21..=0x7e).contains(&b)));
        }
        let mut status_code = 0u64;
        if parsed.status != PARSE_INCOMPLETE {
            let plan = plan_cached_response_authenticated(&content, &parsed, Some(&expected_tok));
            status_code = plan.status_code as u64;
            if plan.status_code == 200 || plan.status_code == 304 {
                let has_exact_tok = mutated.windows(64).any(|w| w == expected_tok.as_slice());
                if !has_exact_tok {
                    return Err("fuzzer found X-Origin-Verify authentication bypass!".into());
                }
            }
            let total = plan.total_len;
            let off = rng.gen_range(total + 1);
            let n = plan.copy_range(&content, off, &mut stream_buf);
            assert!(off + n <= total);
            let _ = plan_cached_response(&content, &parsed);
        }
        corpus.record_state(
            mix_sig(
                4,
                &[
                    parsed.status as u64,
                    parsed.method as u64,
                    (u64::from(parsed.accepts_br) << 1) | u64::from(parsed.accepts_gzip),
                    u64::from(parsed.keep_alive),
                    u64::from(parsed.if_none_match.is_some()),
                    status_code,
                ],
            ),
            &mutated,
        );
        ops += 1;
    }
    Ok((ops, corpus.discovered_states()))
}

/// Target 5: `UWSC` Content Table Binary Format Fuzzing.
fn fuzz_content_format(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let valid_blob = build_sample_content_blob();
    let mut corpus = FeedbackCorpus::from_seeds(vec![valid_blob.clone()], 96);
    let mut mutated = Vec::with_capacity(valid_blob.len() + 256);
    let mut ops = 0usize;
    for _ in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, valid_blob.len() + 128);
        let mut parsed_entries = 0u64;
        if let Some(c) = Content::parse(&mutated) {
            let n = c.len();
            parsed_entries = (n as u64) + 1;
            let mut prev: Option<&[u8]> = None;
            for i in 0..n {
                let e = c.entry(i);
                assert!(!e.path.is_empty() && e.path[0] == b'/');
                if let Some(p) = prev {
                    assert!(p < e.path, "Content::parse accepted unsorted paths");
                }
                assert_eq!(c.find(e.path), Some(i));
                let _ = (
                    e.headers.len(),
                    e.identity.len(),
                    e.gzip.map_or(0, <[u8]>::len),
                    e.br.map_or(0, <[u8]>::len),
                );
                prev = Some(e.path);
            }
            let _ = c.find(b"/does-not-exist");
        }
        corpus.record_state(
            mix_sig(5, &[parsed_entries, (mutated.len() / 16) as u64]),
            &mutated,
        );
        ops += 1;
    }
    Ok((ops, corpus.discovered_states()))
}

/// Target 6: ACME v2 PEM Chain, `UWSTLS01` Secret Bundle, Base64, Chunked HTTP, & JSON Fuzzing.
fn fuzz_acme_parsers(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let mut valid_bundle_v2 = [0u8; 6258];
    let p384_priv = p384_keygen_from_seed(&[0x31u8; 48]);
    let mut cert384_der = [0u8; 512];
    let c384_len = build_self_signed_p384_cert_der(&p384_priv, &mut cert384_der);
    let mut entries384 = [0u8; 6144];
    let e384_len =
        encode_tls13_cert_chain_entries(&cert384_der[..c384_len], &[], &mut entries384).unwrap();
    let b2len = encode_tls_secret_bundle_v2(
        &p384_priv,
        &[0x32u8; 48],
        1_800_000_000,
        &entries384[..e384_len],
        &mut valid_bundle_v2,
    )
    .unwrap();

    let mut states: HashSet<u8> = HashSet::new();
    let mut ops = 0usize;
    let mut mut_vec = Vec::with_capacity(8192);

    for i in 0..iters {
        let mut buf = [0u8; 16384];
        let len = match i % 5 {
            0 => {
                let l0 = b2len.min(8192);
                rng.mutate(&valid_bundle_v2[..l0], &mut mut_vec, 8192);
                let l = mut_vec.len().min(8192);
                buf[..l].copy_from_slice(&mut_vec[..l]);
                let mut fixed = [0u8; 8192];
                fixed[..l].copy_from_slice(&buf[..l]);
                let hdr_ok = validate_tls_secret_bundle_hdr_v2_ct(&fixed, l);
                let parsed = parse_tls_secret_bundle_v2(&buf[..l]);
                let st = u8::from(hdr_ok) | (u8::from(parsed.is_some()) << 1);
                states.insert(st);
                if let Some(h) = parsed {
                    let _ = cert_entries_contain_staging_ca(
                        &buf[h.cert_chain_offset..h.cert_chain_offset + h.cert_chain_len],
                    );
                }
                l
            }
            1 => {
                let l = 1 + (rng.next_u64() as usize % 256);
                rng.fill_bytes(&mut buf[..l]);
                let mut out = [0u8; 256];
                let (ok, _) = base64_decode_strict_ct(&buf[..l], l, &mut out);
                states.insert(0x10 | u8::from(ok));
                l
            }
            2 => {
                let l = 1 + (rng.next_u64() as usize % 512);
                rng.fill_bytes(&mut buf[..l]);
                let mut out = [0u8; 256];
                let mut work = [0u8; 512];
                let mut shifts = [0u16; 512];
                let (ok, _) = json_extract_string_field_ct(
                    &buf[..l],
                    l,
                    b"access_token",
                    &mut out,
                    &mut work,
                    &mut shifts,
                );
                states.insert(0x20 | u8::from(ok));
                l
            }
            _ => {
                let l = 1 + (rng.next_u64() as usize % 2048);
                rng.fill_bytes(&mut buf[..l]);
                let is_head = (i & 1) == 0;
                let desc = http_deframe_ct(&buf, l, is_head);
                let mut body = [0u8; 2048];
                let _ = http_copy_body_from_desc(&buf, &desc, &mut body);
                states.insert(0x30 | u8::from(desc.complete) | (u8::from(desc.valid) << 1));
                l
            }
        };
        let _ = len;
        ops += 1;
    }

    Ok((ops, states.len()))
}

fn fuzz_client_tcp_and_http_framing(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let mut ops = 0usize;
    let stream_cases = (iters / 8).max(200);
    let mut out_buf = vec![0u8; 4096];

    // 7A. Differential stream-reassembly oracle for `uws_net::ClientTcpAssembler`:
    //     reordering, >4-slot out-of-order eviction, overlapping retransmits, pure duplicates,
    //     0-byte FINs, and `u32::MAX` sequence wraparound.
    for case in 0..stream_cases {
        let stream_len = rng.gen_range(2400);
        let mut stream = vec![0u8; stream_len];
        rng.fill_bytes(&mut stream);
        let isn: u32 = if case % 2 == 0 {
            0xffff_ffffu32.wrapping_sub(rng.gen_range(900) as u32)
        } else {
            rng.next_u64() as u32
        };

        let mut plan: Vec<(u32, Vec<u8>, bool)> = Vec::new();
        let mut pos = 0usize;
        while pos < stream_len {
            let chunk = 1 + rng.gen_range((stream_len - pos).min(380));
            let is_last = pos + chunk == stream_len;
            let fin_here = is_last && (rng.next_u8() & 1 == 0);
            plan.push((
                seq_add(isn, pos as u32),
                stream[pos..pos + chunk].to_vec(),
                fin_here,
            ));
            if pos > 0 && (rng.next_u8() & 3 == 0) {
                let back = 1 + rng.gen_range(pos.min(120));
                let ov_start = pos - back;
                let ov_end = (pos + chunk + rng.gen_range(64)).min(stream_len);
                let ov_fin = ov_end == stream_len && fin_here;
                plan.push((
                    seq_add(isn, ov_start as u32),
                    stream[ov_start..ov_end].to_vec(),
                    ov_fin,
                ));
            }
            pos += chunk;
        }
        if plan.is_empty() || !plan.iter().any(|&(_, _, f)| f) {
            plan.push((seq_add(isn, stream_len as u32), Vec::new(), true));
        }
        let mut delivery = plan.clone();
        for i in (1..delivery.len()).rev() {
            let j = rng.gen_range(i + 1);
            delivery.swap(i, j);
        }
        // Append exact in-order retransmission pass so any segment evicted when >4 OOO slots fill
        // is guaranteed to arrive, testing full convergence to `stream` + `FIN`.
        delivery.extend_from_slice(&plan);

        let mut asm = ClientTcpAssembler::new();
        let mut rcv_nxt = isn;
        let mut out_len = 0usize;
        out_buf.fill(0);
        let mut fin_seen = false;

        for (seg_seq, payload, seg_fin) in &delivery {
            let prev_len = out_len;
            let prev_nxt = rcv_nxt;
            let (appended, fin_now, _ack) = asm.ingest(
                &mut rcv_nxt,
                *seg_seq,
                payload,
                *seg_fin,
                &mut out_buf,
                &mut out_len,
            );
            let delta = out_len - prev_len;
            if appended != (delta > 0) {
                return Err("ClientTcpAssembler appended flag disagreed with out_len delta".into());
            }
            if rcv_nxt != seq_add(prev_nxt, delta as u32) {
                return Err("ClientTcpAssembler rcv_nxt drifted from out_len delta".into());
            }
            if out_buf[..out_len] != stream[..out_len] {
                return Err(format!(
                    "ClientTcpAssembler corrupted stream at case {case} (out_len={out_len})"
                ));
            }
            if fin_now {
                if out_len != stream_len {
                    return Err(format!(
                        "ClientTcpAssembler signaled premature FIN at {out_len}/{stream_len}"
                    ));
                }
                fin_seen = true;
                break;
            }
            ops += 1;
        }
        if !fin_seen || out_len != stream_len || out_buf[..out_len] != stream[..] {
            return Err(format!(
                "ClientTcpAssembler failed to complete stream at case {case} (fin={fin_seen}, {out_len}/{stream_len})"
            ));
        }
    }

    // 7B. RFC 9112 `http_response_complete` + `http_status_code` state-guided fuzzing.
    let http_seeds: Vec<Vec<u8>> = vec![
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello".to_vec(),
        b"HTTP/1.1 204 No Content\r\nServer: uws\r\n\r\n".to_vec(),
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nWiki\r\n0\r\n\r\n".to_vec(),
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n0\r\n\r\n\r\n0\r\nX-Tr: 1\r\n\r\n".to_vec(),
    ];
    let mut corpus = FeedbackCorpus::from_seeds(http_seeds, 192);
    let mut mutated = Vec::with_capacity(2048);
    let mut body = [0u8; 2048];
    for _ in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, 1536);
        let d_get = http_deframe_ct(&mutated, mutated.len(), false);
        let d_head = http_deframe_ct(&mutated, mutated.len(), true);
        let st = d_get.status_code;
        let c_get = d_get.complete;
        let c_head = d_head.complete;
        if st < 200 {
            assert!(!c_get && !c_head, "status < 200 cannot be complete");
        }
        if c_get {
            assert!(
                c_head,
                "complete GET response must also satisfy HEAD header check"
            );
            let n = http_copy_body_from_desc(&mutated, &d_get, &mut body);
            assert!(n <= Some(body.len()));
        }
        corpus.record_state(
            mix_sig(
                7,
                &[
                    (st / 100) as u64,
                    u64::from(st == 204 || st == 304),
                    u64::from(c_get),
                    u64::from(c_head),
                    (mutated.len() / 16) as u64,
                ],
            ),
            &mutated,
        );
        ops += 1;
    }
    Ok((ops, corpus.discovered_states()))
}

/// Target 8: Adversarial IPv6 / ICMPv6 / NDP (incl. opt_len==0) / DHCPv6 / TCPv6 fuzzing.
fn fuzz_ipv6_stack(rng: &mut Rng, iters: usize) -> Result<(usize, usize)> {
    let blob = build_sample_content_blob();
    let content = Content::parse(&blob).ok_or("parse sample content")?;
    let tls_cfg = TlsServerConfig::new_self_signed_p384([0x41u8; 48], [0x42u8; 32], [0x43u8; 32])
        .with_ticket_key(Some([0x44u8; 32]));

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
    let peer_gua = [
        0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x88,
        0x88,
    ];

    let mut state = super::alloc_boxed_net_state();
    state.reset_in_place(my_mac, 0x1122_3344);
    state.set_ipv6_prefix_len(96);
    state.set_isn_secret([0x77u8; 32]);
    state.set_syn_cookie_epoch(28_000_000);
    state.ipv6.router_known = true;
    state.ipv6.router_mac = peer_mac;
    state.ipv6.router_ll = peer_ll;
    state.ipv6.addr = my_gua;
    state.ipv6.addr_valid = true;

    let mut tx = [0u8; MIN_TX_BUF_LEN];
    let mut ops = 0usize;

    let mut seeds: Vec<Vec<u8>> = Vec::new();
    // Seed 1: RA with SLLA
    {
        let mut f = vec![0u8; ETH_HDR_LEN + IPV6_HDR_LEN + 24];
        write_eth_header(&mut f, &MAC_ALL_NODES_MCAST, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut f,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &peer_ll,
            &IPV6_ALL_NODES_LL,
            24,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        f[off] = ICMPV6_TYPE_RA;
        write_u16_be(&mut f, off + 6, 1800);
        f[off + 16] = NDP_OPT_SLLA;
        f[off + 17] = 1;
        write_mac(&mut f, off + 18, &peer_mac);
        let c = ipv6_upper_checksum(&peer_ll, &IPV6_ALL_NODES_LL, IPV6_PROTO_ICMPV6, &f[off..]);
        write_u16_be(&mut f, off + 2, c);
        seeds.push(f);
    }
    // Seed 2: Multicast NS with opt_len == 0 (DoS regression)
    {
        let sn = solicited_node_multicast(&my_gua);
        let sn_mac = solicited_node_mcast_mac(&my_gua);
        let mut f = vec![0u8; ETH_HDR_LEN + IPV6_HDR_LEN + 32];
        write_eth_header(&mut f, &sn_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut f,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            255,
            &peer_ll,
            &sn,
            32,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        f[off] = ICMPV6_TYPE_NS;
        write_ipv6_addr(&mut f, off + 8, &my_gua);
        f[off + 24] = NDP_OPT_SLLA;
        f[off + 25] = 0; // malicious opt_len == 0
        let c = ipv6_upper_checksum(&peer_ll, &sn, IPV6_PROTO_ICMPV6, &f[off..]);
        write_u16_be(&mut f, off + 2, c);
        seeds.push(f);
    }
    // Seed 3: ICMPv6 Echo Request
    {
        let mut f = vec![0u8; ETH_HDR_LEN + IPV6_HDR_LEN + 20];
        write_eth_header(&mut f, &my_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut f,
            ETH_HDR_LEN,
            IPV6_PROTO_ICMPV6,
            64,
            &peer_gua,
            &my_gua,
            20,
        );
        let off = ETH_HDR_LEN + IPV6_HDR_LEN;
        f[off] = ICMPV6_TYPE_ECHO_REQUEST;
        let c = ipv6_upper_checksum(&peer_gua, &my_gua, IPV6_PROTO_ICMPV6, &f[off..]);
        write_u16_be(&mut f, off + 2, c);
        seeds.push(f);
    }
    // Seed 4 & 5: DHCPv6 ADVERTISE & REPLY with nested IA_NA / IAADDR TLVs
    for msg_type in [DHCPV6_ADVERTISE, DHCPV6_REPLY] {
        let mut f = vec![0u8; 256];
        let off = ETH_HDR_LEN + IPV6_HDR_LEN + 8;
        let server_duid = [0x00, 0x03, 0x00, 0x01, 0xaa, 0xbb];
        f[off] = msg_type;
        f[off + 1..off + 4].copy_from_slice(&state.ipv6.xid);
        let mut pos = off + 4;
        write_u16_be(&mut f, pos, DHCPV6_OPT_CLIENTID);
        write_u16_be(&mut f, pos + 2, 10);
        write_u16_be(&mut f, pos + 4, 3);
        write_u16_be(&mut f, pos + 6, 1);
        write_mac(&mut f, pos + 8, &my_mac);
        pos += 14;
        write_u16_be(&mut f, pos, DHCPV6_OPT_SERVERID);
        write_u16_be(&mut f, pos + 2, server_duid.len() as u16);
        f[pos + 4..pos + 4 + server_duid.len()].copy_from_slice(&server_duid);
        pos += 4 + server_duid.len();
        write_u16_be(&mut f, pos, DHCPV6_OPT_IA_NA);
        write_u16_be(&mut f, pos + 2, 40);
        write_u32_be(&mut f, pos + 4, DHCPV6_IAID);
        write_u32_be(&mut f, pos + 8, 150);
        write_u32_be(&mut f, pos + 12, 240);
        pos += 16;
        write_u16_be(&mut f, pos, DHCPV6_OPT_IAADDR);
        write_u16_be(&mut f, pos + 2, 24);
        write_ipv6_addr(&mut f, pos + 4, &my_gua);
        write_u32_be(&mut f, pos + 20, 300);
        write_u32_be(&mut f, pos + 24, 600);
        pos += 28;
        let udp_len = pos - (ETH_HDR_LEN + IPV6_HDR_LEN);
        write_eth_header(&mut f, &my_mac, &peer_mac, ETHERTYPE_IPV6);
        write_ipv6_header(
            &mut f,
            ETH_HDR_LEN,
            IPV4_PROTO_UDP,
            64,
            &peer_ll,
            &my_ll,
            udp_len,
        );
        let uoff = ETH_HDR_LEN + IPV6_HDR_LEN;
        write_u16_be(&mut f, uoff, DHCPV6_SERVER_PORT);
        write_u16_be(&mut f, uoff + 2, DHCPV6_CLIENT_PORT);
        write_u16_be(&mut f, uoff + 4, udp_len as u16);
        let c = udp_ipv6_checksum(&peer_ll, &my_ll, &f[uoff..pos]);
        write_u16_be(&mut f, uoff + 6, c);
        f.truncate(pos);
        seeds.push(f);
    }
    // Seed 6: TCPv6 SYN to :443
    {
        let mut f = vec![0u8; 128];
        let n = write_tcp_ipv6_frame(
            &mut f,
            &my_mac,
            &peer_mac,
            &peer_gua,
            &my_gua,
            54321,
            HTTPS_PORT,
            0x1000,
            0,
            TCP_SYN,
            65535,
            true,
            &[],
        );
        f.truncate(n);
        seeds.push(f);
    }

    let mut corpus = FeedbackCorpus::from_seeds(seeds, 256);
    let mut mutated = Vec::with_capacity(1600);
    for i in 0..iters {
        let seed = corpus.pick(rng);
        rng.mutate(seed, &mut mutated, 1514);
        // Optional IPv6 payload_len / checksum fixup to penetrate deep into NDP/DHCPv6/TCPv6.
        if (i & 1) == 0 && mutated.len() >= ETH_HDR_LEN + IPV6_HDR_LEN {
            let plen = (mutated.len() - ETH_HDR_LEN - IPV6_HDR_LEN).min(0xffff);
            write_u16_be(&mut mutated, ETH_HDR_LEN + 4, plen as u16);
            let nh = mutated[ETH_HDR_LEN + 6];
            if nh == IPV6_PROTO_ICMPV6 && plen >= 4 {
                let mut src = [0u8; 16];
                let mut dst = [0u8; 16];
                src.copy_from_slice(&mutated[ETH_HDR_LEN + 8..ETH_HDR_LEN + 24]);
                dst.copy_from_slice(&mutated[ETH_HDR_LEN + 24..ETH_HDR_LEN + 40]);
                let off = ETH_HDR_LEN + IPV6_HDR_LEN;
                write_u16_be(&mut mutated, off + 2, 0);
                let c =
                    ipv6_upper_checksum(&src, &dst, IPV6_PROTO_ICMPV6, &mutated[off..off + plen]);
                write_u16_be(&mut mutated, off + 2, c);
            }
        }

        // Direct parser fuzzing
        let mut p_tag = 0u64;
        if let Some(eth) = EthFrame::parse(&mutated)
            && let Some(ip6) = Ipv6Packet::parse(eth.payload)
        {
            p_tag = ip6.next_header as u64;
            if ip6.next_header == IPV6_PROTO_ICMPV6 {
                let _ = parse_icmpv6_ra(&ip6);
            } else if ip6.next_header == IPV4_PROTO_UDP && ip6.payload.len() >= 8 {
                let _ = parse_dhcpv6_reply(&ip6.payload[8..], &state.ipv6.xid, &my_mac);
            }
        }

        let r1 = state.handle_frame(&mutated, &mut tx);
        let r2 = state.handle_frame_https(&content, &tls_cfg, &mutated, &mut tx);
        if let Some(n) = r1 {
            assert!(n <= tx.len());
        }
        if let Some(n) = r2 {
            assert!(n <= tx.len());
        }
        corpus.record_state(
            mix_sig(
                8,
                &[
                    p_tag,
                    u64::from(r1.is_some()),
                    u64::from(r2.is_some()),
                    state.ipv6.phase as u64,
                    u64::from(state.ipv6.router_known),
                ],
            ),
            &mutated,
        );
        ops += 1;
    }
    Ok((ops, corpus.discovered_states()))
}

pub fn run_fuzz_campaign(total_iters: usize, seed: u64, quiet: bool) -> Result {
    let started = Instant::now();
    let mut rng = Rng::new(seed);
    let per_target = (total_iters / 8).max(250);

    let (n_net, s_net) = fuzz_net_stack(&mut rng, per_target)?;
    let (n_srv, s_srv) = fuzz_tls13_server_and_tickets(&mut rng, per_target)?;
    let (n_cli, s_cli) = fuzz_tls13_client_and_x509(&mut rng, per_target)?;
    let (n_http, s_http) = fuzz_http_and_origin_auth(&mut rng, per_target)?;
    let (n_cnt, s_cnt) = fuzz_content_format(&mut rng, per_target)?;
    let (n_acme, s_acme) = fuzz_acme_parsers(&mut rng, per_target)?;
    let (n_tcp, s_tcp) = fuzz_client_tcp_and_http_framing(&mut rng, per_target)?;
    let (n_v6, s_v6) = fuzz_ipv6_stack(&mut rng, per_target)?;

    let total_ops = n_net + n_srv + n_cli + n_http + n_cnt + n_acme + n_tcp + n_v6;
    let total_states = s_net + s_srv + s_cli + s_http + s_cnt + s_acme + s_tcp + s_v6;
    let elapsed = started.elapsed();
    let secs = elapsed.as_secs_f64().max(1e-6);

    if !quiet {
        println!("=== uws Adversarial Protocol & State-Guided Parser Fuzzing Campaign ===");
        println!("PRNG seed: {seed:#018x} (state-transition feedback corpus active)");
        println!(
            "  [PASS] uws-net L2-L7 + SYN-cookie + 1-byte TCP + RFC 5961 RST/SYN : {:>9} cases ({:>3} states)",
            n_net, s_net
        );
        println!(
            "  [PASS] uws-tls server + low-order X25519 + ticket/binder forgery  : {:>9} cases ({:>3} states)",
            n_srv, s_srv
        );
        println!(
            "  [PASS] uws-tls client + MitM share + X.509/SAN/DER/PSS verifier   : {:>9} cases ({:>3} states)",
            n_cli, s_cli
        );
        println!(
            "  [PASS] uws-http parser + path-traversal + X-Origin-Verify gate    : {:>9} cases ({:>3} states)",
            n_http, s_http
        );
        println!(
            "  [PASS] uws-content-format UWSC binary table parser                : {:>9} cases ({:>3} states)",
            n_cnt, s_cnt
        );
        println!(
            "  [PASS] uws-gcp-codecs UWSTLS02 + CT JSON/HTTP/Base64 + staging CA guard : {:>9} cases ({:>3} states)",
            n_acme, s_acme
        );
        println!(
            "  [PASS] ClientTcpAssembler stream oracle + RFC 9112 HTTP framing   : {:>9} cases ({:>3} states)",
            n_tcp, s_tcp
        );
        println!(
            "  [PASS] IPv6 + ICMPv6/NDP (opt_len=0) + DHCPv6 + TCPv6 dual-stack  : {:>9} cases ({:>3} states)",
            n_v6, s_v6
        );
        println!(
            "Total verified hostile inputs: {} ({} distinct state tuples) in {:.2} s ({:.0} inputs/sec, 0 panics, 0 invariant violations)",
            total_ops,
            total_states,
            secs,
            (total_ops as f64) / secs
        );
    } else {
        eprintln!(
            "xtask: state-guided fuzz gate passed ({} hostile inputs, {} state tuples across 8 targets in {} ms)",
            total_ops,
            total_states,
            elapsed.as_millis()
        );
    }
    Ok(())
}
