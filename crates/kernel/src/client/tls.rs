//! Outbound TLS 1.3 over TCP port 443 HTTPS client driver.

use core::sync::atomic::Ordering;

use uws_content_format::Content;
use uws_gcp_codecs::http_deframe_ct;
use uws_net::{
    ClientTcpAssembler, ETHERTYPE_IPV4, EthFrame, IPV4_PROTO_TCP, Ipv4Packet, MIN_TX_BUF_LEN,
    NetState, TCP_ACK, TCP_FIN, TCP_MSS, TCP_PSH, TCP_RST, TCP_SYN, TcpSegment, TlsServerConfig,
    ipv4_eq, mac_eq, seq_add, seq_sub, tcp_ipv4_checksum_valid, write_tcp_ipv4_frame,
};
use uws_tls::x25519::x25519_basepoint;
use uws_tls::{
    ServerHelloParsed, TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA,
    TLS_CONTENT_CHANGE_CIPHER_SPEC, TLS_CONTENT_HANDSHAKE, TLS_GROUP_X25519,
    TLS_GROUP_X25519MLKEM768, build_client_hello_record_hybrid, check_record_complete,
    decrypt_tls13_record, derive_client_handshake_keys, derive_client_handshake_keys_hybrid,
    encrypt_tls13_record, parse_server_hello_record_into, server_flight_has_complete_finished,
    verify_tls13_server_flight,
};

use crate::arch;
use crate::println;
use crate::virtio_net::VirtioNet;

use super::http::drain_server_tx;
use super::{OUTBOUND_RNG_SEQ, copy_into_slice_at, next_outbound_random, shift_slice_left};

/// Wrap `rotate_tls_ephemeral_if_needed` behind a narrow `#[inline(never)]` boundary so
/// outer RX polling loops do not inline its entropy calls and 64-byte `LIVE_TLS_CFG` updates.
#[inline(never)]
fn rotate_tls_ephemeral_step(net: &NetState, tls_cfg: &mut TlsServerConfig) {
    crate::rotate_tls_ephemeral_if_needed(&net.mac, net, tls_cfg);
}

/// Send `flight[start_off..]` in `<= TCP_MSS` segments.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(id = TlsClientSendFlight, nic, globals(LIVE_NET), len(flight = 0..=11400), dae_len(tx = 1514))
fn send_tls13_flight_chunks(
    nic: &mut VirtioNet,
    net: &mut NetState,
    dst_ip: [u8; 4],
    local_port: u16,
    mut snd_nxt: u32,
    rcv_nxt: u32,
    flight: &[u8],
    start_off: usize,
    tx: &mut [u8; MIN_TX_BUF_LEN],
) {
    let mut off = start_off;
    while off < flight.len() {
        let chunk = (flight.len() - off).min(TCP_MSS);
        let end = off + chunk;
        if end > flight.len() {
            break;
        }
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let n = write_tcp_ipv4_frame(
            tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            local_port,
            443,
            snd_nxt,
            rcv_nxt,
            TCP_PSH | TCP_ACK,
            16384,
            false,
            &flight[off..end],
        );
        snd_nxt = seq_add(snd_nxt, chunk as u32);
        if n <= tx.len() {
            nic.send(&tx[..n]);
        }
        off = end;
    }
}

#[repr(C)]
struct HsLoopState {
    rx_tls_len: usize,
    snd_una: u32,
    snd_nxt: u32,
    rcv_nxt: u32,
    est_tick: u32,
    ch_base_seq: u32,
    tx_seq: u32,
    established: u16,
    ch_hs_len: u16,
    local_port: u16,
    done: u8,
    _pad: u8,
}

#[inline(never)]
/// @ct_contract(id = TlsMakeHsLoopState, exit_pub(sret, 0..40))
fn make_hs_loop_state(ch_base_seq: u32, ch_hs_len: u16, local_port: u16) -> HsLoopState {
    HsLoopState {
        rx_tls_len: 0,
        snd_una: ch_base_seq,
        snd_nxt: ch_base_seq,
        rcv_nxt: 0,
        est_tick: 0,
        ch_base_seq,
        tx_seq: 0,
        established: 0,
        ch_hs_len,
        local_port,
        done: 0,
        _pad: 0,
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(id = TlsClientHsRetxTick, nic, globals(LIVE_NET), cap(ch_rec = 1536, state = 40), dae_len(ch_rec = 1536, tx = 1514))
fn maybe_retransmit_hs_tick(
    nic: &mut VirtioNet,
    net: &mut NetState,
    dst_ip: [u8; 4],
    iss: u32,
    ch_rec: &[u8],
    hs_state: &HsLoopState,
    tick: u32,
    tx: &mut [u8; MIN_TX_BUF_LEN],
) {
    if hs_state.established == 0 && (tick == 600 || tick == 1600 || tick == 3200) {
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let retry_syn = write_tcp_ipv4_frame(
            tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            hs_state.local_port,
            443,
            iss,
            0,
            TCP_SYN,
            16384,
            true,
            &[],
        );
        if retry_syn <= tx.len() {
            nic.send(&tx[..retry_syn]);
        }
    } else if hs_state.established != 0
        && hs_state.rx_tls_len == 0
        && seq_sub(hs_state.snd_nxt, hs_state.snd_una) > 0
    {
        let since_est = tick.saturating_sub(hs_state.est_tick);
        if since_est == 250
            || since_est == 650
            || since_est == 1400
            || since_est == 2800
            || since_est == 4800
        {
            let acked_ch = seq_sub(hs_state.snd_una, hs_state.ch_base_seq) as usize;
            if acked_ch < ch_rec.len() {
                send_tls13_flight_chunks(
                    nic,
                    net,
                    dst_ip,
                    hs_state.local_port,
                    hs_state.snd_una,
                    hs_state.rcv_nxt,
                    ch_rec,
                    acked_ch,
                    tx,
                );
            }
        }
    }
}

const _: () = assert!(core::mem::size_of::<HsLoopState>() == 40);

#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(id = TlsClientHsRxFrame, globals(LIVE_NET), len(rx = 0..=2048), dae_len(rx_tls_buf = 24576), cap(state = 40), entry_pub(asm, rx_tls_buf, state), exit_pub(asm, rx_tls_buf, state), ret = u64_m3)
fn try_handle_tls13_hs_rx_frame(
    net: &NetState,
    dst_ip: [u8; 4],
    rx: &[u8],
    asm: &mut ClientTcpAssembler,
    rx_tls_buf: &mut [u8; 24576],
    state: &mut HsLoopState,
    tick: u32,
) -> u64 {
    let local_port = state.local_port;
    let ch_base_seq = state.ch_base_seq;
    let mut rx_tls_len = state.rx_tls_len.min(rx_tls_buf.len());
    let mut snd_una = state.snd_una;
    let mut snd_nxt = state.snd_nxt;
    let mut rcv_nxt = state.rcv_nxt;
    let mut est_tick = state.est_tick;
    let mut established: u64 = state.established as u64;

    let mut matched = false;
    let mut tx_flags = 0u8;
    let mut tx_seq = 0u32;
    let mut send_initial_ch = false;
    let mut got_new_tls_bytes = false;
    let mut done_now = false;

    if let Some(eth) = EthFrame::parse(rx)
        && mac_eq(&eth.dst_mac, &net.mac)
        && eth.ethertype == ETHERTYPE_IPV4
        && let Some(ip) = Ipv4Packet::parse(eth.payload)
        && ip.proto == IPV4_PROTO_TCP
        && ipv4_eq(&ip.src, &dst_ip)
        && ipv4_eq(&ip.dst, &net.ip)
        && tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
        && let Some(seg) = TcpSegment::parse(ip.payload)
        && seg.src_port == 443
        && seg.dst_port == local_port
    {
        matched = true;
        if (seg.flags & TCP_RST) != 0 {
            let valid_rst = if established == 0 {
                (seg.flags & TCP_ACK) != 0 && seg.ack == snd_nxt
            } else {
                seg.seq == rcv_nxt
            };
            if valid_rst {
                log_https_client_tcp_rst(established, rx_tls_len);
                done_now = true;
            }
        } else if established == 0 {
            if (seg.flags & (TCP_SYN | TCP_ACK | TCP_FIN)) == (TCP_SYN | TCP_ACK)
                && seg.ack == ch_base_seq
            {
                rcv_nxt = seq_add(seg.seq, 1);
                established = 1;
                est_tick = tick;
                tx_flags = TCP_ACK;
                tx_seq = snd_nxt;
                send_initial_ch = true;
            }
        } else if (seg.flags & TCP_SYN) == 0 && (seg.flags & TCP_ACK) != 0 {
            let ack_adv = seq_sub(seg.ack, snd_una);
            let unacked = seq_sub(snd_nxt, snd_una);
            if ack_adv > 0 && ack_adv <= unacked {
                snd_una = seg.ack;
            }
            let seg_fin = (seg.flags & TCP_FIN) != 0;
            let mut ing_rcv = rcv_nxt;
            let (appended, fin_now, need_ack) = asm.ingest(
                &mut ing_rcv,
                seg.seq,
                seg.payload,
                seg_fin,
                rx_tls_buf,
                &mut rx_tls_len,
            );
            rcv_nxt = ing_rcv;
            rx_tls_len = rx_tls_len.min(rx_tls_buf.len());
            got_new_tls_bytes = appended;
            let mut flags = TCP_ACK;
            if fin_now {
                rcv_nxt = seq_add(rcv_nxt, 1);
                flags = TCP_FIN | TCP_ACK;
                done_now = true;
            }
            if need_ack {
                tx_flags = flags;
                tx_seq = snd_nxt;
                if fin_now {
                    snd_nxt = seq_add(snd_nxt, 1);
                }
            }
        }
    }

    if matched {
        state.rx_tls_len = rx_tls_len.min(rx_tls_buf.len());
        state.snd_una = snd_una;
        state.snd_nxt = snd_nxt;
        state.rcv_nxt = rcv_nxt;
        state.est_tick = est_tick;
        state.tx_seq = tx_seq;
        state.established = established as u16;
        if done_now {
            state.done = 1;
        }
    }
    u64::from(matched)
        | (u64::from(tx_flags) << 8)
        | (u64::from(send_initial_ch) << 16)
        | (u64::from(got_new_tls_bytes) << 24)
}

/// Inspect one received Ethernet frame for the active outbound TLS 1.3 app-data TCP connection.
/// Sets `*matched = true` if the frame belongs to this connection and returns the TX reply
/// length (`0` if no TX reply is needed, or `>= 54` written into `tx`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn try_handle_tls13_app_rx_frame(
    net: &mut NetState,
    dst_ip: [u8; 4],
    local_port: u16,
    rx: &[u8],
    snd_una: &mut u32,
    snd_nxt: &mut u32,
    rcv_nxt: &mut u32,
    asm: &mut ClientTcpAssembler,
    rx_tls_buf: &mut [u8; 24576],
    rx_tls_len: &mut usize,
    done_out: &mut bool,
    tx: &mut [u8; MIN_TX_BUF_LEN],
    matched: &mut bool,
) -> usize {
    *done_out = false;
    let Some(eth) = EthFrame::parse(rx) else {
        *matched = false;
        return 0;
    };
    if !mac_eq(&eth.dst_mac, &net.mac) || eth.ethertype != ETHERTYPE_IPV4 {
        *matched = false;
        return 0;
    }
    let Some(ip) = Ipv4Packet::parse(eth.payload) else {
        *matched = false;
        return 0;
    };
    if ip.proto != IPV4_PROTO_TCP || !ipv4_eq(&ip.src, &dst_ip) || !ipv4_eq(&ip.dst, &net.ip) {
        *matched = false;
        return 0;
    }
    if !tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload) {
        *matched = false;
        return 0;
    }
    let Some(seg) = TcpSegment::parse(ip.payload) else {
        *matched = false;
        return 0;
    };
    if seg.src_port != 443 || seg.dst_port != local_port {
        *matched = false;
        return 0;
    }
    *matched = true;
    if (seg.flags & TCP_RST) != 0 {
        if seg.seq == *rcv_nxt {
            *done_out = true;
        }
        return 0;
    }
    if (seg.flags & TCP_SYN) != 0 || (seg.flags & TCP_ACK) == 0 {
        return 0;
    }
    let ack_adv = seq_sub(seg.ack, *snd_una);
    let unacked = seq_sub(*snd_nxt, *snd_una);
    if ack_adv > 0 && ack_adv <= unacked {
        *snd_una = seg.ack;
    }
    let seg_fin = (seg.flags & TCP_FIN) != 0;
    let (_appended, fin_now, need_ack) = asm.ingest(
        rcv_nxt,
        seg.seq,
        seg.payload,
        seg_fin,
        rx_tls_buf,
        rx_tls_len,
    );
    *rx_tls_len = (*rx_tls_len).min(rx_tls_buf.len());
    let mut flags = TCP_ACK;
    if fin_now {
        *rcv_nxt = seq_add(*rcv_nxt, 1);
        flags = TCP_FIN | TCP_ACK;
        *done_out = true;
    }
    let mut tx_len: usize = 0;
    if need_ack {
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let n = write_tcp_ipv4_frame(
            tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            local_port,
            443,
            *snd_nxt,
            *rcv_nxt,
            flags,
            16384,
            false,
            &[],
        );
        if fin_now {
            *snd_nxt = seq_add(*snd_nxt, 1);
        }
        tx_len = n;
    }
    tx_len
}

/// Allow P-256 chains on outbound TLS connections to `*.googleapis.com`
/// (case-insensitive ASCII suffix check requiring a non-empty leading label).
#[inline]
fn is_googleapis_host(sni_host: &[u8]) -> bool {
    const SUFFIX: &[u8] = b".googleapis.com";
    if sni_host.len() <= SUFFIX.len() || sni_host[0] == b'.' {
        return false;
    }
    let start = sni_host.len() - SUFFIX.len();
    let mut i = 0usize;
    while i < SUFFIX.len() {
        let b = sni_host[start + i].to_ascii_lowercase();
        if b != SUFFIX[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Perform a synchronous outbound HTTPS (TLS 1.3 over TCP port 443) request
/// using a CSPRNG ephemeral port and ISN, returning the decrypted HTTP/1.1 response in `out_resp[..resp_len]`.
///
/// # Boundary Contract
/// - Requires `net.router_mac_known`, `1 <= sni_host.len() <= 64`, and `1 <= http_req.len() <= 11264`;
///   returns `None` otherwise.
/// - Retries `https_tls13_exchange_once` up to 3 times with 1s `wait_servicing_https` backoff.
/// - Returns `Some(resp_len)` with `1 <= resp_len <= 16384` decrypted bytes in `out_resp[..resp_len]`,
///   or `None` after all 3 attempts fail.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
///
/// @ct_contract(id = TlsClientExchange, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, OUTBOUND_RNG_SEQ, LAST_UNIX_SECS), dae(sni_host, is_head, allow_p256), m3_stack_secret(http_req), len(http_req = 1..=11264), dae_len(out_resp = 16384), ret = opt_usize(0..=16384))
pub fn https_tls13_exchange(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    dst_ip: [u8; 4],
    sni_host: &[u8],
    http_req: &[u8],
    out_resp: &mut [u8; 16384],
    is_head: bool,
    allow_p256: bool,
) -> Option<usize> {
    if !net.router_mac_known
        || sni_host.is_empty()
        || sni_host.len() > 64
        || http_req.is_empty()
        || http_req.len() > 11264
    {
        return None;
    }
    let allow_p256 = allow_p256 || is_googleapis_host(sni_host);
    for _attempt in 0..3u8 {
        if let Some(n) = https_tls13_exchange_once(
            nic, net, content, tls_cfg, dst_ip, sni_host, http_req, out_resp, is_head, allow_p256,
        ) {
            return Some(n);
        }
        super::secret_manager::boot_sleep_secs(1);
    }
    println!("uws: https_tls13_exchange failed after 3 attempts");
    None
}

/// Execute a single outbound TLS 1.3 over TCP `:443` request/response exchange.
///
/// # Boundary Contract
/// - Caller (`https_tls13_exchange`) guarantees `1 <= sni_host.len() <= 64` and `1 <= http_req.len() <= 11264`.
/// - Uses stack-local `ch_rec: [u8; 1536]`, `rx_tls_buf: [u8; 24576]`, and `out_flight: ZeroizeBuf<11456>`;
///   zeroizes ephemeral X25519 private key and traffic keys before returning.
/// - Returns `Some(resp_len)` with `1 <= resp_len <= 16384` in `out_resp[..resp_len]`, or `None`.
/// - Marked `#[inline(never)]` so M2 certifies a single attempt modularly apart from the 3-attempt retry loop.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
///
/// @ct_contract(id = TlsClientExchangeOnce, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, OUTBOUND_RNG_SEQ, LAST_UNIX_SECS), dae(sni_host, is_head, allow_p256), m3_stack_secret(http_req), len(http_req = 1..=11264), dae_len(out_resp = 16384), ret = opt_usize_split(0..=16384))
fn https_tls13_exchange_once(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    dst_ip: [u8; 4],
    sni_host: &[u8],
    http_req: &[u8],
    out_resp: &mut [u8; 16384],
    is_head: bool,
    allow_p256: bool,
) -> Option<usize> {
    let is_head_req = is_head;
    let (_, local_port, iss) = next_outbound_random(net, b"TLSCLNT0");
    let seq1 = OUTBOUND_RNG_SEQ.fetch_add(1, Ordering::Relaxed);
    let seq2 = OUTBOUND_RNG_SEQ.fetch_add(1, Ordering::Relaxed);
    let seq3 = OUTBOUND_RNG_SEQ.fetch_add(1, Ordering::Relaxed);
    let client_random = arch::hardware_entropy_32(b"CLNTRAND", &net.mac, seq1);
    let session_id = arch::hardware_entropy_32(b"CLNTSESS", &net.mac, seq2);
    let client_x25519_priv =
        arch::ZeroizeBuf(arch::hardware_entropy_32(b"CLNTX255", &net.mac, seq3));
    let client_x25519_pub = x25519_basepoint(&client_x25519_priv);

    let mut mlkem_ek = [0u8; 1184];
    let mut mlkem_dk = arch::ZeroizeBuf::<2400>::new();
    if !generate_client_mlkem_keypair(&net.mac, &mut mlkem_ek, &mut mlkem_dk) {
        return None;
    }

    let mut ch_rec = [0u8; 1536];
    let ch_rec_len = build_client_hello_record_hybrid(
        sni_host,
        &client_random,
        &session_id,
        &mlkem_ek,
        &client_x25519_pub,
        allow_p256,
        &mut ch_rec,
    );
    if ch_rec_len < 6 || ch_rec_len > ch_rec.len() {
        return None;
    }

    let mut tx = [0u8; MIN_TX_BUF_LEN];
    net.ip_id = net.ip_id.wrapping_add(1).max(1);
    let syn_n = write_tcp_ipv4_frame(
        &mut tx,
        &net.router_mac,
        &net.mac,
        &net.ip,
        &dst_ip,
        net.ip_id,
        local_port,
        443,
        iss,
        0,
        TCP_SYN,
        16384,
        true,
        &[],
    );
    if syn_n <= tx.len() {
        nic.send(&tx[..syn_n]);
    }

    let ch_base_seq = seq_add(iss, 1);
    let mut asm = ClientTcpAssembler::new();
    let mut rx_tls_buf = [0u8; 24576];
    let mut hs_state = make_hs_loop_state(ch_base_seq, (ch_rec_len - 5) as u16, local_port);
    let mut resp_len = 0usize;
    let mut hs_poll = HsPoll::need_more();

    'hs: for tick in 0..8000u32 {
        maybe_retransmit_hs_tick(
            nic,
            net,
            dst_ip,
            iss,
            &ch_rec[..ch_rec_len],
            &hs_state,
            tick,
            &mut tx,
        );

        let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
        for _ in 0..64usize {
            let mut out_flags: u64 = 0;

            let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
            if had == 0 {
                break;
            }
            let frame_len = core::hint::black_box(frame_len);
            if frame_len > 0 && frame_len <= uws_net::VIRTIO_BUF_CAPACITY {
                let f = try_handle_tls13_hs_rx_frame(
                    net,
                    dst_ip,
                    &rx_buf[..frame_len],
                    &mut asm,
                    &mut rx_tls_buf,
                    &mut hs_state,
                    tick,
                );
                if (f & 1) != 0 {
                    out_flags = f;
                } else if let Some(slot) = nic.acquire_tx_slot() {
                    // SAFETY: `slot` is free from `acquire_tx_slot()`; `handle_frame_https` writes
                    // only public headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
                    let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
                    let bg_reply =
                        net.handle_frame_https(content, tls_cfg, &rx_buf[..frame_len], tx_slice);
                    if let Some(n) = bg_reply
                        && n <= tx_slice.len()
                    {
                        let meta = net.last_tx_meta;
                        nic.commit_tx_slot(slot, n, meta);
                        rotate_tls_ephemeral_step(net, tls_cfg);
                        drain_server_tx(nic, net, content, &mut tx);
                    }
                }
                crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
            }
            let client_tx_flags = ((out_flags >> 8) & 0xff) as u8;
            let send_initial_ch = ((out_flags >> 16) & 1) != 0;
            let got_new_tls_bytes = ((out_flags >> 24) & 1) != 0;
            rotate_tls_ephemeral_step(net, tls_cfg);
            if client_tx_flags != 0 {
                net.ip_id = net.ip_id.wrapping_add(1).max(1);
                let n = write_tcp_ipv4_frame(
                    &mut tx,
                    &net.router_mac,
                    &net.mac,
                    &net.ip,
                    &dst_ip,
                    net.ip_id,
                    hs_state.local_port,
                    443,
                    hs_state.tx_seq,
                    hs_state.rcv_nxt,
                    client_tx_flags,
                    16384,
                    false,
                    &[],
                );
                if n <= tx.len() {
                    nic.send(&tx[..n]);
                }
                if send_initial_ch {
                    send_tls13_flight_chunks(
                        nic,
                        net,
                        dst_ip,
                        hs_state.local_port,
                        hs_state.snd_nxt,
                        hs_state.rcv_nxt,
                        &ch_rec[..ch_rec_len],
                        0,
                        &mut tx,
                    );
                    hs_state.snd_nxt = seq_add(hs_state.snd_nxt, ch_rec_len as u32);
                }
            }

            if got_new_tls_bytes {
                let cur_rx = hs_state.rx_tls_len.min(rx_tls_buf.len());
                let ch_hs_len = (hs_state.ch_hs_len as usize).min(1531);
                if ch_hs_len == 0 {
                    return None;
                }
                hs_poll = try_complete_client_handshake(
                    sni_host,
                    &ch_rec[5..5 + ch_hs_len],
                    &client_x25519_priv,
                    &mlkem_dk,
                    &rx_tls_buf[..cur_rx],
                    allow_p256,
                );
                if hs_poll.status == HS_POLL_FAILED {
                    log_tls13_hs_failed(hs_poll.fail_code);
                    return None;
                }
                if hs_poll.status == HS_POLL_COMPLETE {
                    break 'hs;
                }
            }
            if hs_state.done != 0 {
                return None;
            }
        }
        if hs_state.done != 0 {
            return None;
        }
        nic.idle_wait();
    }
    if hs_poll.status != HS_POLL_COMPLETE {
        log_https_client_hs_timeout(hs_state.established as u64, hs_state.rx_tls_len);
        return None;
    }
    let cur_rx = hs_state.rx_tls_len.min(rx_tls_buf.len());
    let c_fin_rec = hs_poll.c_fin_rec;
    let c_fin_len = hs_poll.c_fin_len;
    let consumed = hs_poll.consumed;
    let negotiated_group = hs_poll.negotiated_group;
    let cipher_suite = hs_poll.cipher_suite;
    hs_poll.c_ap_keys.cipher_suite = cipher_suite;
    hs_poll.s_ap_keys.cipher_suite = cipher_suite;
    log_tls13_client_group(negotiated_group);
    let flight_base_seq = hs_state.snd_nxt;
    hs_state.snd_una = flight_base_seq;

    let mut out_flight = arch::ZeroizeBuf::<11456>::new();
    let total_out = build_client_fin_and_http_flight(
        &hs_poll.c_ap_keys,
        &c_fin_rec,
        c_fin_len,
        http_req,
        &mut out_flight,
    );
    hs_poll.c_ap_keys.zeroize();
    if total_out == 0 || total_out > 11400 {
        hs_poll.s_ap_keys.zeroize();
        return None;
    }

    send_tls13_flight_chunks(
        nic,
        net,
        dst_ip,
        hs_state.local_port,
        flight_base_seq,
        hs_state.rcv_nxt,
        &out_flight[..total_out],
        0,
        &mut tx,
    );
    hs_state.snd_nxt = seq_add(flight_base_seq, total_out as u32);

    let consumed = consumed.min(cur_rx);
    hs_state.rx_tls_len = cur_rx - consumed;
    shift_slice_left(&mut rx_tls_buf, consumed, cur_rx);

    let res = read_tls13_app_response(
        nic,
        net,
        content,
        tls_cfg,
        dst_ip,
        hs_state.local_port,
        flight_base_seq,
        &out_flight[..total_out],
        &mut hs_state.snd_una,
        &mut hs_state.snd_nxt,
        &mut hs_state.rcv_nxt,
        &mut asm,
        &hs_poll.s_ap_keys,
        &mut rx_tls_buf,
        &mut hs_state.rx_tls_len,
        out_resp,
        &mut resp_len,
        is_head_req,
        hs_state.done != 0,
    );
    hs_poll.s_ap_keys.zeroize();
    res
}

const HS_FAIL_SERVER_HELLO: u8 = 1;
const HS_FAIL_UNEXPECTED_OUTER: u8 = 2;
const HS_FAIL_RECORD_AEAD: u8 = 3;
const HS_FAIL_UNEXPECTED_INNER: u8 = 4;
const HS_FAIL_STREAM_OVERFLOW: u8 = 5;

#[inline(never)]
fn log_tls13_hs_failed(code: u8) {
    println!("uws: tls13 client handshake rejected (code=", code, ")");
}

#[inline(never)]
fn log_https_client_tcp_rst(established: u64, rx_tls_len: usize) {
    println!(
        "uws: https client tcp rst (established=",
        established, ", rx_tls_len=", rx_tls_len, ")"
    );
}

#[inline(never)]
fn log_https_client_hs_timeout(established: u64, rx_tls_len: usize) {
    println!(
        "uws: https client hs timeout (established=",
        established, ", rx_tls_len=", rx_tls_len, ")"
    );
}

#[inline(never)]
/// @ct_contract(id = GenerateClientMlKemKeypair, globals(OUTBOUND_RNG_SEQ), dae(mac), exit_pub(out_ek), ret = bool)
fn generate_client_mlkem_keypair(
    mac: &[u8; 6],
    out_ek: &mut [u8; 1184],
    out_dk: &mut [u8; 2400],
) -> bool {
    let seq_d = OUTBOUND_RNG_SEQ.fetch_add(1, Ordering::Relaxed);
    let seq_z = OUTBOUND_RNG_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = arch::ZeroizeBuf(arch::hardware_entropy_32(b"CLNTMLKD", mac, seq_d));
    let z = arch::ZeroizeBuf(arch::hardware_entropy_32(b"CLNTMLKZ", mac, seq_z));
    let mut scratch = uws_tls::mlkem::MlKemScratch::new();
    let ok = uws_tls::mlkem::keygen_into(&d, &z, out_ek, out_dk, &mut scratch);
    scratch.zeroize();
    if !ok {
        let mut i = 0usize;
        while i < out_ek.len() {
            out_ek[i] = 0;
            i += 1;
        }
        let mut j = 0usize;
        while j < out_dk.len() {
            out_dk[j] = 0;
            j += 1;
        }
    }
    arch::ct_release_slice(out_ek);

    ok
}

#[inline(never)]
/// @ct_contract(id = DecapsMlKem768IntoSs, m3_secret(dk), ret = bool)
fn decaps_mlkem768_into_ss(dk: &[u8; 2400], ct: &[u8; 1088], out_ss: &mut [u8; 32]) -> bool {
    let mut scratch = uws_tls::mlkem::MlKemScratch::new();
    let ok = uws_tls::mlkem::decaps_into(dk, ct, out_ss, &mut scratch);
    scratch.zeroize();
    ok
}

#[inline(never)]
fn log_tls13_client_group(group: u16) {
    if group == TLS_GROUP_X25519MLKEM768 {
        println!("uws: tls13 client negotiated X25519MLKEM768");
    } else if group == TLS_GROUP_X25519 {
        println!("uws: tls13 client negotiated X25519");
    }
}

const HS_POLL_NEED_MORE: u8 = 0;
const HS_POLL_COMPLETE: u8 = 1;
const HS_POLL_FAILED: u8 = 2;

#[repr(C)]
struct HsPoll {
    c_fin_rec: [u8; 58],
    _fin_pad: [u8; 6],
    c_fin_len: usize,
    consumed: usize,
    negotiated_group: u16,
    cipher_suite: u16,
    status: u8,
    fail_code: u8,
    _pad: [u8; 2],
    c_ap_keys: uws_tls::TrafficKeys,
    _c_ap_pad: u16,
    s_ap_keys: uws_tls::TrafficKeys,
    _s_ap_pad: u16,
}

const _: () = assert!(core::mem::size_of::<HsPoll>() == 184);

impl HsPoll {
    #[inline(always)]
    const fn zeroed_keys() -> uws_tls::TrafficKeys {
        uws_tls::TrafficKeys {
            cipher_suite: 0,
            key: [0u8; 32],
            iv: [0u8; 12],
        }
    }

    #[inline(always)]
    fn need_more() -> Self {
        make_hs_poll_status(HS_POLL_NEED_MORE, 0)
    }

    #[inline(always)]
    fn failed(code: u8) -> Self {
        make_hs_poll_status(HS_POLL_FAILED, code)
    }
}

#[inline(never)]
/// @ct_contract(id = TlsMakeHsPollStatus, exit_pub(sret, 0..88))
fn make_hs_poll_status(status: u8, fail_code: u8) -> HsPoll {
    HsPoll {
        c_fin_rec: [0u8; 58],
        _fin_pad: [0u8; 6],
        c_fin_len: 0,
        consumed: 0,
        negotiated_group: 0,
        cipher_suite: 0,
        status,
        fail_code,
        _pad: [0u8; 2],
        c_ap_keys: HsPoll::zeroed_keys(),
        _c_ap_pad: 0,
        s_ap_keys: HsPoll::zeroed_keys(),
        _s_ap_pad: 0,
    }
}

struct ClientHsGuard(uws_tls::ClientHandshakeKeys);

impl Drop for ClientHsGuard {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Concatenate the prebuilt Client Finished record (`c_fin_rec[..c_fin_len]`) with the
/// encrypted HTTP request record inside `out_flight` and return the total byte length.
///
/// # Boundary Contract
/// - Requires `c_fin_len <= 64`, `1 <= http_req.len() <= 11264`, and `c_fin_len + http_req.len() + 22 <= 11456`.
/// - Writes `out_flight[..total_out]` (`out_flight: &mut [u8; 11456]`) and returns `total_out <= 11456`,
///   or `0` on invalid bounds / encryption failure.
/// - Marked `#[inline(never)]` so `https_tls13_exchange_once` passes `&mut *out_flight` at a
///   constant stack offset/length instead of slicing a local stack buffer at dynamic `c_fin_len`.
#[inline(always)]
fn build_client_fin_and_http_flight(
    c_ap_keys: &uws_tls::TrafficKeys,
    c_fin_rec: &[u8; 58],
    c_fin_len: usize,
    http_req: &[u8],
    out_flight: &mut [u8; 11456],
) -> usize {
    if c_fin_len != 58 || http_req.is_empty() || http_req.len() > 11264 {
        return 0;
    }
    let mut req_rec = [0u8; 11392];
    let req_rec_len = encrypt_tls13_record(
        c_ap_keys,
        0,
        TLS_CONTENT_APPLICATION_DATA,
        http_req,
        &mut req_rec,
    );
    if req_rec_len == 0 || req_rec_len > req_rec.len() || 58 + req_rec_len > 11400 {
        return 0;
    }
    out_flight[..58].copy_from_slice(c_fin_rec);
    copy_into_slice_at(out_flight, 58, &req_rec[..req_rec_len]);
    58 + req_rec_len
}

/// Check if `rx_buf` contains the complete server handshake flight (`ServerHello` .. `Finished`),
/// reassembling handshake messages fragmented across multiple TLS 1.3 records (RFC 8446 §5.1),
/// and verifying the X.509v3 certificate chain, UTC `notBefore`/`notAfter` validity window,
/// `SubjectAltName` hostname (`sni_host`), TLS 1.3 `CertificateVerify` signature, and `Finished`
/// MAC before deriving application keys.
///
/// # Boundary Contract
/// - Inputs: `sni_host` (`1..=64` B), `ch_hs` (`<= 251` B ClientHello handshake body),
///   `client_x25519_priv: &[u8; 32]` (secret), `rx_buf: &[u8]` (`<= 24576` B TLS record stream).
/// - Uses stack-local `pt: ZeroizeBuf<16640>` and `hs_stream: ZeroizeBuf<12288>`; scrubs derived
///   handshake keys via `ClientHsGuard` on all exit paths.
/// - Returns `HsPoll::Complete((c_fin_rec, c_fin_len, c_ap_keys, s_ap_keys, consumed))` with
///   `c_fin_len <= 64` and `consumed <= rx_buf.len()`, `HsPoll::NeedMore`, or `HsPoll::Failed(reason)`.
/// - Marked `#[inline(never)]` so M2 certifies TLS 1.3 handshake verification modularly.
#[inline(never)]
///
/// @ct_contract(id = TlsClientHandshake, sret_size = 184, globals(LAST_UNIX_SECS), dae(sni_host, allow_p256), cap(ch_hs = 1531, rx_buf = 24576), len(ch_hs = 1..=1531, rx_buf = 0..=24576), m3_stack_secret(client_x25519_priv, mlkem_dk))
fn try_complete_client_handshake(
    sni_host: &[u8],
    ch_hs: &[u8],
    client_x25519_priv: &[u8; 32],
    mlkem_dk: &[u8; 2400],
    rx_buf: &[u8],
    allow_p256: bool,
) -> HsPoll {
    // Caller passes &ch_rec[5..cur_ch_end] with 1 <= ch_hs.len() <= 1531.
    if check_record_complete(rx_buf).is_none() {
        return HsPoll::need_more();
    }
    let mut sh = ServerHelloParsed::empty();
    if !parse_server_hello_record_into(rx_buf, &mut sh) {
        return HsPoll::failed(HS_FAIL_SERVER_HELLO);
    }
    let sh_rec_len = sh.record_len;
    if sh_rec_len < 5 || sh_rec_len > rx_buf.len() {
        return HsPoll::failed(HS_FAIL_SERVER_HELLO);
    }
    let mut hs = if sh.key_share_group == TLS_GROUP_X25519MLKEM768 {
        let mut mlkem_ss = arch::ZeroizeBuf::<32>::new();
        if !decaps_mlkem768_into_ss(mlkem_dk, &sh.server_mlkem_ct, &mut mlkem_ss) {
            return HsPoll::failed(HS_FAIL_SERVER_HELLO);
        }
        let k = ClientHsGuard(derive_client_handshake_keys_hybrid(
            ch_hs,
            &rx_buf[5..sh_rec_len],
            &sh,
            client_x25519_priv,
            &mlkem_ss,
        ));
        if !k.0.valid_shared_secret {
            return HsPoll::failed(HS_FAIL_SERVER_HELLO);
        }
        k
    } else if sh.key_share_group == TLS_GROUP_X25519 {
        let k = ClientHsGuard(derive_client_handshake_keys(
            ch_hs,
            &rx_buf[5..sh_rec_len],
            &sh,
            client_x25519_priv,
        ));
        if !k.0.valid_shared_secret {
            return HsPoll::failed(HS_FAIL_SERVER_HELLO);
        }
        k
    } else {
        return HsPoll::failed(HS_FAIL_SERVER_HELLO);
    };
    hs.0.s_hs_keys.cipher_suite = sh.cipher_suite;

    #[repr(C)]
    struct HsCertBufs {
        cv_buf: [u8; 12288],
        _gap: [u64; 2],
        hs_stream: arch::ZeroizeBuf<12288>,
    }

    let mut pos = sh_rec_len;
    let mut s_hs_seq = 0u64;
    let mut ccs_seen: u8 = 0;
    let mut pt = arch::ZeroizeBuf::<16640>::new();
    let mut cert_bufs = HsCertBufs {
        cv_buf: [0u8; 12288],
        _gap: [1u64; 2],
        hs_stream: arch::ZeroizeBuf::<12288>::new(),
    };
    let mut hs_len = 0usize;
    let now_unix = arch::unix_time_secs();
    let mut fail_code: u32 = 0;

    while pos < rx_buf.len() {
        let Some(rec_len) = check_record_complete(&rx_buf[pos..]) else {
            return HsPoll::need_more();
        };
        let outer_type = rx_buf[pos];
        if outer_type == TLS_CONTENT_CHANGE_CIPHER_SPEC {
            if ccs_seen != 0
                || rec_len != 6
                || rx_buf[pos + 1] != 0x03
                || rx_buf[pos + 2] != 0x03
                || rx_buf[pos + 3] != 0x00
                || rx_buf[pos + 4] != 0x01
                || rx_buf[pos + 5] != 0x01
            {
                fail_code = HS_FAIL_UNEXPECTED_OUTER as u32;
                break;
            }
            ccs_seen = 1;
            pos += rec_len;
            continue;
        }
        if outer_type != TLS_CONTENT_APPLICATION_DATA {
            fail_code = HS_FAIL_UNEXPECTED_OUTER as u32;
            break;
        }
        let Some((inner_type, plen)) = decrypt_tls13_record(
            &hs.0.s_hs_keys,
            s_hs_seq,
            &rx_buf[pos..pos + rec_len],
            &mut *pt,
        ) else {
            fail_code = HS_FAIL_RECORD_AEAD as u32;
            break;
        };
        s_hs_seq += 1;
        pos += rec_len;

        if inner_type != TLS_CONTENT_HANDSHAKE {
            fail_code = HS_FAIL_UNEXPECTED_INNER as u32;
            break;
        }
        if plen == 0
            || hs_len > cert_bufs.hs_stream.len()
            || plen > cert_bufs.hs_stream.len() - hs_len
        {
            fail_code = HS_FAIL_STREAM_OVERFLOW as u32;
            break;
        }
        copy_into_slice_at(&mut *cert_bufs.hs_stream, hs_len, &pt[..plen]);
        hs_len += plen;

        match server_flight_has_complete_finished(&cert_bufs.hs_stream[..hs_len]) {
            Err(code) => {
                fail_code = code as u32;
                break;
            }
            Ok(false) => continue,
            Ok(true) => {
                let mut c_fin_buf = [0u8; 64];
                hs.0.valid_shared_secret = true;
                hs.0.cipher_suite = sh.cipher_suite;
                hs.0.c_hs_keys.cipher_suite = sh.cipher_suite;
                cert_bufs.cv_buf = [0u8; 12288];
                match verify_tls13_server_flight(
                    ch_hs,
                    &rx_buf[5..sh_rec_len],
                    &cert_bufs.hs_stream[..hs_len],
                    &hs.0,
                    sni_host,
                    now_unix,
                    allow_p256,
                    &mut cert_bufs.cv_buf,
                    &mut c_fin_buf,
                ) {
                    Ok((c_fin_len, c_ap_keys, s_ap_keys)) => {
                        let mut c_fin_rec = [0u8; 58];
                        c_fin_rec.copy_from_slice(&c_fin_buf[..58]);
                        return HsPoll {
                            c_fin_rec,
                            _fin_pad: [0u8; 6],
                            c_fin_len,
                            consumed: pos,
                            negotiated_group: sh.key_share_group,
                            cipher_suite: sh.cipher_suite,
                            status: HS_POLL_COMPLETE,
                            fail_code: 0,
                            _pad: [0u8; 2],
                            c_ap_keys,
                            _c_ap_pad: 0,
                            s_ap_keys,
                            _s_ap_pad: 0,
                        };
                    }
                    Err(code) => {
                        fail_code = code as u32;
                        break;
                    }
                }
            }
        }
    }
    if fail_code != 0 {
        return HsPoll::failed(fail_code as u8);
    }
    HsPoll::need_more()
}

#[inline(never)]
fn log_app_record_decrypt_failed(s_ap_seq: u64, resp_len: usize) {
    println!(
        "uws: https app record decrypt failed (s_ap_seq=",
        s_ap_seq, ", resp_len=", resp_len, ")"
    );
}

const DRAIN_DONE_BIT: u64 = 1u64 << 63;

/// Drain and decrypt all complete TLS 1.3 application-data records currently buffered in
/// `rx_tls_buf[..*rx_tls_len]`, appending plaintext into `out_resp[..*resp_len]`.
///
/// Returns the updated `s_ap_seq` with `DRAIN_DONE_BIT` set if a decrypt error or TLS alert terminated the stream.
#[inline(never)]
fn drain_tls13_app_records(
    s_ap_keys: &uws_tls::TrafficKeys,
    mut s_ap_seq: u64,
    rx_tls_buf: &mut [u8; 24576],
    rx_tls_len: &mut usize,
    out_resp: &mut [u8; 16384],
    resp_len: &mut usize,
) -> u64 {
    let mut pt = arch::ZeroizeBuf::<16640>::new();
    loop {
        let cur_rx = (*rx_tls_len).min(rx_tls_buf.len());
        let Some(rec_len) = check_record_complete(&rx_tls_buf[..cur_rx]) else {
            return s_ap_seq & !DRAIN_DONE_BIT;
        };
        let rec_len = rec_len.min(cur_rx);
        if rx_tls_buf[0] != TLS_CONTENT_APPLICATION_DATA {
            // Reject unauthenticated plaintext non-ApplicationData records post-Finished.
            *resp_len = 0;
            return s_ap_seq | DRAIN_DONE_BIT;
        }
        if s_ap_seq >= DRAIN_DONE_BIT - 1 {
            *resp_len = 0;
            return s_ap_seq | DRAIN_DONE_BIT;
        }
        let Some((ctype, plen)) =
            decrypt_tls13_record(s_ap_keys, s_ap_seq, &rx_tls_buf[..rec_len], &mut *pt)
        else {
            log_app_record_decrypt_failed(s_ap_seq, *resp_len);
            *resp_len = 0;
            return s_ap_seq | DRAIN_DONE_BIT;
        };
        s_ap_seq = s_ap_seq.wrapping_add(1);
        let rem = cur_rx - rec_len;
        shift_slice_left(&mut *rx_tls_buf, rec_len, cur_rx);
        *rx_tls_len = rem;

        if ctype == TLS_CONTENT_APPLICATION_DATA {
            let cur_resp = (*resp_len).min(out_resp.len());
            let avail = out_resp.len() - cur_resp;
            if plen > avail || plen > pt.len() {
                *resp_len = 0;
                return s_ap_seq | DRAIN_DONE_BIT;
            }
            copy_into_slice_at(&mut *out_resp, cur_resp, &pt[..plen]);
            *resp_len = cur_resp + plen;
        } else if ctype == TLS_CONTENT_ALERT {
            if plen != 2 || pt[0] == 2 || pt[1] != 0 {
                *resp_len = 0;
            }
            return s_ap_seq | DRAIN_DONE_BIT;
        } else if ctype != TLS_CONTENT_HANDSHAKE || plen == 0 {
            // RFC 8446 §5.2/§5.4: reject inner CCS, unknown types, and zero-length Handshake records.
            *resp_len = 0;
            return s_ap_seq | DRAIN_DONE_BIT;
        }
        // Ignore non-empty TLS_CONTENT_HANDSHAKE (e.g. NewSessionTicket)
    }
}

/// Check whether `out_resp[..resp_len]` contains a complete (or invalid) HTTP/1.1 response.
#[inline(never)]
fn check_http_resp_complete(out_resp: &[u8; 16384], resp_len: usize, is_head_req: bool) -> bool {
    if resp_len == 0 || resp_len > out_resp.len() {
        return false;
    }
    let desc =
        arch::ct_release_http_framing(&http_deframe_ct(&out_resp[..], resp_len, is_head_req));
    desc.complete || !desc.valid
}

/// Retransmit unacknowledged segments of `out_flight[acked_off..]` in `<= TCP_MSS` chunks.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn retransmit_tls13_flight(
    nic: &mut VirtioNet,
    net: &mut NetState,
    dst_ip: [u8; 4],
    local_port: u16,
    flight_base_seq: u32,
    rcv_nxt: u32,
    acked_off: usize,
    out_flight: &[u8],
    tx: &mut [u8; MIN_TX_BUF_LEN],
) {
    let mut off = acked_off;
    while off < out_flight.len() {
        let chunk = (out_flight.len() - off).min(TCP_MSS);
        let end = off + chunk;
        if end > out_flight.len() {
            break;
        }
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let rseq = seq_add(flight_base_seq, off as u32);
        let n = write_tcp_ipv4_frame(
            tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            local_port,
            443,
            rseq,
            rcv_nxt,
            TCP_PSH | TCP_ACK,
            16384,
            false,
            &out_flight[off..end],
        );
        if n <= tx.len() {
            nic.send(&tx[..n]);
        }
        off = end;
    }
}

/// Clamp and convert final `*resp_len` into `Option<usize>` (`<= 16384`).
/// Marked `#[inline(never)]` taking `&mut usize` so LLVM reloads `*resp_len` directly from
/// `BufferRw` after the poll loop instead of caching it in an uninitialized loop-header spill slot.
#[inline(never)]
fn finish_app_response(resp_len: &mut usize) -> Option<usize> {
    let n = (*resp_len).min(16384);
    *resp_len = n;
    (n != 0).then_some(n)
}

/// Receive and decrypt TLS 1.3 application-data records into `out_resp` until HTTP framing
/// completes, a TLS alert arrives, the peer closes, or the poll budget (`12,000` ticks) expires.
///
/// # Boundary Contract
/// - Inputs: `out_flight` (`<= 11400` B, used for retransmission), `s_ap_keys` (secret traffic keys),
///   `rx_tls_buf: &mut [u8; 24576]` (`*rx_tls_len <= 24576`), `out_resp: &mut [u8; 16384]`
///   (`*resp_len <= 16384`).
/// - Delegates record decryption (`drain_tls13_app_records`), HTTP deframing
///   (`check_http_resp_complete`), and flight retransmission (`retransmit_tls13_flight`) to small
///   `#[inline(never)]` Layer-1 helpers.
/// - Returns `Some(n)` with `1 <= n <= 16384` (`out_resp[..n]`), or `None` if 0 bytes decrypted.
/// - Marked `#[inline(never)]` so M2 certifies the app-data loop modularly apart from the handshake loop.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
///
/// @ct_contract(id = TlsClientReadApp, globals(LIVE_NET, LIVE_TLS_CFG), dae(is_head_req), stack_win = 0x88, m3_raw_reg(local_port), cap(out_flight = 11400, asm = 6080), len(out_flight = 0..=11400), pub_buf(snd_una, snd_nxt, rcv_nxt, asm, rx_tls_buf, rx_tls_len, resp_len), m3_stack_secret(s_ap_keys), entry_override_u16(s_ap_keys, 44), ret = opt_usize_split(0..=16384))
fn read_tls13_app_response(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    dst_ip: [u8; 4],
    local_port: u16,
    flight_base_seq: u32,
    out_flight: &[u8],
    snd_una: &mut u32,
    snd_nxt: &mut u32,
    rcv_nxt: &mut u32,
    asm: &mut ClientTcpAssembler,
    s_ap_keys: &uws_tls::TrafficKeys,
    rx_tls_buf: &mut [u8; 24576],
    rx_tls_len: &mut usize,
    out_resp: &mut [u8; 16384],
    resp_len: &mut usize,
    is_head_req: bool,
    mut done: bool,
) -> Option<usize> {
    let mut tx = [0u8; MIN_TX_BUF_LEN];
    let mut s_ap_seq = 0u64;

    for tick in 0..12000u32 {
        // First drain any complete TLS records already in `rx_tls_buf`
        let drain_res = drain_tls13_app_records(
            s_ap_keys, s_ap_seq, rx_tls_buf, rx_tls_len, out_resp, resp_len,
        );
        s_ap_seq = drain_res & !DRAIN_DONE_BIT;
        if (drain_res & DRAIN_DONE_BIT) != 0 {
            break;
        }

        if !done && *resp_len > 0 && check_http_resp_complete(out_resp, *resp_len, is_head_req) {
            net.ip_id = net.ip_id.wrapping_add(1).max(1);
            let fin_n = write_tcp_ipv4_frame(
                &mut tx,
                &net.router_mac,
                &net.mac,
                &net.ip,
                &dst_ip,
                net.ip_id,
                local_port,
                443,
                *snd_nxt,
                *rcv_nxt,
                TCP_FIN | TCP_ACK,
                16384,
                false,
                &[],
            );
            if fin_n <= tx.len() {
                nic.send(&tx[..fin_n]);
            }
            break;
        }

        if done {
            break;
        }

        if *resp_len == 0
            && seq_sub(*snd_nxt, *snd_una) > 0
            && (tick == 350 || tick == 900 || tick == 2000 || tick == 4000)
        {
            let acked_off = seq_sub(*snd_una, flight_base_seq) as usize;
            if acked_off < out_flight.len() {
                retransmit_tls13_flight(
                    nic,
                    net,
                    dst_ip,
                    local_port,
                    flight_base_seq,
                    *rcv_nxt,
                    acked_off,
                    out_flight,
                    &mut tx,
                );
            }
        }

        let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
        for _ in 0..64usize {
            let mut client_tx_len: usize = 0;
            let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
            if had == 0 {
                break;
            }
            let frame_len = core::hint::black_box(frame_len);
            if frame_len > 0 && frame_len <= uws_net::VIRTIO_BUF_CAPACITY {
                let mut matched = false;
                let mut rx_done = false;
                let tx_len = try_handle_tls13_app_rx_frame(
                    net,
                    dst_ip,
                    local_port,
                    &rx_buf[..frame_len],
                    snd_una,
                    snd_nxt,
                    rcv_nxt,
                    asm,
                    rx_tls_buf,
                    rx_tls_len,
                    &mut rx_done,
                    &mut tx,
                    &mut matched,
                );
                if rx_done {
                    done = true;
                }
                if matched {
                    client_tx_len = tx_len;
                } else if let Some(slot) = nic.acquire_tx_slot() {
                    // SAFETY: `slot` is free from `acquire_tx_slot()`; `handle_frame_https` writes
                    // only public headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
                    let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
                    let bg_reply =
                        net.handle_frame_https(content, tls_cfg, &rx_buf[..frame_len], tx_slice);
                    if let Some(n) = bg_reply
                        && n <= tx_slice.len()
                    {
                        let meta = net.last_tx_meta;
                        nic.commit_tx_slot(slot, n, meta);
                        rotate_tls_ephemeral_step(net, tls_cfg);
                        drain_server_tx(nic, net, content, &mut tx);
                    }
                }
                crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
            }
            rotate_tls_ephemeral_step(net, tls_cfg);
            if client_tx_len > 0 && client_tx_len <= tx.len() {
                nic.send(&tx[..client_tx_len]);
            }
        }
        nic.idle_wait();
    }
    finish_app_response(resp_len)
}
