//! Plaintext outbound HTTP/1.1 client and inbound HTTPS background servicing helpers.

use uws_content_format::Content;
use uws_gcp_codecs::http_deframe_ct;
use uws_net::{
    ClientTcpAssembler, ETHERTYPE_IPV4, EthFrame, IPV4_PROTO_TCP, Ipv4Packet, MIN_TX_BUF_LEN,
    NetState, TCP_ACK, TCP_FIN, TCP_MSS, TCP_PSH, TCP_RST, TCP_SYN, TcpSegment, TlsServerConfig,
    ipv4_eq, mac_eq, seq_add, seq_sub, tcp_ipv4_checksum_valid, write_tcp_ipv4_frame,
};

use crate::arch;
use crate::virtio_net::VirtioNet;

use super::next_outbound_random;

/// Drain any queued inbound server TX frames using zero-copy direct TX staging.
#[inline(never)]
pub(super) fn drain_server_tx(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    _tx: &mut [u8; MIN_TX_BUF_LEN],
) {
    while let Some(slot) = nic.acquire_tx_slot() {
        // SAFETY: `slot` is free from `acquire_tx_slot()`; `poll_tcp_tx` writes only public
        // headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
        let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
        let Some(n) = net.poll_tcp_tx(content, tx_slice) else {
            break;
        };
        if n <= tx_slice.len() {
            let meta = net.last_tx_meta;
            nic.commit_tx_slot(slot, n, meta);
        } else {
            break;
        }
    }
    nic.flush_tx();
}

/// Perform a synchronous outbound HTTP/1.1 request over TCP (`dst_ip:dst_port`)
/// using a CSPRNG ephemeral port and ISN, returning the raw HTTP response in `out_resp[..resp_len]`.
///
/// # Boundary Contract
/// - Requires `net.router_mac_known` and `1 <= req.len() <= uws_net::TCP_MSS`; returns `None` otherwise.
/// - Reassembles the raw TCP response stream into `out_resp: &mut [u8; 4096]` and stops early once
///   `http_deframe_ct` reports complete or invalid framing.
/// - Returns `Some(resp_len)` with `1 <= resp_len <= 4096` (`out_resp[..resp_len]`), or `None`.
#[repr(C)]
struct HttpRetxInfo {
    dst_ip: [u8; 4],
    iss: u32,
    req_base_seq: u32,
    snd_una: u32,
    snd_nxt: u32,
    rcv_nxt: u32,
    est_tick: u32,
    tick: u32,
    dst_port: u16,
    local_port: u16,
    established: u16,
    resp_empty: u16,
}

#[inline(never)]
/// @ct_contract(id = HttpPlainRetxTick, public_only, globals(LIVE_NET.meta), cap(info = 40), len(req = 1..=1400), dae_len(tx = 1514), allow_out_buf(tx))
fn maybe_retransmit_http_tick(
    nic: &mut VirtioNet,
    net: &mut NetState,
    info: &HttpRetxInfo,
    req: &[u8],
    tx: &mut [u8; MIN_TX_BUF_LEN],
) {
    if info.established == 0 && (info.tick == 400 || info.tick == 1000) {
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let retry_syn = write_tcp_ipv4_frame(
            tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &info.dst_ip,
            net.ip_id,
            info.local_port,
            info.dst_port,
            info.iss,
            0,
            TCP_SYN,
            16384,
            true,
            &[],
        );
        if retry_syn <= tx.len() {
            nic.send(&tx[..retry_syn]);
        }
    } else if info.established != 0
        && info.resp_empty != 0
        && seq_sub(info.snd_nxt, info.snd_una) > 0
        && (info.tick.saturating_sub(info.est_tick) == 250
            || info.tick.saturating_sub(info.est_tick) == 700)
    {
        let acked = seq_sub(info.snd_una, info.req_base_seq) as usize;
        if acked < req.len() {
            net.ip_id = net.ip_id.wrapping_add(1).max(1);
            let n = write_tcp_ipv4_frame(
                tx,
                &net.router_mac,
                &net.mac,
                &net.ip,
                &info.dst_ip,
                net.ip_id,
                info.local_port,
                info.dst_port,
                info.snd_una,
                info.rcv_nxt,
                TCP_PSH | TCP_ACK,
                16384,
                false,
                &req[acked..],
            );
            if n <= tx.len() {
                nic.send(&tx[..n]);
            }
        }
    }
}

#[repr(C)]
struct HttpLoopState {
    resp_len: usize,
    dst_ip: [u8; 4],
    req_base_seq: u32,
    snd_una: u32,
    snd_nxt: u32,
    rcv_nxt: u32,
    est_tick: u32,
    tx_seq: u32,
    dst_port: u16,
    local_port: u16,
    established: u16,
    done: u16,
    _pad: u32,
}

const _: () = assert!(core::mem::size_of::<HttpLoopState>() == 48);

#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(id = HttpPlainRxFrame, globals(LIVE_NET.meta), len(rx = 0..=2048), dae_len(out_resp = 4096), cap(asm = 6080, state = 48), entry_pub(asm, state), exit_pub(asm, state), ret = u64_m3)
fn try_handle_http_rx_frame(
    net: &NetState,
    rx: &[u8],
    asm: &mut ClientTcpAssembler,
    out_resp: &mut [u8; 4096],
    state: &mut HttpLoopState,
    tick: u32,
) -> u64 {
    let dst_ip = state.dst_ip;
    let dst_port = state.dst_port;
    let local_port = state.local_port;
    let req_base_seq = state.req_base_seq;
    let mut resp_len = state.resp_len.min(out_resp.len());
    let mut snd_una = state.snd_una;
    let mut snd_nxt = state.snd_nxt;
    let mut rcv_nxt = state.rcv_nxt;
    let mut est_tick = state.est_tick;
    let mut tx_seq = state.tx_seq;
    let mut established = state.established;
    let mut done_now = false;
    let mut matched = false;
    let mut tx_flags = 0u8;
    let mut send_initial_req = false;

    if let Some(eth) = EthFrame::parse(rx)
        && mac_eq(&eth.dst_mac, &net.mac)
        && eth.ethertype == ETHERTYPE_IPV4
        && let Some(ip) = Ipv4Packet::parse(eth.payload)
        && ip.proto == IPV4_PROTO_TCP
        && ipv4_eq(&ip.src, &dst_ip)
        && ipv4_eq(&ip.dst, &net.ip)
        && tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
        && let Some(seg) = TcpSegment::parse(ip.payload)
        && seg.src_port == dst_port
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
                done_now = true;
            }
        } else if established == 0 {
            if (seg.flags & (TCP_SYN | TCP_ACK | TCP_FIN)) == (TCP_SYN | TCP_ACK)
                && seg.ack == req_base_seq
            {
                rcv_nxt = seq_add(seg.seq, 1);
                established = 1;
                est_tick = tick;
                // Complete 3-way handshake with a bare ACK first (SYN-proxy safe),
                // then immediately send the HTTP request in its own PSH|ACK segment.
                tx_flags = TCP_ACK;
                tx_seq = snd_nxt;
                send_initial_req = true;
            }
        } else if (seg.flags & TCP_SYN) == 0 && (seg.flags & TCP_ACK) != 0 {
            let ack_adv = seq_sub(seg.ack, snd_una);
            let unacked = seq_sub(snd_nxt, snd_una);
            if ack_adv > 0 && ack_adv <= unacked {
                snd_una = seg.ack;
            }
            let seg_fin = (seg.flags & TCP_FIN) != 0;
            let mut cur_rcv = rcv_nxt;
            let mut cur_resp_len = resp_len;
            let (_appended, fin_now, need_ack) = asm.ingest(
                &mut cur_rcv,
                seg.seq,
                seg.payload,
                seg_fin,
                out_resp,
                &mut cur_resp_len,
            );
            rcv_nxt = cur_rcv;
            resp_len = cur_resp_len.min(out_resp.len());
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
        state.resp_len = resp_len.min(out_resp.len());
        state.snd_una = snd_una;
        state.snd_nxt = snd_nxt;
        state.rcv_nxt = rcv_nxt;
        state.est_tick = est_tick;
        state.tx_seq = tx_seq;
        state.established = established;
        if done_now {
            state.done = 1;
        }
    }
    u64::from(matched) | (u64::from(tx_flags) << 8) | (u64::from(send_initial_req) << 16)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn send_http_tcp_frame(
    nic: &mut VirtioNet,
    net: &mut NetState,
    dst_ip: [u8; 4],
    local_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    syn_opts: bool,
    payload: &[u8],
) {
    // Keep `tx` inside this callee frame so non-contract `write_tcp_ipv4_frame` never receives a
    // pointer into `http_plain_exchange`'s frame that spans across `asm` in M3 `filter_caller_prs_across_call`.
    let mut tx = [0u8; MIN_TX_BUF_LEN];
    net.ip_id = net.ip_id.wrapping_add(1).max(1);
    let n = write_tcp_ipv4_frame(
        &mut tx,
        &net.router_mac,
        &net.mac,
        &net.ip,
        &dst_ip,
        net.ip_id,
        local_port,
        dst_port,
        seq,
        ack,
        flags,
        16384,
        syn_opts,
        payload,
    );
    if n <= tx.len() {
        nic.send(&tx[..n]);
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(id = HttpPlainExchange, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER), dae(dst_ip, dst_port), stack_win = 0x28, len(req = 1..=1400), dae_len(out_resp = 4096), ret = opt_usize_split(0..=4096))
pub fn http_plain_exchange(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    dst_ip: [u8; 4],
    dst_port: u16,
    req: &[u8],
    out_resp: &mut [u8; 4096],
) -> Option<usize> {
    if !net.router_mac_known || req.is_empty() || req.len() > TCP_MSS {
        return None;
    }
    let is_head_req = req.starts_with(b"HEAD ");
    let (_, local_port, iss) = next_outbound_random(net, b"HTTPCLNT");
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
        dst_port,
        iss,
        0,
        TCP_SYN,
        16384,
        true,
        &[],
    );
    nic.send(&tx[..syn_n]);

    let req_base_seq = seq_add(iss, 1);
    let mut state = HttpLoopState {
        resp_len: 0,
        dst_ip,
        req_base_seq,
        snd_una: req_base_seq,
        snd_nxt: req_base_seq,
        rcv_nxt: 0,
        est_tick: 0,
        tx_seq: 0,
        dst_port,
        local_port,
        established: 0,
        done: 0,
        _pad: 0,
    };
    let mut asm = ClientTcpAssembler::new();
    let mut send_fin_on_exit = false;

    'http: for tick in 0..2000u32 {
        let retx_info = HttpRetxInfo {
            dst_ip,
            iss,
            req_base_seq,
            snd_una: state.snd_una,
            snd_nxt: state.snd_nxt,
            rcv_nxt: state.rcv_nxt,
            est_tick: state.est_tick,
            tick,
            dst_port,
            local_port,
            // Use `u16` fields so x86 emits `movw` instead of `setcc mem8`, keeping adjacent
            // `state`/`retx_info` `PubMemRange`s intact across the loop header in `HttpPlainExchange`.
            established: state.established,
            resp_empty: (state.resp_len == 0) as u16,
        };
        maybe_retransmit_http_tick(nic, net, &retx_info, req, &mut tx);

        let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
        for _ in 0..64usize {
            let mut out_flags: u64 = 0;
            let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
            if had == 0 {
                break;
            }
            let frame_len = core::hint::black_box(frame_len);
            if frame_len > 0 && frame_len <= uws_net::VIRTIO_BUF_CAPACITY {
                let f = try_handle_http_rx_frame(
                    net,
                    &rx_buf[..frame_len],
                    &mut asm,
                    out_resp,
                    &mut state,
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
                        crate::rotate_tls_ephemeral_if_needed(&net.mac, net, tls_cfg);
                        drain_server_tx(nic, net, content, &mut tx);
                    }
                }
                crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
            }
            let client_tx_flags = ((out_flags >> 8) & 0xff) as u8;
            let send_initial_req = ((out_flags >> 16) & 1) != 0;
            crate::rotate_tls_ephemeral_if_needed(&net.mac, net, tls_cfg);
            if client_tx_flags != 0 {
                send_http_tcp_frame(
                    nic,
                    net,
                    dst_ip,
                    local_port,
                    dst_port,
                    state.tx_seq,
                    state.rcv_nxt,
                    client_tx_flags,
                    false,
                    &[],
                );
                if send_initial_req {
                    send_http_tcp_frame(
                        nic,
                        net,
                        dst_ip,
                        local_port,
                        dst_port,
                        state.snd_nxt,
                        state.rcv_nxt,
                        TCP_PSH | TCP_ACK,
                        false,
                        req,
                    );
                    state.snd_nxt = seq_add(state.snd_nxt, req.len() as u32);
                }
            }
            if state.done != 0 {
                break 'http;
            }
            let cur_resp_len = state.resp_len.min(out_resp.len());
            if cur_resp_len > 0 {
                let desc = arch::ct_release_http_framing(&http_deframe_ct(
                    &out_resp[..],
                    cur_resp_len,
                    is_head_req,
                ));
                if desc.complete || !desc.valid {
                    send_fin_on_exit = true;
                    break 'http;
                }
            }
        }
        nic.idle_wait();
    }
    if send_fin_on_exit {
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let fin_n = write_tcp_ipv4_frame(
            &mut tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            local_port,
            dst_port,
            state.snd_nxt,
            state.rcv_nxt,
            TCP_FIN | TCP_ACK,
            16384,
            false,
            &[],
        );
        if fin_n <= tx.len() {
            nic.send(&tx[..fin_n]);
        }
    }
    // Scrub OOO TCP reassembly buffer before returning so plaintext GCE OAuth2
    // token fragments cannot linger on `KERNEL_STACK`.
    // SAFETY: `asm` is a live local variable on this stack frame; writing
    // `size_of::<ClientTcpAssembler>()` volatile zero bytes scrubs all fields
    // and padding without constructing an aliasing slice over padding bytes.
    unsafe {
        let asm_ptr = core::ptr::addr_of_mut!(asm).cast::<u8>();
        let mut i = 0usize;
        while i < core::mem::size_of::<ClientTcpAssembler>() {
            core::ptr::write_volatile(asm_ptr.add(i), 0);
            i += 1;
        }
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    let n = state.resp_len.min(out_resp.len());
    if n > 0 { Some(n) } else { None }
}

/// Vault-free variant of [`http_plain_exchange`] for Frontend Core 0 under `--features pod-vault`
/// where `LIVE_TLS_CFG + 0x2000` is unmapped in hardware. Background inbound HTTPS frames are
/// dispatched via `net.handle_frame_https_no_vault` with ZERO `TlsServerConfig` access.
#[cfg(feature = "pod-vault")]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
/// @ct_contract(name = "HttpPlainExchangeFrontend", m3, layer = L1, globals(LIVE_NET, LIVE_DRBG, EPHEMERAL_RNG_COUNTER), dae(net, dst_ip, dst_port), stack_win = 0x28, len(req = 1..=1400), dae_len(out_resp = 4096))
pub fn http_plain_exchange_frontend(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    dst_ip: [u8; 4],
    dst_port: u16,
    req: &[u8],
    out_resp: &mut [u8; 4096],
) {
    if !net.router_mac_known || req.is_empty() || req.len() > TCP_MSS {
        return;
    }
    let is_head_req = req.starts_with(b"HEAD ");
    let (_, local_port, iss) = next_outbound_random(net, b"HTTPCLNT");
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
        dst_port,
        iss,
        0,
        TCP_SYN,
        16384,
        true,
        &[],
    );
    nic.send(&tx[..syn_n]);

    let req_base_seq = seq_add(iss, 1);
    let mut state = HttpLoopState {
        resp_len: 0,
        dst_ip,
        req_base_seq,
        snd_una: req_base_seq,
        snd_nxt: req_base_seq,
        rcv_nxt: 0,
        est_tick: 0,
        tx_seq: 0,
        dst_port,
        local_port,
        established: 0,
        done: 0,
        _pad: 0,
    };
    let mut asm = ClientTcpAssembler::new();
    let mut send_fin_on_exit = false;

    'http: for tick in 0..2000u32 {
        let retx_info = HttpRetxInfo {
            dst_ip,
            iss,
            req_base_seq,
            snd_una: state.snd_una,
            snd_nxt: state.snd_nxt,
            rcv_nxt: state.rcv_nxt,
            est_tick: state.est_tick,
            tick,
            dst_port,
            local_port,
            established: state.established,
            resp_empty: (state.resp_len == 0) as u16,
        };
        maybe_retransmit_http_tick(nic, net, &retx_info, req, &mut tx);

        let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
        for _ in 0..64usize {
            let mut out_flags: u64 = 0;
            let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
            if had == 0 {
                break;
            }
            let frame_len = core::hint::black_box(frame_len);
            if frame_len == 0 || frame_len > uws_net::VIRTIO_BUF_CAPACITY {
                continue;
            }
            let f = try_handle_http_rx_frame(
                net,
                &rx_buf[..frame_len],
                &mut asm,
                out_resp,
                &mut state,
                tick,
            );
            if (f & 1) != 0 {
                out_flags = f;
            } else if let Some(slot) = nic.acquire_tx_slot() {
                // SAFETY: `slot` is free from `acquire_tx_slot()`.
                let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
                let bg_reply =
                    net.handle_frame_https_no_vault(content, &rx_buf[..frame_len], tx_slice);
                if let Some(n) = bg_reply
                    && n <= tx_slice.len()
                {
                    let meta = net.last_tx_meta;
                    nic.commit_tx_slot(slot, n, meta);
                    drain_server_tx(nic, net, content, &mut tx);
                }
            }
            crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
            let client_tx_flags = ((out_flags >> 8) & 0xff) as u8;
            let send_initial_req = ((out_flags >> 16) & 1) != 0;
            if client_tx_flags != 0 {
                send_http_tcp_frame(
                    nic,
                    net,
                    dst_ip,
                    local_port,
                    dst_port,
                    state.tx_seq,
                    state.rcv_nxt,
                    client_tx_flags,
                    false,
                    &[],
                );
                if send_initial_req {
                    send_http_tcp_frame(
                        nic,
                        net,
                        dst_ip,
                        local_port,
                        dst_port,
                        state.snd_nxt,
                        state.rcv_nxt,
                        TCP_PSH | TCP_ACK,
                        false,
                        req,
                    );
                    state.snd_nxt = seq_add(state.snd_nxt, req.len() as u32);
                }
            }
            if state.done != 0 {
                break 'http;
            }
            let cur_resp_len = state.resp_len.min(out_resp.len());
            if cur_resp_len > 0 {
                let desc = arch::ct_release_http_framing(&http_deframe_ct(
                    &out_resp[..],
                    cur_resp_len,
                    is_head_req,
                ));
                if desc.complete || !desc.valid {
                    send_fin_on_exit = true;
                    break 'http;
                }
            }
        }
        nic.idle_wait();
    }
    if send_fin_on_exit {
        net.ip_id = net.ip_id.wrapping_add(1).max(1);
        let fin_n = write_tcp_ipv4_frame(
            &mut tx,
            &net.router_mac,
            &net.mac,
            &net.ip,
            &dst_ip,
            net.ip_id,
            local_port,
            dst_port,
            state.snd_nxt,
            state.rcv_nxt,
            TCP_FIN | TCP_ACK,
            16384,
            false,
            &[],
        );
        if fin_n <= tx.len() {
            nic.send(&tx[..fin_n]);
        }
    }
    // SAFETY: `asm` is a live stack local; volatile zeroing scrubs all fields and padding.
    unsafe {
        let asm_ptr = core::ptr::addr_of_mut!(asm).cast::<u8>();
        let mut i = 0usize;
        while i < core::mem::size_of::<ClientTcpAssembler>() {
            core::ptr::write_volatile(asm_ptr.add(i), 0);
            i += 1;
        }
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}
