//! Outbound UDP DNS `A`-record resolver.

use uws_content_format::Content;
use uws_net::{
    ETHERTYPE_IPV4, EthFrame, IPV4_PROTO_UDP, Ipv4Packet, MIN_TX_BUF_LEN, NetState,
    TlsServerConfig, UdpPacket, ipv4_eq, mac_eq, parse_dns_a_response, udp_ipv4_checksum_valid,
    write_dns_a_query_frame,
};

use crate::virtio_net::VirtioNet;

use super::http::drain_server_tx;
use super::next_outbound_random;

/// Resolve an IPv4 `A` record via `net.dns:53` using CSPRNG-randomized query IDs and ephemeral ports.
///
/// # Boundary Contract
/// - Requires `net.router_mac_known` and `1 <= hostname.len() <= 100`; returns `None` otherwise.
/// - Uses stack-local TX frame buffer (`MIN_TX_BUF_LEN` = 1514 B) and services inbound `:443`
///   traffic across up to 3 query attempts (2,000 poll ticks each).
/// - Returns `Some([u8; 4])` public IPv4 address on matching DNS response, or `None` on timeout.
#[inline(never)]
///
/// @ct_contract(id = DnsResolve, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER), dae(hostname), ret = opt_ipv4)
pub fn resolve_dns_a(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    hostname: &[u8],
) -> Option<[u8; 4]> {
    if hostname.is_empty() || hostname.len() > 100 || !net.router_mac_known {
        return None;
    }
    for _attempt in 0..3u16 {
        if let Some(addr) = resolve_dns_a_once(nic, net, content, tls_cfg, hostname) {
            return Some(addr);
        }
    }
    None
}

#[inline(never)]
/// @ct_contract(id = DnsResolveOnce, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER), dae(hostname), ret = opt_ipv4)
fn resolve_dns_a_once(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    hostname: &[u8],
) -> Option<[u8; 4]> {
    let mut tx = [0u8; MIN_TX_BUF_LEN];
    let (tx_id, src_port, _) = next_outbound_random(net, b"DNSQUERY");
    net.ip_id = net.ip_id.wrapping_add(1).max(1);
    let qlen = write_dns_a_query_frame(
        &mut tx,
        &net.router_mac,
        &net.mac,
        &net.ip,
        &net.dns,
        net.ip_id,
        src_port,
        tx_id,
        hostname,
    )?;
    if qlen <= tx.len() {
        nic.send(&tx[..qlen]);
    }

    let mut resolved: Option<[u8; 4]> = None;
    let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
    for _tick in 0..2000 {
        for _ in 0..64usize {
            let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
            if had == 0 {
                break;
            }
            let frame_len = core::hint::black_box(frame_len);
            if frame_len > 0 && frame_len <= uws_net::VIRTIO_BUF_CAPACITY {
                let is_dns_reply = {
                    let rx = &rx_buf[..frame_len];
                    if let Some(eth) = EthFrame::parse(rx)
                        && mac_eq(&eth.dst_mac, &net.mac)
                        && eth.ethertype == ETHERTYPE_IPV4
                        && let Some(ip) = Ipv4Packet::parse(eth.payload)
                        && ip.proto == IPV4_PROTO_UDP
                        && ipv4_eq(&ip.src, &net.dns)
                        && ipv4_eq(&ip.dst, &net.ip)
                        && udp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
                        && let Some(udp) = UdpPacket::parse(ip.payload)
                        && udp.src_port == 53
                        && udp.dst_port == src_port
                        && let Some(addr) = parse_dns_a_response(udp.payload, tx_id, hostname)
                    {
                        resolved = Some(addr);
                        true
                    } else {
                        false
                    }
                };
                if !is_dns_reply && let Some(slot) = nic.acquire_tx_slot() {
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
            crate::rotate_tls_ephemeral_if_needed(&net.mac, net, tls_cfg);
            if resolved.is_some() {
                return resolved;
            }
        }
        nic.idle_wait();
    }
    None
}
