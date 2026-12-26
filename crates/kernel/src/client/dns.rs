//! Outbound UDP DNS `A`-record resolver.

use uws_content_format::Content;
use uws_net::{
    ETHERTYPE_IPV4, EthFrame, IPV4_PROTO_UDP, Ipv4Packet, MIN_TX_BUF_LEN, NetState,
    TlsServerConfig, UdpPacket, ipv4_eq, mac_eq, parse_dns_a_response, udp_ipv4_checksum_valid,
    write_dns_a_query_frame,
};

use crate::arch;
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
/// @ct_contract(id = DnsResolve, globals(LIVE_NET, LIVE_TLS_CFG, OUTBOUND_RNG_SEQ), dae(hostname), ret = opt_ipv4)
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
/// @ct_contract(id = DnsResolveOnce, globals(LIVE_NET, LIVE_TLS_CFG, OUTBOUND_RNG_SEQ), dae(hostname), ret = opt_ipv4)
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
    for _tick in 0..2000 {
        for _ in 0..64usize {
            let mut bg_reply = None;
            let had = nic.poll_rx(|rx| {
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
                    return;
                }
                bg_reply = net.handle_frame_https(content, tls_cfg, rx, &mut tx);
            });
            if !had {
                break;
            }
            crate::rotate_tls_ephemeral_if_needed(&nic.mac, net, tls_cfg);
            if let Some(n) = bg_reply {
                if n <= tx.len() {
                    nic.send(&tx[..n]);
                }
                drain_server_tx(nic, net, content, &mut tx);
            }
            if resolved.is_some() {
                return resolved;
            }
        }
        arch::idle_wait();
    }
    None
}
