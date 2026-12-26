use uws_tls::aead::ct_barrier_u8;
use vstd::prelude::*;

use crate::MIN_TX_BUF_LEN;
use crate::l2_l3::*;
use crate::wire::*;

verus! {

// ---------------------------------------------------------------------------
// UDP
// ---------------------------------------------------------------------------

pub struct UdpPacket<'a> {
    pub src_port: u16,
    pub dst_port: u16,
    pub payload: &'a [u8],
}

impl<'a> UdpPacket<'a> {
    #[inline(always)]
    pub fn parse(b: &'a [u8]) -> (r: Option<UdpPacket<'a>>)
        ensures
            r matches Some(u) ==> {
                &&& b@.len() >= UDP_HDR_LEN
                &&& u.src_port == spec_u16_be(b@, 0)
                &&& u.dst_port == spec_u16_be(b@, 2)
                &&& u.payload@.len() + UDP_HDR_LEN == spec_u16_be(b@, 4) as int
            },
    {
        if b.len() < UDP_HDR_LEN {
            return None;
        }
        let ulen = read_u16_be(b, 4) as usize;
        if ulen < UDP_HDR_LEN || ulen > b.len() {
            return None;
        }
        Some(UdpPacket {
            src_port: read_u16_be(b, 0),
            dst_port: read_u16_be(b, 2),
            payload: &b[UDP_HDR_LEN..ulen],
        })
    }
}

/// Compute the RFC 768 UDP checksum over the IPv4 pseudo-header and `udp_bytes`.
pub fn udp_ipv4_checksum(src_ip: &[u8; 4], dst_ip: &[u8; 4], udp_bytes: &[u8]) -> (r: u16)
    requires
        udp_bytes@.len() <= 0xffff,
{
    let ulen = udp_bytes.len() as u16;
    let s0 = (read_u16_be(src_ip, 0) as u32)
        + (read_u16_be(src_ip, 2) as u32)
        + (read_u16_be(dst_ip, 0) as u32)
        + (read_u16_be(dst_ip, 2) as u32)
        + (IPV4_PROTO_UDP as u32)
        + (ulen as u32);
    let raw = fold_checksum(checksum_accumulate(udp_bytes, s0));
    if raw == 0 {
        0xffff
    } else {
        raw
    }
}

/// Verify the RFC 768 UDP checksum over the IPv4 pseudo-header and `udp_bytes`.
pub fn udp_ipv4_checksum_valid(src_ip: &[u8; 4], dst_ip: &[u8; 4], udp_bytes: &[u8]) -> (ok: bool)
    requires
        udp_bytes@.len() <= 0xffff,
{
    if udp_bytes.len() < UDP_HDR_LEN {
        return false;
    }
    let ulen = read_u16_be(udp_bytes, 4) as usize;
    if ulen < UDP_HDR_LEN || ulen > udp_bytes.len() {
        return false;
    }
    if read_u16_be(udp_bytes, 6) == 0 {
        return true;
    }
    let s0 = (read_u16_be(src_ip, 0) as u32)
        + (read_u16_be(src_ip, 2) as u32)
        + (read_u16_be(dst_ip, 0) as u32)
        + (read_u16_be(dst_ip, 2) as u32)
        + (IPV4_PROTO_UDP as u32)
        + (ulen as u32);
    fold_checksum(checksum_accumulate(&udp_bytes[..ulen], s0)) == 0
}

// ---------------------------------------------------------------------------
// DHCPv4 Client (DISCOVER / OFFER / REQUEST / ACK)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DhcpLease {
    pub msg_type: u8,
    pub yiaddr: [u8; 4],
    pub server_id: [u8; 4],
    pub subnet_mask: [u8; 4],
    pub router: [u8; 4],
    pub dns: [u8; 4],
    pub mtu: u16,
    pub lease_secs: u32,
}

/// Parse a DHCPv4 server reply (OFFER or ACK) matching `xid` and `my_mac`.
/// The TLV option loop is verified to terminate and stay in bounds for any input.
pub fn parse_dhcp_reply(b: &[u8], xid: u32, my_mac: &[u8; 6]) -> (r: Option<DhcpLease>)
    ensures
        r is Some ==> b@.len() >= DHCP_MIN_LEN,
{
    if b.len() < DHCP_MIN_LEN || b.len() > 0xffff {
        return None;
    }
    // op = BOOTREPLY (2), htype = Ethernet (1), hlen = 6
    if b[0] != 2 || b[1] != 1 || b[2] != 6 {
        return None;
    }
    if read_u32_be(b, 4) != xid {
        return None;
    }
    let chaddr = read_mac(b, 28);
    if chaddr[0] != my_mac[0]
        || chaddr[1] != my_mac[1]
        || chaddr[2] != my_mac[2]
        || chaddr[3] != my_mac[3]
        || chaddr[4] != my_mac[4]
        || chaddr[5] != my_mac[5]
    {
        return None;
    }
    if read_u32_be(b, 236) != DHCP_MAGIC_COOKIE {
        return None;
    }

    let yiaddr = read_ipv4_addr(b, 16);
    let siaddr = read_ipv4_addr(b, 20);
    let mut msg_type: u8 = 0;
    let mut server_id = siaddr;
    let mut subnet_mask: [u8; 4] = [255, 255, 255, 255];
    let mut router: [u8; 4] = [0, 0, 0, 0];
    let mut dns: [u8; 4] = [169, 254, 169, 254];
    let mut mtu: u16 = 1460;
    let mut lease_secs: u32 = 86_400;

    let n = b.len();
    let mut idx: usize = DHCP_MIN_LEN;
    while idx < n
        invariant
            n == b@.len(),
            DHCP_MIN_LEN <= n <= 0xffff,
            DHCP_MIN_LEN <= idx <= n,
        decreases n - idx,
    {
        let code = b[idx];
        if code == 0 {
            idx += 1;
        } else if code == 255 {
            break;
        } else {
            if idx + 1 >= n {
                return None;
            }
            let olen = b[idx + 1] as usize;
            let val_off = idx + 2;
            if val_off + olen > n {
                return None;
            }
            if code == 53 && olen >= 1 {
                if val_off >= n {
                    return None;
                }
                msg_type = b[val_off];
            } else if code == 1 && olen >= 4 {
                subnet_mask = read_ipv4_addr(b, val_off);
            } else if code == 3 && olen >= 4 {
                router = read_ipv4_addr(b, val_off);
            } else if code == 6 && olen >= 4 {
                dns = read_ipv4_addr(b, val_off);
            } else if code == 51 && olen >= 4 {
                let raw = read_u32_be(b, val_off);
                if raw == 0 {
                    lease_secs = 86_400;
                } else if raw < 60 {
                    lease_secs = 60;
                } else {
                    lease_secs = raw;
                }
            } else if code == 54 && olen >= 4 {
                server_id = read_ipv4_addr(b, val_off);
            } else if code == 26 && olen >= 2 {
                if val_off + 1 >= n {
                    return None;
                }
                let m = ((b[val_off] as u16) << 8u16) | (b[val_off + 1] as u16);
                if m >= 576 && m <= 1500 {
                    mtu = m;
                }
            }
            idx = val_off + olen;
        }
    }

    if msg_type != DHCP_OFFER && msg_type != DHCP_ACK {
        return None;
    }
    if yiaddr[0] == 0 && yiaddr[1] == 0 && yiaddr[2] == 0 && yiaddr[3] == 0 {
        return None;
    }
    Some(DhcpLease { msg_type, yiaddr, server_id, subnet_mask, router, dns, mtu, lease_secs })
}

pub const DHCP_TX_FRAME_LEN: usize = 304; // 14 Eth + 20 IPv4 + 8 UDP + 262 DHCP

/// Build a broadcast Ethernet + IPv4 + UDP + DHCPv4 client frame
/// (`msg_type == DHCP_DISCOVER` or `DHCP_REQUEST`).
pub fn write_dhcp_client_frame(
    buf: &mut [u8],
    my_mac: &[u8; 6],
    xid: u32,
    msg_type: u8,
    requested_ip: &[u8; 4],
    server_id: &[u8; 4],
) -> (n: usize)
    requires
        old(buf)@.len() >= DHCP_TX_FRAME_LEN,
        msg_type == DHCP_DISCOVER || msg_type == DHCP_REQUEST,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n == DHCP_TX_FRAME_LEN,
{
    let mut z: usize = 0;
    while z < DHCP_TX_FRAME_LEN
        invariant
            buf@.len() == old(buf)@.len(),
            buf@.len() >= DHCP_TX_FRAME_LEN,
            z <= DHCP_TX_FRAME_LEN,
        decreases DHCP_TX_FRAME_LEN - z,
    {
        // CT-workaround: prevents biased-counter loop (-3 offset) in write_dhcp_client_frame.
        buf[z] = ct_barrier_u8(0u8);
        z += 1;
    }

    let bcast_mac: [u8; 6] = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
    let zero_ip: [u8; 4] = [0, 0, 0, 0];
    let bcast_ip: [u8; 4] = [255, 255, 255, 255];

    let dhcp_len: usize = 262;
    let udp_len: usize = UDP_HDR_LEN + dhcp_len;
    write_eth_header(buf, &bcast_mac, my_mac, ETHERTYPE_IPV4);
    write_ipv4_header(buf, ETH_HDR_LEN, IPV4_PROTO_UDP, &zero_ip, &bcast_ip, 1, udp_len);

    let udp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(buf, udp_off, DHCP_CLIENT_PORT);
    write_u16_be(buf, udp_off + 2, DHCP_SERVER_PORT);
    write_u16_be(buf, udp_off + 4, udp_len as u16);
    write_u16_be(buf, udp_off + 6, 0);

    let d_off: usize = udp_off + UDP_HDR_LEN; // 42
    buf[d_off] = 1; // BOOTREQUEST
    buf[d_off + 1] = 1; // Ethernet
    buf[d_off + 2] = 6; // MAC length
    write_u32_be(buf, d_off + 4, xid);
    write_u16_be(buf, d_off + 10, 0x8000); // Broadcast flag
    write_mac(buf, d_off + 28, my_mac);
    write_u32_be(buf, d_off + 236, DHCP_MAGIC_COOKIE);

    // Options at d_off + 240 = 282:
    // [53, 1, msg_type]
    buf[d_off + 240] = 53;
    buf[d_off + 241] = 1;
    buf[d_off + 242] = msg_type;
    // Parameter Request List [55, 4, 1 (mask), 3 (router), 6 (dns), 26 (mtu)]
    buf[d_off + 243] = 55;
    buf[d_off + 244] = 4;
    buf[d_off + 245] = 1;
    buf[d_off + 246] = 3;
    buf[d_off + 247] = 6;
    buf[d_off + 248] = 26;
    if msg_type == DHCP_REQUEST {
        // Option 50: Requested IP Address
        buf[d_off + 249] = 50;
        buf[d_off + 250] = 4;
        write_ipv4_addr(buf, d_off + 251, requested_ip);
        // Option 54: Server Identifier
        buf[d_off + 255] = 54;
        buf[d_off + 256] = 4;
        write_ipv4_addr(buf, d_off + 257, server_id);
        buf[d_off + 261] = 255;
    } else {
        buf[d_off + 249] = 255;
    }

    let csum = udp_ipv4_checksum(&zero_ip, &bcast_ip, &buf[udp_off..DHCP_TX_FRAME_LEN]);
    write_u16_be(buf, udp_off + 6, csum);
    DHCP_TX_FRAME_LEN
}

/// Build an RFC 2131 `RENEWING` (unicast) or `REBINDING` (broadcast) `DHCPREQUEST` frame.
/// Sets `ciaddr = my_ip` and omits Options 50 (Requested IP) and 54 (Server Identifier).
pub fn write_dhcp_renew_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    my_mac: &[u8; 6],
    my_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    xid: u32,
    ip_id: u16,
    broadcast: bool,
) -> (n: usize)
    requires
        old(buf)@.len() >= DHCP_TX_FRAME_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n == DHCP_TX_FRAME_LEN,
{
    let mut z: usize = 0;
    while z < DHCP_TX_FRAME_LEN
        invariant
            buf@.len() == old(buf)@.len(),
            buf@.len() >= DHCP_TX_FRAME_LEN,
            z <= DHCP_TX_FRAME_LEN,
        decreases DHCP_TX_FRAME_LEN - z,
    {
        // CT-workaround: prevents biased-counter loop (-3 offset) matching write_dhcp_client_frame.
        buf[z] = ct_barrier_u8(0u8);
        z += 1;
    }

    let dhcp_len: usize = 262;
    let udp_len: usize = UDP_HDR_LEN + dhcp_len;
    write_eth_header(buf, dst_mac, my_mac, ETHERTYPE_IPV4);
    write_ipv4_header(buf, ETH_HDR_LEN, IPV4_PROTO_UDP, my_ip, dst_ip, ip_id, udp_len);

    let udp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(buf, udp_off, DHCP_CLIENT_PORT);
    write_u16_be(buf, udp_off + 2, DHCP_SERVER_PORT);
    write_u16_be(buf, udp_off + 4, udp_len as u16);
    write_u16_be(buf, udp_off + 6, 0);

    let d_off: usize = udp_off + UDP_HDR_LEN; // 42
    buf[d_off] = 1; // BOOTREQUEST
    buf[d_off + 1] = 1; // Ethernet
    buf[d_off + 2] = 6; // MAC length
    write_u32_be(buf, d_off + 4, xid);
    if broadcast {
        write_u16_be(buf, d_off + 10, 0x8000); // Broadcast flag
    }
    write_ipv4_addr(buf, d_off + 12, my_ip); // ciaddr
    write_mac(buf, d_off + 28, my_mac);
    write_u32_be(buf, d_off + 236, DHCP_MAGIC_COOKIE);

    buf[d_off + 240] = 53;
    buf[d_off + 241] = 1;
    buf[d_off + 242] = DHCP_REQUEST;
    buf[d_off + 243] = 55;
    buf[d_off + 244] = 4;
    buf[d_off + 245] = 1;
    buf[d_off + 246] = 3;
    buf[d_off + 247] = 6;
    buf[d_off + 248] = 26;
    buf[d_off + 249] = 255;

    let csum = udp_ipv4_checksum(my_ip, dst_ip, &buf[udp_off..DHCP_TX_FRAME_LEN]);
    write_u16_be(buf, udp_off + 6, csum);
    DHCP_TX_FRAME_LEN
}

// ---------------------------------------------------------------------------
// UDP DNS A-Record Resolver (RFC 1035, Outbound HTTPS)
// ---------------------------------------------------------------------------

pub const DNS_PORT: u16 = 53;

/// Encode an ASCII hostname (e.g. `b"secretmanager.googleapis.com"`) into RFC 1035
/// DNS QNAME wire format (`\x0dsecretmanager\x0agoogleapis\x03com\x00`).
/// Marked `#[inline(never)]` so M2 keeps `out: &mut [u8; 128]` disjoint from caller stack spills.
pub fn encode_dns_qname(hostname: &[u8], out: &mut [u8; 128]) -> (res: Option<usize>)
    requires
        1 <= hostname@.len() <= 100,
    ensures
        res matches Some(n) ==> 2 <= n <= 102,
{
    let hlen = hostname.len();
    let mut pos: usize = 0;
    let mut out_pos: usize = 0;

    while pos < hlen
        invariant
            0 <= pos <= hlen,
            hlen == hostname@.len(),
            1 <= hlen <= 100,
            pos < hlen ==> out_pos == pos,
            out_pos <= hlen + 1,
        decreases hlen - pos,
    {
        let mut l_end = pos;
        let mut scanned: usize = 0;
        while scanned < 64
            invariant
                pos <= l_end <= hlen,
                l_end == pos + scanned,
                scanned <= 64,
                hlen == hostname@.len(),
            decreases 64 - scanned,
        {
            if l_end >= hlen || hostname[l_end] == 0x2e {
                break;
            }
            l_end += 1;
            scanned += 1;
        }
        let label_len = scanned;
        if label_len == 0 || label_len > 63 {
            return None;
        }
        if pos >= out.len() {
            return None;
        }
        out[pos] = label_len as u8;
        let mut i: usize = 0;
        while i < label_len
            invariant
                0 <= i <= label_len,
                pos + label_len == l_end,
                l_end <= hlen,
                hlen == hostname@.len(),
                1 <= hlen <= 100,
                out_pos + 1 + label_len <= l_end + 1,
            decreases label_len - i,
        {
            if pos + 1 + i >= out.len() {
                return None;
            }
            out[pos + 1 + i] = hostname[pos + i];
            i += 1;
        }
        out_pos = pos + 1 + label_len;
        if l_end < hlen {
            pos = l_end + 1;
        } else {
            pos = hlen;
        }
    }
    if out_pos == 0 || out_pos > 101 {
        return None;
    }
    out[out_pos] = 0x00;
    Some(out_pos + 1)
}

/// Skip a DNS compressed or uncompressed NAME at `buf[pos..]`, returning the offset
/// immediately following the name.
/// Marked `#[inline(never)]` so M2 certifies its label-skipping loop once modularly instead of
/// duplicating nested loops inside `parse_dns_a_response`'s question and answer loops.
#[inline(never)]
pub fn skip_dns_name(buf: &[u8], pos: usize) -> (res: Option<usize>)
    requires
        pos <= buf@.len(),
    ensures
        res matches Some(next) ==> pos < next && next <= buf@.len(),
{
    let blen = buf.len();
    let mut cur = pos;
    let mut steps: usize = 0;
    while steps < 64 && cur < blen
        invariant
            pos <= cur <= blen,
            blen == buf@.len(),
            0 <= steps <= 64,
        decreases 64 - steps,
    {
        let b = buf[cur];
        if b == 0 {
            return Some(cur + 1);
        } else if (b & 0xc0) == 0xc0 {
            if blen - cur < 2 {
                return None;
            }
            return Some(cur + 2);
        } else if (b & 0xc0) == 0 {
            let l = b as usize;
            if blen - cur < 1 + l {
                return None;
            }
            cur = cur + 1 + l;
            steps += 1;
        } else {
            return None;
        }
    }
    None
}

/// Verify that a DNS message's first Question has QNAME matching `expected_hostname`
/// (case-insensitive, uncompressed), QTYPE == 1 (A), and QCLASS == 1 (IN).
#[inline(never)]
pub fn dns_question_matches_hostname(udp_payload: &[u8], expected_hostname: &[u8]) -> (ok: bool) {
    if udp_payload.len() < 12 || expected_hostname.len() == 0 || expected_hostname.len() > 100 {
        return false;
    }
    let qdcount = read_u16_be(udp_payload, 4);
    if qdcount != 1 {
        return false;
    }
    let mut qname = [0u8; 128];
    let qname_len = match encode_dns_qname(expected_hostname, &mut qname) {
        Some(n) => n,
        None => return false,
    };
    if qname_len == 0 || qname_len > 102 {
        return false;
    }
    // Append QTYPE = 1 (A) and QCLASS = 1 (IN) right after the root 0x00 label.
    qname[qname_len] = 0;
    qname[qname_len + 1] = 1;
    qname[qname_len + 2] = 0;
    qname[qname_len + 3] = 1;
    let total = qname_len + 4;
    if udp_payload.len() < 12 + total {
        return false;
    }
    let q_slice = &udp_payload[12..12 + total];
    let mut i: usize = 0;
    while i < total
        invariant
            0 <= i <= total,
            total <= 106,
            qname@.len() == 128,
            q_slice@.len() == total,
        decreases total - i,
    {
        let a = q_slice[i];
        let b = qname[i];
        let al = if a >= b'A' && a <= b'Z' { a + 32 } else { a };
        let bl = if b >= b'A' && b <= b'Z' { b + 32 } else { b };
        if al != bl {
            return false;
        }
        i += 1;
    }
    true
}

/// Write an Ethernet + IPv4 + UDP DNS A-record query frame into `tx`.
/// Marked `#[inline(never)]` so M2 certifies its qname/checksum loops once modularly instead of
/// re-widening them across `resolve_dns_a`'s retry loop.
#[inline(never)]
/// @ct_contract(id = DnsWriteQuery, globals(LIVE_NET), dae_len(tx = 1514), dae(dst_mac, src_mac, src_ip, dns_ip, hostname), exit_pub(tx, 0..ret), alt_untouched(tx), ret = opt_usize(0..=1514))
pub fn write_dns_a_query_frame(
    tx: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dns_ip: &[u8; 4],
    ip_id: u16,
    src_port: u16,
    tx_id: u16,
    hostname: &[u8],
) -> (res: Option<usize>)
    requires
        old(tx)@.len() >= MIN_TX_BUF_LEN,
        1 <= hostname@.len() <= 100,
    ensures
        final(tx)@.len() == old(tx)@.len(),
        res matches Some(n) ==> n <= final(tx)@.len(),
{
    let mut qname = [0u8; 128];
    let qname_len = match encode_dns_qname(hostname, &mut qname) {
        Some(n) => n,
        None => return None,
    };
    if tx.len() < MIN_TX_BUF_LEN || qname_len > 102 {
        return None;
    }
    let dns_len = 12 + qname_len + 4;
    let udp_len = UDP_HDR_LEN + dns_len;
    let total_len = ETH_HDR_LEN + IPV4_HDR_LEN + udp_len;

    write_eth_header(tx, dst_mac, src_mac, ETHERTYPE_IPV4);
    write_ipv4_header(
        tx,
        ETH_HDR_LEN,
        IPV4_PROTO_UDP,
        src_ip,
        dns_ip,
        ip_id,
        udp_len,
    );

    let udp_off = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(tx, udp_off, src_port);
    write_u16_be(tx, udp_off + 2, DNS_PORT);
    write_u16_be(tx, udp_off + 4, udp_len as u16);
    write_u16_be(tx, udp_off + 6, 0);

    let dns_off = udp_off + UDP_HDR_LEN;
    write_u16_be(tx, dns_off, tx_id);
    write_u16_be(tx, dns_off + 2, 0x0100); // RD = 1
    write_u16_be(tx, dns_off + 4, 1); // QDCOUNT = 1
    write_u16_be(tx, dns_off + 6, 0); // ANCOUNT = 0
    write_u16_be(tx, dns_off + 8, 0); // NSCOUNT = 0
    write_u16_be(tx, dns_off + 10, 0); // ARCOUNT = 0

    let mut i: usize = 0;
    while i < qname_len
        invariant
            0 <= i <= qname_len,
            2 <= qname_len <= 102,
            dns_off == 42,
            tx@.len() == old(tx)@.len(),
            tx@.len() >= MIN_TX_BUF_LEN,
        decreases qname_len - i,
    {
        let di = dns_off + 12 + i;
        if di >= tx.len() || i >= 128 {
            break;
        }
        tx[di] = qname[i];
        i += 1;
    }
    let q_end = dns_off + 12 + qname_len;
    write_u16_be(tx, q_end, 1); // QTYPE = A (1)
    write_u16_be(tx, q_end + 2, 1); // QCLASS = IN (1)

    let csum = udp_ipv4_checksum(src_ip, dns_ip, &tx[udp_off..total_len]);
    write_u16_be(tx, udp_off + 6, csum);
    Some(total_len)
}

/// Parse a DNS UDP response payload and return the first IPv4 `A` record (`TYPE=1, CLASS=1, RDLENGTH=4`).
/// Marked `#[inline(never)]` so M2 certifies it once modularly instead of duplicating its nested loops
/// across caller poll/retry loops.
#[inline(never)]
/// @ct_contract(id = DnsParseResponse, len(udp_payload = 0..=2048), dae(expected_hostname), ret = opt_ipv4)
pub fn parse_dns_a_response(
    udp_payload: &[u8],
    expected_tx_id: u16,
    expected_hostname: &[u8],
) -> (res: Option<[u8; 4]>)
    ensures
        res matches Some(ip) ==> (ip[0] != 0u8 && ip[0] != 127u8
            && !(ip[0] == 169u8 && ip[1] == 254u8) && ip[0] < 224u8),
{
    let plen = udp_payload.len();
    if plen < 12 || plen > 1472 {
        return None;
    }
    let tx_id = read_u16_be(udp_payload, 0);
    let flags = read_u16_be(udp_payload, 2);
    let qdcount = read_u16_be(udp_payload, 4) as usize;
    let ancount = read_u16_be(udp_payload, 6) as usize;
    // Require QR=1, OPCODE=0 (QUERY), TC=0 (not truncated), RCODE=0 (NOERROR), QDCOUNT==1.
    if tx_id != expected_tx_id || (flags & 0xfa0f) != 0x8000 || qdcount != 1 || ancount == 0 || ancount > 32 {
        return None;
    }
    if !dns_question_matches_hostname(udp_payload, expected_hostname) {
        return None;
    }

    let mut pos: usize = 12;
    let mut q: usize = 0;
    while q < qdcount
        invariant
            0 <= q <= qdcount,
            qdcount <= 8,
            pos <= plen,
            plen == udp_payload@.len(),
        decreases qdcount - q,
    {
        let after_name = match skip_dns_name(udp_payload, pos) {
            Some(n) => n,
            None => return None,
        };
        if after_name > plen || plen - after_name < 4 {
            return None;
        }
        pos = after_name + 4;
        q += 1;
    }

    let mut a: usize = 0;
    while a < ancount
        invariant
            0 <= a <= ancount,
            ancount <= 32,
            pos <= plen,
            plen == udp_payload@.len(),
        decreases ancount - a,
    {
        let after_name = match skip_dns_name(udp_payload, pos) {
            Some(n) => n,
            None => return None,
        };
        if after_name > plen || plen - after_name < 10 {
            return None;
        }
        let rtype = read_u16_be(udp_payload, after_name);
        let rclass = read_u16_be(udp_payload, after_name + 2);
        let rdlen = read_u16_be(udp_payload, after_name + 8) as usize;
        let rdata_off = after_name + 10;
        if plen - rdata_off < rdlen {
            return None;
        }
        if rtype == 1 && rclass == 1 && rdlen == 4 {
            let a0 = udp_payload[rdata_off];
            let a1 = udp_payload[rdata_off + 1];
            let a2 = udp_payload[rdata_off + 2];
            let a3 = udp_payload[rdata_off + 3];
            // Reject unspecified (0/8), loopback (127/8), link-local/metadata (169.254/16),
            // multicast, reserved, and broadcast (224/3).
            if a0 == 0 || a0 == 127 || (a0 == 169 && a1 == 254) || a0 >= 224 {
                return None;
            }
            return Some([a0, a1, a2, a3]);
        }
        pos = rdata_off + rdlen;
        a += 1;
    }
    None
}

} // verus!
