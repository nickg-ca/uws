use uws_tls::aead::ct_barrier_u8;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::MIN_TX_BUF_LEN;
use crate::l2_l3::write_eth_header;
use crate::wire::*;

verus! {

// ---------------------------------------------------------------------------
// IPv6 Constants & State
// ---------------------------------------------------------------------------

pub const IPV6_PHASE_DISCOVERING: u8 = 0;
pub const IPV6_PHASE_REQUESTING: u8 = 1;
pub const IPV6_PHASE_BOUND: u8 = 2;

pub const IPV6_ICMP_ECHO_MAX_DATA: usize = 1412; // 1460 GCE VPC MTU - 40 IPv6 - 8 ICMPv6

pub const NDP_FLAG_SOLICITED: u32 = 0x4000_0000;
pub const NDP_FLAG_OVERRIDE: u32 = 0x2000_0000;

pub const DHCPV6_IAID: u32 = 1;
pub const DHCPV6_DUID_LL_LEN: usize = 10;

pub const DHCPV6_SOLICIT_FRAME_LEN: usize = 102; // 14 Eth + 40 IPv6 + 8 UDP + 40 DHCPv6
pub const DHCPV6_REQUEST_FRAME_MAX_LEN: usize = 198; // + up to 68 B SERVERID + 28 B IAADDR
pub const NDP_RS_FRAME_LEN: usize = 70; // 14 Eth + 40 IPv6 + 8 RS + 8 SLLA
pub const NDP_NA_FRAME_LEN: usize = 86; // 14 Eth + 40 IPv6 + 24 NA + 8 TLLA

pub const IPV6_ALL_NODES_LL: [u8; 16] = [
    0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01,
];
pub const IPV6_ALL_ROUTERS_LL: [u8; 16] = [
    0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x02,
];
pub const IPV6_ALL_DHCP_RELAY_LL: [u8; 16] = [
    0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0, 0x02,
];
pub const MAC_ALL_NODES_MCAST: [u8; 6] = [0x33, 0x33, 0x00, 0x00, 0x00, 0x01];
pub const MAC_ALL_ROUTERS_MCAST: [u8; 6] = [0x33, 0x33, 0x00, 0x00, 0x00, 0x02];
pub const MAC_ALL_DHCP_MCAST: [u8; 6] = [0x33, 0x33, 0x00, 0x01, 0x00, 0x02];

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Ipv6NetState {
    pub ndp_na_sent: u64,
    pub icmpv6_echo_replies_sent: u64,
    pub server_duid_len: usize,
    pub t1_secs: u32,
    pub t2_secs: u32,
    pub valid_secs: u32,
    pub ll: [u8; 16],
    pub addr: [u8; 16],
    pub router_ll: [u8; 16],
    pub server_duid: [u8; 64],
    pub router_mac: [u8; 6],
    pub xid: [u8; 3],
    pub addr_valid: bool,
    pub prefix_len: u8,
    pub router_known: bool,
    pub phase: u8,
    pub lease_gen: u8,
}

impl Ipv6NetState {
    pub open spec fn wf(&self) -> bool {
        &&& self.server_duid_len <= 64
        &&& (64u8 <= self.prefix_len && self.prefix_len <= 128u8 || self.prefix_len == 0u8)
    }

    pub const fn zeroed() -> (s: Ipv6NetState)
        ensures
            s.wf(),
            s.phase == IPV6_PHASE_DISCOVERING,
            !s.addr_valid,
            !s.router_known,
    {
        Ipv6NetState {
            ndp_na_sent: 0,
            icmpv6_echo_replies_sent: 0,
            server_duid_len: 0,
            t1_secs: 0,
            t2_secs: 0,
            valid_secs: 0,
            ll: [0u8; 16],
            addr: [0u8; 16],
            router_ll: [0u8; 16],
            server_duid: [0u8; 64],
            router_mac: [0u8; 6],
            xid: [0u8; 3],
            addr_valid: false,
            prefix_len: 128,
            router_known: false,
            phase: IPV6_PHASE_DISCOVERING,
            lease_gen: 0,
        }
    }

    pub fn new(mac: &[u8; 6], xid_seed: u32) -> (s: Ipv6NetState)
        ensures
            s.wf(),
            s.phase == IPV6_PHASE_DISCOVERING,
            !s.addr_valid,
            !s.router_known,
    {
        let ll = derive_eui64_link_local(mac);
        let xid = [
            ((xid_seed >> 16) & 0xff) as u8,
            ((xid_seed >> 8) & 0xff) as u8,
            (xid_seed & 0xff) as u8,
        ];
        Ipv6NetState {
            ndp_na_sent: 0,
            icmpv6_echo_replies_sent: 0,
            server_duid_len: 0,
            t1_secs: 0,
            t2_secs: 0,
            valid_secs: 0,
            ll,
            addr: [0u8; 16],
            router_ll: [0u8; 16],
            server_duid: [0u8; 64],
            router_mac: [0u8; 6],
            xid,
            addr_valid: false,
            prefix_len: 128,
            router_known: false,
            phase: IPV6_PHASE_DISCOVERING,
            lease_gen: 0,
        }
    }

    #[inline]
    pub fn owns_local_ip(&self, ip: &[u8; 16]) -> bool {
        ipv6_eq(&self.ll, ip)
            || (self.addr_valid
                && self.prefix_len >= 64
                && ipv6_prefix_eq(&self.addr, ip, self.prefix_len))
    }

    #[inline]
    pub fn matches_solicited_node(&self, dst: &[u8; 16]) -> bool {
        let sn_ll = solicited_node_multicast(&self.ll);
        if ipv6_eq(dst, &sn_ll) {
            return true;
        }
        if self.addr_valid {
            let sn_addr = solicited_node_multicast(&self.addr);
            if ipv6_eq(dst, &sn_addr) {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn set_prefix_len(&mut self, prefix_len: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            64u8 <= final(self).prefix_len && final(self).prefix_len <= 128u8,
    {
        self.prefix_len = if prefix_len < 64 {
            64
        } else if prefix_len > 128 {
            128
        } else {
            prefix_len
        };
    }

    #[inline]
    pub fn expire_lease(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).addr_valid,
            final(self).phase == IPV6_PHASE_DISCOVERING,
    {
        self.addr_valid = false;
        self.phase = IPV6_PHASE_DISCOVERING;
        self.addr = [0u8; 16];
        self.server_duid_len = 0;
        self.t1_secs = 0;
        self.t2_secs = 0;
        self.valid_secs = 0;
    }
}

// ---------------------------------------------------------------------------
// IPv6 Address Classification & Helpers
// ---------------------------------------------------------------------------

#[inline]
pub fn mac_is_valid_unicast(mac: &[u8; 6]) -> bool {
    let zero_mac = [0u8; 6];
    !mac_eq(mac, &zero_mac) && (mac[0] & 1u8) == 0
}

/// Return `true` iff `a` and `b` share the first `prefix_len` bits (clamped to `<= 128`).
pub fn ipv6_prefix_eq(a: &[u8; 16], b: &[u8; 16], prefix_len: u8) -> bool {
    if prefix_len >= 128 {
        return ipv6_eq(a, b);
    }
    let full = prefix_len / 8;
    let rem = prefix_len % 8;
    let tail_mask: u8 = if rem > 0 { 0xffu8 << (8 - rem) } else { 0 };
    let mut diff: u8 = 0;
    let b0: u8 = if 0 < full { 0xff } else if 0 == full { tail_mask } else { 0 };
    let b1: u8 = if 1 < full { 0xff } else if 1 == full { tail_mask } else { 0 };
    let b2: u8 = if 2 < full { 0xff } else if 2 == full { tail_mask } else { 0 };
    let b3: u8 = if 3 < full { 0xff } else if 3 == full { tail_mask } else { 0 };
    let b4: u8 = if 4 < full { 0xff } else if 4 == full { tail_mask } else { 0 };
    let b5: u8 = if 5 < full { 0xff } else if 5 == full { tail_mask } else { 0 };
    let b6: u8 = if 6 < full { 0xff } else if 6 == full { tail_mask } else { 0 };
    let b7: u8 = if 7 < full { 0xff } else if 7 == full { tail_mask } else { 0 };
    let b8: u8 = if 8 < full { 0xff } else if 8 == full { tail_mask } else { 0 };
    let b9: u8 = if 9 < full { 0xff } else if 9 == full { tail_mask } else { 0 };
    let b10: u8 = if 10 < full { 0xff } else if 10 == full { tail_mask } else { 0 };
    let b11: u8 = if 11 < full { 0xff } else if 11 == full { tail_mask } else { 0 };
    let b12: u8 = if 12 < full { 0xff } else if 12 == full { tail_mask } else { 0 };
    let b13: u8 = if 13 < full { 0xff } else if 13 == full { tail_mask } else { 0 };
    let b14: u8 = if 14 < full { 0xff } else if 14 == full { tail_mask } else { 0 };
    let b15: u8 = if 15 < full { 0xff } else if 15 == full { tail_mask } else { 0 };
    diff |= (a[0] ^ b[0]) & b0;
    diff |= (a[1] ^ b[1]) & b1;
    diff |= (a[2] ^ b[2]) & b2;
    diff |= (a[3] ^ b[3]) & b3;
    diff |= (a[4] ^ b[4]) & b4;
    diff |= (a[5] ^ b[5]) & b5;
    diff |= (a[6] ^ b[6]) & b6;
    diff |= (a[7] ^ b[7]) & b7;
    diff |= (a[8] ^ b[8]) & b8;
    diff |= (a[9] ^ b[9]) & b9;
    diff |= (a[10] ^ b[10]) & b10;
    diff |= (a[11] ^ b[11]) & b11;
    diff |= (a[12] ^ b[12]) & b12;
    diff |= (a[13] ^ b[13]) & b13;
    diff |= (a[14] ^ b[14]) & b14;
    diff |= (a[15] ^ b[15]) & b15;
    diff == 0
}

#[inline]
pub fn is_unspecified_ipv6(ip: &[u8; 16]) -> bool {
    let zero = [0u8; 16];
    ipv6_eq(ip, &zero)
}

#[inline]
pub fn is_multicast_ipv6(ip: &[u8; 16]) -> bool {
    ip[0] == 0xff
}

#[inline]
pub fn is_link_local_ipv6(ip: &[u8; 16]) -> bool {
    ip[0] == 0xfe && (ip[1] & 0xc0) == 0x80
}

/// Returns `true` for valid unicast IPv6 addresses, denylisting:
/// - `::/128` (unspecified)
/// - `::1/128` (loopback)
/// - `ff00::/8` (multicast)
/// - `::ffff:0:0/96` (IPv4-mapped)
/// Allows `fe80::/10` (link-local) and all other unicast prefixes.
pub fn is_valid_unicast_ipv6(ip: &[u8; 16]) -> bool {
    // Multicast ff00::/8
    if ip[0] == 0xff {
        return false;
    }
    // Check prefix ip[0..10] == 0
    let mut all_zero_10 = true;
    let mut i: usize = 0;
    while i < 10
        invariant
            0 <= i <= 10,
        decreases 10 - i,
    {
        if ip[i] != 0 {
            all_zero_10 = false;
            break;
        }
        i += 1;
    }
    if all_zero_10 {
        // ::ffff:0:0/96 (IPv4-mapped)
        if ip[10] == 0xff && ip[11] == 0xff {
            return false;
        }
        // ::/128 or ::1/128
        if ip[10] == 0
            && ip[11] == 0
            && ip[12] == 0
            && ip[13] == 0
            && ip[14] == 0
            && (ip[15] == 0 || ip[15] == 1)
        {
            return false;
        }
    }
    true
}

/// Derive an RFC 4291 modified EUI-64 link-local address (`fe80::/64`) from a 6-byte MAC.
pub fn derive_eui64_link_local(mac: &[u8; 6]) -> [u8; 16] {
    [
        0xfe,
        0x80,
        0,
        0,
        0,
        0,
        0,
        0,
        mac[0] ^ 0x02,
        mac[1],
        mac[2],
        0xff,
        0xfe,
        mac[3],
        mac[4],
        mac[5],
    ]
}

/// Compute the solicited-node multicast address `ff02::1:ffXX:XXXX` for `target`.
pub fn solicited_node_multicast(target: &[u8; 16]) -> [u8; 16] {
    [
        0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff, target[13], target[14], target[15],
    ]
}

/// Compute the Ethernet multicast MAC `33:33:ff:XX:XX:XX` for a solicited-node address.
pub fn solicited_node_mcast_mac(target: &[u8; 16]) -> [u8; 6] {
    [0x33, 0x33, 0xff, target[13], target[14], target[15]]
}

// ---------------------------------------------------------------------------
// IPv6 Fixed Header Parser & Builder
// ---------------------------------------------------------------------------

pub open spec fn ipv6_shape_valid(b: Seq<u8>) -> bool {
    &&& b.len() >= IPV6_HDR_LEN
    &&& b.len() <= 0x10027
    &&& (b[0] >> 4u8) == 6u8
    &&& IPV6_HDR_LEN + (spec_u16_be(b, 4) as int) <= b.len()
    &&& (b[6] == IPV4_PROTO_TCP || b[6] == IPV4_PROTO_UDP || b[6] == IPV6_PROTO_ICMPV6)
}

pub struct Ipv6Packet<'a> {
    pub next_header: u8,
    pub hop_limit: u8,
    pub src: [u8; 16],
    pub dst: [u8; 16],
    pub payload: &'a [u8],
}

impl<'a> Ipv6Packet<'a> {
    /// Parse a fixed 40-byte IPv6 header (no extension headers accepted).
    /// Slices `payload` to `&b[40..40 + payload_len]`, stripping any Ethernet trailing padding.
    pub fn parse(b: &'a [u8]) -> (r: Option<Ipv6Packet<'a>>)
        ensures
            r matches Some(p) ==> {
                &&& b@.len() >= IPV6_HDR_LEN
                &&& (b@[0] >> 4u8) == 6u8
                &&& p.next_header == b@[6]
                &&& p.hop_limit == b@[7]
                &&& p.src@ =~= b@.subrange(8, 24)
                &&& p.dst@ =~= b@.subrange(24, 40)
                &&& p.payload@.len() <= 0xffff
                &&& IPV6_HDR_LEN + p.payload@.len() <= b@.len()
                &&& (p.next_header == IPV4_PROTO_TCP
                    || p.next_header == IPV4_PROTO_UDP
                    || p.next_header == IPV6_PROTO_ICMPV6)
            },
    {
        if b.len() < IPV6_HDR_LEN {
            return None;
        }
        let ver = b[0] >> 4u8;
        if ver != 6 {
            return None;
        }
        let payload_len = read_u16_be(b, 4) as usize;
        if payload_len > b.len() - IPV6_HDR_LEN {
            return None;
        }
        let next_header = b[6];
        if next_header != IPV4_PROTO_TCP
            && next_header != IPV4_PROTO_UDP
            && next_header != IPV6_PROTO_ICMPV6
        {
            return None;
        }
        let hop_limit = b[7];
        let src = read_ipv6_addr(b, 8);
        let dst = read_ipv6_addr(b, 24);
        let payload = &b[IPV6_HDR_LEN..IPV6_HDR_LEN + payload_len];
        Some(Ipv6Packet {
            next_header,
            hop_limit,
            src,
            dst,
            payload,
        })
    }
}

/// Write a 40-byte IPv6 header at `buf[off..off + 40]`.
pub fn write_ipv6_header(
    buf: &mut [u8],
    off: usize,
    next_header: u8,
    hop_limit: u8,
    src: &[u8; 16],
    dst: &[u8; 16],
    payload_len: usize,
)
    requires
        off + IPV6_HDR_LEN <= old(buf)@.len(),
        payload_len <= 0xffff,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int|
            0 <= k < final(buf)@.len() && (k < off || k >= off + IPV6_HDR_LEN)
                ==> final(buf)@[k] == old(buf)@[k],
{
    buf[off] = 0x60; // Version 6, Traffic Class 0
    buf[off + 1] = 0x00;
    buf[off + 2] = 0x00; // Flow Label 0
    buf[off + 3] = 0x00;
    write_u16_be(buf, off + 4, payload_len as u16);
    buf[off + 6] = next_header;
    buf[off + 7] = hop_limit;
    write_ipv6_addr(buf, off + 8, src);
    write_ipv6_addr(buf, off + 24, dst);
}

// ---------------------------------------------------------------------------
// RFC 8200 §8.1 Upper-Layer Pseudo-Header Checksums
// ---------------------------------------------------------------------------

/// Accumulate the RFC 8200 §8.1 IPv6 pseudo-header into a 32-bit one's-complement sum.
pub fn ipv6_pseudo_header_sum(
    src: &[u8; 16],
    dst: &[u8; 16],
    next_header: u8,
    upper_len: usize,
) -> (s: u32)
    requires
        upper_len <= 0xffff,
    ensures
        s <= 0x3fff_ffff,
{
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            i % 2 == 0,
            sum <= 0xffffu32 * ((i / 2) as u32),
        decreases 16 - i,
    {
        sum += read_u16_be(src, i) as u32;
        i += 2;
    }
    let mut j: usize = 0;
    while j < 16
        invariant
            0 <= j <= 16,
            j % 2 == 0,
            sum <= 0xffffu32 * 8u32 + 0xffffu32 * ((j / 2) as u32),
        decreases 16 - j,
    {
        sum += read_u16_be(dst, j) as u32;
        j += 2;
    }
    sum += upper_len as u32;
    sum += next_header as u32;
    sum
}

/// Compute the RFC 8200 §8.1 upper-layer checksum (TCP, UDP, ICMPv6) over `data`.
pub fn ipv6_upper_checksum(
    src: &[u8; 16],
    dst: &[u8; 16],
    next_header: u8,
    data: &[u8],
) -> (r: u16)
    requires
        data@.len() <= 0xffff,
{
    let s0 = ipv6_pseudo_header_sum(src, dst, next_header, data.len());
    fold_checksum(s0 + checksum_accumulate(data, 0))
}

/// Compute the UDPv6 checksum (maps `0x0000` to `0xffff` per RFC 8200 §8.1).
pub fn udp_ipv6_checksum(src: &[u8; 16], dst: &[u8; 16], udp_bytes: &[u8]) -> (r: u16)
    requires
        udp_bytes@.len() <= 0xffff,
{
    let raw = ipv6_upper_checksum(src, dst, IPV4_PROTO_UDP, udp_bytes);
    if raw == 0 {
        0xffff
    } else {
        raw
    }
}

/// Verify an inbound UDPv6 checksum. Per RFC 8200 §8.1, a zero checksum MUST be rejected.
pub fn udp_ipv6_checksum_valid(src: &[u8; 16], dst: &[u8; 16], udp_bytes: &[u8]) -> bool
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
        return false;
    }
    let s0 = ipv6_pseudo_header_sum(src, dst, IPV4_PROTO_UDP, ulen);
    fold_checksum(s0 + checksum_accumulate(&udp_bytes[..ulen], 0)) == 0
}

// ---------------------------------------------------------------------------
// ICMPv6 NDP (RFC 4861 §7.1.1, §7.2.4, §6.1.2)
// ---------------------------------------------------------------------------

/// Validate remaining NDP options starting at `start_off` (with `start_steps` already
/// consumed), rejecting `len_units == 0`, truncation, trailing garbage, or any duplicate
/// option of type `forbid_type`.
#[inline(never)]
fn validate_ndp_opts_no_dup(
    opts: &[u8],
    start_off: usize,
    start_steps: usize,
    forbid_type: u8,
) -> bool
    requires
        opts@.len() <= 0xffff,
        start_off <= opts@.len(),
        start_steps <= 64,
{
    let n = opts.len();
    let mut off = start_off;
    let mut steps = start_steps;
    while off < n && steps < 64
        invariant
            0 <= off <= n,
            n == opts@.len(),
            n <= 0xffff,
            0 <= steps <= 64,
        decreases 64 - steps,
    {
        if off + 2 > n {
            return false;
        }
        let kind = opts[off];
        let len_units = opts[off + 1] as usize;
        if len_units == 0 || kind == forbid_type || len_units > 0x1fff {
            return false;
        }
        let opt_bytes = len_units * 8;
        if off + opt_bytes > n {
            return false;
        }
        off += opt_bytes;
        steps += 1;
    }
    off == n
}

/// Write an Ethernet + IPv6 + ICMPv6 Neighbor Advertisement frame (`86` bytes).
#[inline(never)]
pub fn write_icmpv6_na_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    my_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    target: &[u8; 16],
    flags: u32,
) -> (n: usize)
    requires
        old(buf)@.len() >= NDP_NA_FRAME_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n == NDP_NA_FRAME_LEN,
{
    let icmp_len: usize = 32; // 24 NA + 8 TLLA
    write_eth_header(buf, dst_mac, my_mac, ETHERTYPE_IPV6);
    write_ipv6_header(buf, ETH_HDR_LEN, IPV6_PROTO_ICMPV6, 255, src_ip, dst_ip, icmp_len);
    let off = ETH_HDR_LEN + IPV6_HDR_LEN; // 54
    buf[off] = ICMPV6_TYPE_NA;
    buf[off + 1] = 0;
    write_u16_be(buf, off + 2, 0); // checksum placeholder
    write_u32_be(buf, off + 4, flags);
    write_ipv6_addr(buf, off + 8, target);
    // Option 2: Target Link-Layer Address
    buf[off + 24] = NDP_OPT_TLLA;
    buf[off + 25] = 1; // 1 * 8 = 8 bytes
    write_mac(buf, off + 26, my_mac);
    let csum = ipv6_upper_checksum(src_ip, dst_ip, IPV6_PROTO_ICMPV6, &buf[off..off + icmp_len]);
    write_u16_be(buf, off + 2, csum);
    NDP_NA_FRAME_LEN
}

/// Process an inbound ICMPv6 Neighbor Solicitation (RFC 4861 §7.1.1 & §7.2.4) and, if valid,
/// write the corresponding Neighbor Advertisement into `tx`.
#[inline(never)]
pub fn handle_icmpv6_ns(
    ipv6: &Ipv6NetState,
    eth_src_mac: &[u8; 6],
    my_mac: &[u8; 6],
    ip: &Ipv6Packet<'_>,
    tx: &mut [u8],
) -> (r: Option<usize>)
    requires
        old(tx)@.len() >= MIN_TX_BUF_LEN,
        ip.payload@.len() <= 0xffff,
    ensures
        final(tx)@.len() == old(tx)@.len(),
        r matches Some(n) ==> n == NDP_NA_FRAME_LEN && n <= final(tx)@.len(),
{
    if ip.hop_limit != 255 || ip.payload.len() < 24 {
        return None;
    }
    if ip.payload[0] != ICMPV6_TYPE_NS || ip.payload[1] != 0 {
        return None;
    }
    if ipv6_upper_checksum(&ip.src, &ip.dst, IPV6_PROTO_ICMPV6, ip.payload) != 0 {
        return None;
    }
    let target = read_ipv6_addr(ip.payload, 8);
    if is_multicast_ipv6(&target) || !ipv6.owns_local_ip(&target) {
        return None;
    }
    let src_unspec = is_unspecified_ipv6(&ip.src);
    let n = ip.payload.len();
    let mut off: usize = 24;
    let mut steps: usize = 0;
    while off < n && steps < 64
        invariant
            tx@.len() == old(tx)@.len(),
            tx@.len() >= MIN_TX_BUF_LEN,
            24 <= off <= n,
            n == ip.payload@.len(),
            n <= 0xffff,
            0 <= steps <= 64,
        decreases 64 - steps,
    {
        if off + 2 > n {
            return None;
        }
        let kind = ip.payload[off];
        let len_units = ip.payload[off + 1] as usize;
        if len_units == 0 {
            return None;
        }
        if kind == NDP_OPT_SLLA {
            if src_unspec || len_units != 1 || off + 8 > n {
                // DAD NS MUST NOT contain SLLA; SLLA must be exactly 8 bytes.
                return None;
            }
            let slla_mac = read_mac(&ip.payload[off..off + 8], 2);
            if !mac_is_valid_unicast(&slla_mac) {
                return None;
            }
            if !validate_ndp_opts_no_dup(ip.payload, off + 8, steps + 1, NDP_OPT_SLLA) {
                return None;
            }
            if !is_valid_unicast_ipv6(&ip.src) {
                return None;
            }
            if is_multicast_ipv6(&ip.dst) {
                // Multicast NS: require solicited-node multicast matching `target` (works across `/96`).
                let expected_sn = solicited_node_multicast(&target);
                if !ipv6_eq(&ip.dst, &expected_sn) {
                    return None;
                }
            } else if !ipv6.owns_local_ip(&ip.dst) {
                return None;
            }
            let out_len = write_icmpv6_na_frame(
                tx,
                &slla_mac,
                my_mac,
                &target,
                &ip.src,
                &target,
                NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE,
            );
            return Some(out_len);
        }
        if len_units > 0x1fff {
            return None;
        }
        let opt_bytes = len_units * 8;
        if off + opt_bytes > n {
            return None;
        }
        off += opt_bytes;
        steps += 1;
    }
    if off != n {
        return None;
    }
    // No SLLA option present (all options validated).
    if src_unspec {
        // RFC 4861 §7.2.4: DAD NA to ff02::1 (33:33:00:00:00:01) with Override ONLY (S = 0).
        let out_len = write_icmpv6_na_frame(
            tx,
            &MAC_ALL_NODES_MCAST,
            my_mac,
            &target,
            &IPV6_ALL_NODES_LL,
            &target,
            NDP_FLAG_OVERRIDE,
        );
        return Some(out_len);
    }
    if !is_valid_unicast_ipv6(&ip.src) || is_multicast_ipv6(&ip.dst) {
        // Multicast NS requires SLLA.
        return None;
    }
    // Unicast NUD NS without SLLA: destination must be local; reply to eth_src_mac.
    if !ipv6.owns_local_ip(&ip.dst) || !mac_is_valid_unicast(eth_src_mac) {
        return None;
    }
    let out_len = write_icmpv6_na_frame(
        tx,
        eth_src_mac,
        my_mac,
        &target,
        &ip.src,
        &target,
        NDP_FLAG_SOLICITED | NDP_FLAG_OVERRIDE,
    );
    Some(out_len)
}

/// Write an ICMPv6 Router Solicitation frame to `ff02::2` (`33:33:00:00:00:02`) with SLLA.
#[inline(never)]
pub fn write_icmpv6_rs_frame(buf: &mut [u8], my_mac: &[u8; 6], my_ll: &[u8; 16]) -> (n: usize)
    requires
        old(buf)@.len() >= NDP_RS_FRAME_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n == NDP_RS_FRAME_LEN,
{
    let icmp_len: usize = 16; // 8 RS + 8 SLLA
    write_eth_header(buf, &MAC_ALL_ROUTERS_MCAST, my_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        buf,
        ETH_HDR_LEN,
        IPV6_PROTO_ICMPV6,
        255,
        my_ll,
        &IPV6_ALL_ROUTERS_LL,
        icmp_len,
    );
    let off = ETH_HDR_LEN + IPV6_HDR_LEN;
    buf[off] = ICMPV6_TYPE_RS;
    buf[off + 1] = 0;
    write_u16_be(buf, off + 2, 0);
    write_u32_be(buf, off + 4, 0);
    buf[off + 8] = NDP_OPT_SLLA;
    buf[off + 9] = 1;
    write_mac(buf, off + 10, my_mac);
    let csum = ipv6_upper_checksum(
        my_ll,
        &IPV6_ALL_ROUTERS_LL,
        IPV6_PROTO_ICMPV6,
        &buf[off..off + icmp_len],
    );
    write_u16_be(buf, off + 2, csum);
    NDP_RS_FRAME_LEN
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct NdpRa {
    pub router_lifetime: u16,
    pub has_slla: bool,
    pub _pad: u8,
    pub slla: [u8; 6],
    pub _pad2: [u8; 6],
}

impl NdpRa {
    pub const fn zeroed() -> NdpRa {
        NdpRa {
            router_lifetime: 0,
            has_slla: false,
            _pad: 0,
            slla: [0u8; 6],
            _pad2: [0u8; 6],
        }
    }
}

/// Validate and apply an ICMPv6 Router Advertisement (RFC 4861 §6.1.2) directly to `ipv6`.
#[inline(never)]
pub fn apply_icmpv6_ra(ipv6: &mut Ipv6NetState, ip: &Ipv6Packet<'_>)
    requires
        old(ipv6).wf(),
        ip.payload@.len() <= 0xffff,
    ensures
        final(ipv6).wf(),
{
    if ip.hop_limit != 255 || ip.payload.len() < 16 {
        return;
    }
    if ip.payload[0] != ICMPV6_TYPE_RA || ip.payload[1] != 0 {
        return;
    }
    if !is_link_local_ipv6(&ip.src) {
        return;
    }
    if ipv6_upper_checksum(&ip.src, &ip.dst, IPV6_PROTO_ICMPV6, ip.payload) != 0 {
        return;
    }
    let router_lifetime = read_u16_be(ip.payload, 6);
    let n = ip.payload.len();
    let mut off: usize = 16;
    let mut steps: usize = 0;
    while off < n && steps < 64
        invariant
            ipv6.wf(),
            16 <= off <= n,
            n == ip.payload@.len(),
            n <= 0xffff,
            0 <= steps <= 64,
        decreases 64 - steps,
    {
        if off + 2 > n {
            return;
        }
        let kind = ip.payload[off];
        let len_units = ip.payload[off + 1] as usize;
        if len_units == 0 {
            return;
        }
        if kind == NDP_OPT_SLLA {
            if len_units != 1 || off + 8 > n {
                return;
            }
            let mac = read_mac(&ip.payload[off..off + 8], 2);
            if !mac_is_valid_unicast(&mac) {
                return;
            }
            if !validate_ndp_opts_no_dup(ip.payload, off + 8, steps + 1, NDP_OPT_SLLA) {
                return;
            }
            if router_lifetime == 0 {
                if ipv6.router_known && ipv6_eq(&ipv6.router_ll, &ip.src) {
                    ipv6.router_known = false;
                }
            } else {
                ipv6.router_ll = ip.src;
                ipv6.router_mac = mac;
                ipv6.router_known = true;
            }
            return;
        }
        if len_units > 0x1fff {
            return;
        }
        let opt_bytes = len_units * 8;
        if off + opt_bytes > n {
            return;
        }
        off += opt_bytes;
        steps += 1;
    }
    if off == n && router_lifetime == 0 && ipv6.router_known && ipv6_eq(&ipv6.router_ll, &ip.src) {
        ipv6.router_known = false;
    }
}

/// Validate and parse an ICMPv6 Router Advertisement (RFC 4861 §6.1.2) into `out`.
#[inline(never)]
pub fn parse_icmpv6_ra_into(ip: &Ipv6Packet<'_>, out: &mut NdpRa) -> bool
    requires
        ip.payload@.len() <= 0xffff,
{
    if ip.hop_limit != 255 || ip.payload.len() < 16 {
        return false;
    }
    if ip.payload[0] != ICMPV6_TYPE_RA || ip.payload[1] != 0 {
        return false;
    }
    if !is_link_local_ipv6(&ip.src) {
        return false;
    }
    if ipv6_upper_checksum(&ip.src, &ip.dst, IPV6_PROTO_ICMPV6, ip.payload) != 0 {
        return false;
    }
    let router_lifetime = read_u16_be(ip.payload, 6);
    let n = ip.payload.len();
    let mut off: usize = 16;
    let mut steps: usize = 0;
    while off < n && steps < 64
        invariant
            16 <= off <= n,
            n == ip.payload@.len(),
            n <= 0xffff,
            0 <= steps <= 64,
        decreases 64 - steps,
    {
        if off + 2 > n {
            return false;
        }
        let kind = ip.payload[off];
        let len_units = ip.payload[off + 1] as usize;
        if len_units == 0 {
            return false;
        }
        if kind == NDP_OPT_SLLA {
            if len_units != 1 || off + 8 > n {
                return false;
            }
            let mac = read_mac(&ip.payload[off..off + 8], 2);
            if !mac_is_valid_unicast(&mac) {
                return false;
            }
            if !validate_ndp_opts_no_dup(ip.payload, off + 8, steps + 1, NDP_OPT_SLLA) {
                return false;
            }
            out.router_lifetime = router_lifetime;
            out.has_slla = true;
            out.slla = mac;
            return true;
        }
        if len_units > 0x1fff {
            return false;
        }
        let opt_bytes = len_units * 8;
        if off + opt_bytes > n {
            return false;
        }
        off += opt_bytes;
        steps += 1;
    }
    if off != n {
        return false;
    }
    out.router_lifetime = router_lifetime;
    out.has_slla = false;
    true
}

/// Validate and parse an ICMPv6 Router Advertisement (RFC 4861 §6.1.2).
pub fn parse_icmpv6_ra(ip: &Ipv6Packet<'_>) -> Option<NdpRa>
    requires
        ip.payload@.len() <= 0xffff,
{
    let mut ra = NdpRa::zeroed();
    if parse_icmpv6_ra_into(ip, &mut ra) {
        Some(ra)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// ICMPv6 Echo Request / Reply (RFC 4443 §4.1, §4.2)
// ---------------------------------------------------------------------------

pub struct Icmpv6Echo<'a> {
    pub id: u16,
    pub seq: u16,
    pub data: &'a [u8],
}

impl<'a> Icmpv6Echo<'a> {
    pub fn parse_request(ip: &Ipv6Packet<'a>) -> Option<Icmpv6Echo<'a>>
        requires
            ip.payload@.len() <= 0xffff,
    {
        if ip.payload.len() < ICMP_HDR_LEN {
            return None;
        }
        if ip.payload[0] != ICMPV6_TYPE_ECHO_REQUEST || ip.payload[1] != 0 {
            return None;
        }
        if ipv6_upper_checksum(&ip.src, &ip.dst, IPV6_PROTO_ICMPV6, ip.payload) != 0 {
            return None;
        }
        Some(Icmpv6Echo {
            id: read_u16_be(ip.payload, 4),
            seq: read_u16_be(ip.payload, 6),
            data: &ip.payload[ICMP_HDR_LEN..ip.payload.len()],
        })
    }
}

/// Build an Ethernet + IPv6 + ICMPv6 Echo Reply frame (`data.len() <= 1412`).
#[inline(always)]
pub fn write_icmpv6_echo_reply_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    echo: &Icmpv6Echo<'_>,
) -> (r: Option<usize>)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r matches Some(n) ==>
            n == ETH_HDR_LEN + IPV6_HDR_LEN + ICMP_HDR_LEN + echo.data@.len()
                && n <= final(buf)@.len(),
{
    if echo.data.len() > IPV6_ICMP_ECHO_MAX_DATA {
        return None;
    }
    let icmp_len = ICMP_HDR_LEN + echo.data.len();
    let total_len = ETH_HDR_LEN + IPV6_HDR_LEN + icmp_len;
    if buf.len() < total_len {
        return None;
    }
    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV6);
    write_ipv6_header(buf, ETH_HDR_LEN, IPV6_PROTO_ICMPV6, 64, src_ip, dst_ip, icmp_len);
    let pseudo = ipv6_pseudo_header_sum(src_ip, dst_ip, IPV6_PROTO_ICMPV6, icmp_len);
    let hdr_sum: u32 = (ICMPV6_TYPE_ECHO_REPLY as u32) * 256u32
        + (echo.id as u32)
        + (echo.seq as u32);
    let data_sum = checksum_accumulate(echo.data, 0);
    let csum = fold_checksum(pseudo + hdr_sum + data_sum);
    let icmp_off = ETH_HDR_LEN + IPV6_HDR_LEN;
    buf[icmp_off] = ICMPV6_TYPE_ECHO_REPLY;
    buf[icmp_off + 1] = 0;
    write_u16_be(buf, icmp_off + 2, csum);
    write_u16_be(buf, icmp_off + 4, echo.id);
    write_u16_be(buf, icmp_off + 6, echo.seq);
    let data_off = icmp_off + ICMP_HDR_LEN;
    let dlen = echo.data.len();
    let mut i: usize = 0;
    while i < dlen
        invariant
            dlen == echo.data@.len(),
            data_off + dlen == total_len,
            total_len <= buf@.len(),
            buf@.len() == old(buf)@.len(),
            i <= dlen,
        decreases dlen - i,
    {
        // CT-workaround: prevents lowering to memcpy without symbolic PubMemRange merge.
        buf[data_off + i] = ct_barrier_u8(echo.data[i]);
        i += 1;
    }
    Some(total_len)
}

// ---------------------------------------------------------------------------
// Stateful DHCPv6 Client (RFC 8415 IA_NA, DUID-LL)
// ---------------------------------------------------------------------------

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Dhcpv6Lease {
    pub server_duid_len: usize,
    pub t1_secs: u32,
    pub t2_secs: u32,
    pub preferred_secs: u32,
    pub valid_secs: u32,
    pub addr: [u8; 16],
    pub server_duid: [u8; 64],
    pub msg_type: u8,
    pub _pad: [u8; 7],
}

impl Dhcpv6Lease {
    pub const fn zeroed() -> (l: Dhcpv6Lease)
        ensures
            l.server_duid_len == 0,
    {
        Dhcpv6Lease {
            server_duid_len: 0,
            t1_secs: 0,
            t2_secs: 0,
            preferred_secs: 0,
            valid_secs: 0,
            addr: [0u8; 16],
            server_duid: [0u8; 64],
            msg_type: 0,
            _pad: [0u8; 7],
        }
    }
}

fn write_duid_ll(buf: &mut [u8], off: usize, mac: &[u8; 6])
    requires
        off <= usize::MAX - DHCPV6_DUID_LL_LEN,
        off + DHCPV6_DUID_LL_LEN <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    write_u16_be(buf, off, 3); // DUID-LL
    write_u16_be(buf, off + 2, 1); // Hardware type Ethernet
    write_mac(buf, off + 4, mac);
}

fn duid_ll_matches(slice: &[u8], mac: &[u8; 6]) -> bool {
    if slice.len() != DHCPV6_DUID_LL_LEN {
        return false;
    }
    read_u16_be(slice, 0) == 3
        && read_u16_be(slice, 2) == 1
        && slice[4] == mac[0]
        && slice[5] == mac[1]
        && slice[6] == mac[2]
        && slice[7] == mac[3]
        && slice[8] == mac[4]
        && slice[9] == mac[5]
}

/// Parse an `IAADDR` (Option 5) payload for `STATUS_CODE == 0` if present.
#[inline(never)]
fn parse_iaaddr_status_ok(opts: &[u8]) -> bool {
    let n = opts.len();
    let mut off: usize = 0;
    while off < n
        invariant
            0 <= off <= n,
            n == opts@.len(),
        decreases n - off,
    {
        if n - off < 4 {
            return false;
        }
        let code = read_u16_be(opts, off);
        let olen = read_u16_be(opts, off + 2) as usize;
        let voff = off + 4;
        if olen > n - voff {
            return false;
        }
        if code == DHCPV6_OPT_STATUS_CODE {
            if olen < 2 {
                return false;
            }
            if read_u16_be(opts, voff) != 0 {
                return false;
            }
        }
        off = voff + olen;
    }
    off == n
}

/// Parse an `IA_NA` (Option 3) payload, checking `IAID == 1`, `STATUS_CODE == 0`,
/// `T1`/`T2` ordering, and writing a valid non-link-local unicast `IAADDR` into `out`.
#[inline(never)]
fn parse_ia_na_option(data: &[u8], out: &mut Dhcpv6Lease) -> (ok: bool)
    ensures
        final(out).server_duid_len == old(out).server_duid_len,
{
    if data.len() < 12 {
        return false;
    }
    if read_u32_be(data, 0) != DHCPV6_IAID {
        return false;
    }
    let init_t1 = read_u32_be(data, 4);
    let init_t2 = read_u32_be(data, 8);
    if init_t2 > 0 && init_t2 < init_t1 {
        return false;
    }
    out.t1_secs = init_t1;
    out.t2_secs = init_t2;
    out.valid_secs = 0;
    let n = data.len();
    let mut off: usize = 12;

    while off < n
        invariant
            12 <= off <= n,
            n == data@.len(),
            out.server_duid_len == old(out).server_duid_len,
        decreases n - off,
    {
        if n - off < 4 {
            return false;
        }
        let code = read_u16_be(data, off);
        let olen = read_u16_be(data, off + 2) as usize;
        let voff = off + 4;
        if olen > n - voff {
            return false;
        }
        if code == DHCPV6_OPT_STATUS_CODE {
            if olen < 2 || read_u16_be(data, voff) != 0 {
                return false;
            }
        } else if code == DHCPV6_OPT_IAADDR {
            if olen < 24 {
                return false;
            }
            let cand_addr = read_ipv6_addr(data, voff);
            let cand_pref = read_u32_be(data, voff + 16);
            let cand_valid = read_u32_be(data, voff + 20);
            if olen > 24 {
                if !parse_iaaddr_status_ok(&data[voff + 24..voff + olen]) {
                    return false;
                }
            }
            if !is_valid_unicast_ipv6(&cand_addr) || is_link_local_ipv6(&cand_addr) {
                return false;
            }
            if cand_valid < 60 || cand_pref > cand_valid {
                return false;
            }
            if out.valid_secs == 0 {
                out.addr = cand_addr;
                out.preferred_secs = cand_pref;
                out.valid_secs = cand_valid;
            }
        }
        off = voff + olen;
    }
    if off != n || out.valid_secs == 0 {
        return false;
    }
    let raw_t1 = out.t1_secs;
    let raw_t2 = out.t2_secs;
    let pref_secs = out.preferred_secs;
    let t1 = if raw_t1 == 0 {
        if pref_secs == 0xffff_ffff {
            0xffff_ffff
        } else {
            pref_secs / 2
        }
    } else {
        raw_t1
    };
    let t2 = if raw_t2 == 0 {
        if pref_secs == 0xffff_ffff {
            0xffff_ffff
        } else {
            ((pref_secs as u64) * 4 / 5) as u32
        }
    } else {
        raw_t2
    };
    if t2 > 0 && t2 < t1 {
        return false;
    }
    out.t1_secs = t1;
    out.t2_secs = t2;
    true
}

/// Bounded RFC 8415 DHCPv6 ADVERTISE/REPLY parser writing into a caller-supplied
/// `Dhcpv6Lease` buffer (avoiding large `sret` copies in steady-state verification).
#[inline(never)]
pub fn parse_dhcpv6_reply_into(
    b: &[u8],
    expected_xid: &[u8; 3],
    my_mac: &[u8; 6],
    out: &mut Dhcpv6Lease,
) -> (ok: bool)
    ensures
        ok ==> final(out).server_duid_len >= 1 && final(out).server_duid_len <= 64,
{
    if b.len() < 4 || b.len() > 1500 {
        return false;
    }
    if b[0] != DHCPV6_ADVERTISE && b[0] != DHCPV6_REPLY {
        return false;
    }
    if b[1] != expected_xid[0] || b[2] != expected_xid[1] || b[3] != expected_xid[2] {
        return false;
    }
    out.msg_type = b[0];
    out.server_duid_len = 0;
    out.valid_secs = 0;
    out._pad[0] = 0; // client_ok
    out._pad[1] = 0; // ia_ok
    let n = b.len();
    let mut off: usize = 4;

    while off < n
        invariant
            4 <= off <= n,
            n == b@.len(),
            out.server_duid_len <= 64,
        decreases n - off,
    {
        if n - off < 4 {
            return false;
        }
        let code = read_u16_be(b, off);
        let olen = read_u16_be(b, off + 2) as usize;
        let voff = off + 4;
        if olen > n - voff {
            return false;
        }
        if code == DHCPV6_OPT_CLIENTID {
            if !duid_ll_matches(&b[voff..voff + olen], my_mac) {
                return false;
            }
            out._pad[0] = 1;
        } else if code == DHCPV6_OPT_SERVERID {
            if olen == 0 || olen > 64 || out.server_duid_len != 0 {
                return false;
            }
            let mut i: usize = 0;
            while i < 64
                invariant
                    0 <= i <= 64,
                    olen <= 64,
                    voff + olen <= n,
                    n == b@.len(),
                    out.server_duid_len <= 64,
                decreases 64 - i,
            {
                if i < olen && voff + i < n {
                    out.server_duid[i] = b[voff + i];
                }
                i += 1;
            }
            out.server_duid_len = olen;
        } else if code == DHCPV6_OPT_STATUS_CODE {
            if olen < 2 || read_u16_be(b, voff) != 0 {
                return false;
            }
        } else if code == DHCPV6_OPT_IA_NA {
            if out._pad[1] == 0 && parse_ia_na_option(&b[voff..voff + olen], out) {
                out._pad[1] = 1;
            }
        }
        off = voff + olen;
    }
    if off != n || out._pad[0] == 0 || out.server_duid_len == 0 || out._pad[1] == 0 {
        return false;
    }
    true
}

/// Bounded RFC 8415 DHCPv6 ADVERTISE/REPLY parser returning `Option<Dhcpv6Lease>`.
pub fn parse_dhcpv6_reply(
    b: &[u8],
    expected_xid: &[u8; 3],
    my_mac: &[u8; 6],
) -> (r: Option<Dhcpv6Lease>)
    ensures
        r matches Some(l) ==> l.server_duid_len >= 1 && l.server_duid_len <= 64,
{
    let mut lease = Dhcpv6Lease::zeroed();
    if parse_dhcpv6_reply_into(b, expected_xid, my_mac, &mut lease) {
        Some(lease)
    } else {
        None
    }
}

/// Build a DHCPv6 `SOLICIT`, `REQUEST`, `RENEW`, or `REBIND` frame sent to
/// `ff02::1:2:547` (`33:33:00:01:00:02`). Includes `CLIENTID` (`DUID-LL`), mandatory
/// `ELAPSED_TIME` Option 8, `IA_NA` (`IAID = 1`), optional `SERVERID`, and optional
/// `IAADDR`; omits Rapid Commit Option 14.
#[inline(never)]
pub fn write_dhcpv6_client_frame(
    buf: &mut [u8],
    my_mac: &[u8; 6],
    my_ll: &[u8; 16],
    xid: &[u8; 3],
    msg_type: u8,
    server_duid: &[u8],
    req_addr: Option<&[u8; 16]>,
) -> (r: Option<usize>)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
        server_duid@.len() <= 64,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r matches Some(n) ==> n <= final(buf)@.len(),
{
    let include_sid = server_duid.len() > 0 && msg_type != DHCPV6_SOLICIT && msg_type != DHCPV6_REBIND;
    let sid_len = if include_sid { server_duid.len() } else { 0 };
    let sid_opt_bytes = if include_sid { 4 + sid_len } else { 0 };
    let iaaddr_opt_bytes = if req_addr.is_some() { 4 + 24 } else { 0 };
    let ia_na_data_len = 12 + iaaddr_opt_bytes;
    let dhcp_len = 4 // msg_type + xid
        + (4 + DHCPV6_DUID_LL_LEN) // CLIENTID
        + (4 + 2) // ELAPSED_TIME
        + sid_opt_bytes // optional SERVERID
        + (4 + ia_na_data_len); // IA_NA
    let udp_len = UDP_HDR_LEN + dhcp_len;
    let total_len = ETH_HDR_LEN + IPV6_HDR_LEN + udp_len;
    if total_len > buf.len() {
        return None;
    }

    let mut z: usize = 0;
    while z < 256
        invariant
            buf@.len() == old(buf)@.len(),
            buf@.len() >= MIN_TX_BUF_LEN,
            z <= 256,
        decreases 256 - z,
    {
        buf[z] = ct_barrier_u8(0u8);
        z += 1;
    }

    write_eth_header(buf, &MAC_ALL_DHCP_MCAST, my_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        buf,
        ETH_HDR_LEN,
        IPV4_PROTO_UDP,
        1,
        my_ll,
        &IPV6_ALL_DHCP_RELAY_LL,
        udp_len,
    );
    let udp_off = ETH_HDR_LEN + IPV6_HDR_LEN; // 54
    write_u16_be(buf, udp_off, DHCPV6_CLIENT_PORT);
    write_u16_be(buf, udp_off + 2, DHCPV6_SERVER_PORT);
    write_u16_be(buf, udp_off + 4, udp_len as u16);
    write_u16_be(buf, udp_off + 6, 0);

    let mut pos = udp_off + UDP_HDR_LEN; // 62
    buf[pos] = msg_type;
    buf[pos + 1] = xid[0];
    buf[pos + 2] = xid[1];
    buf[pos + 3] = xid[2];
    pos += 4;

    // Option 1: CLIENTID (DUID-LL)
    write_u16_be(buf, pos, DHCPV6_OPT_CLIENTID);
    write_u16_be(buf, pos + 2, DHCPV6_DUID_LL_LEN as u16);
    write_duid_ll(buf, pos + 4, my_mac);
    pos += 4 + DHCPV6_DUID_LL_LEN;

    // Option 8: ELAPSED_TIME (mandatory in RFC 8415)
    write_u16_be(buf, pos, DHCPV6_OPT_ELAPSED_TIME);
    write_u16_be(buf, pos + 2, 2);
    write_u16_be(buf, pos + 4, 0);
    pos += 6;

    // Option 2: SERVERID (REQUEST / RENEW only)
    if include_sid {
        write_u16_be(buf, pos, DHCPV6_OPT_SERVERID);
        write_u16_be(buf, pos + 2, sid_len as u16);
        let mut i: usize = 0;
        while i < 64
            invariant
                0 <= i <= 64,
                sid_len == server_duid@.len(),
                sid_len <= 64,
                pos == 86,
                pos + 4 + sid_len <= buf@.len(),
                buf@.len() == old(buf)@.len(),
            decreases 64 - i,
        {
            if i < sid_len {
                buf[pos + 4 + i] = ct_barrier_u8(server_duid[i]);
            }
            i += 1;
        }
        pos += 4 + sid_len;
    }

    // Option 3: IA_NA
    write_u16_be(buf, pos, DHCPV6_OPT_IA_NA);
    write_u16_be(buf, pos + 2, ia_na_data_len as u16);
    write_u32_be(buf, pos + 4, DHCPV6_IAID);
    write_u32_be(buf, pos + 8, 0); // T1
    write_u32_be(buf, pos + 12, 0); // T2
    pos += 16;

    if let Some(addr) = req_addr {
        write_u16_be(buf, pos, DHCPV6_OPT_IAADDR);
        write_u16_be(buf, pos + 2, 24);
        write_ipv6_addr(buf, pos + 4, addr);
        write_u32_be(buf, pos + 20, 0); // preferred lifetime
        write_u32_be(buf, pos + 24, 0); // valid lifetime
        pos += 28;
    }

    let csum = udp_ipv6_checksum(my_ll, &IPV6_ALL_DHCP_RELAY_LL, &buf[udp_off..total_len]);
    write_u16_be(buf, udp_off + 6, csum);
    let _ = pos;
    Some(total_len)
}

} // verus!
