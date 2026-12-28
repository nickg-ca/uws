use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

pub const ETH_HDR_LEN: usize = 14;
pub const ETHERTYPE_IPV4: u16 = 0x0800;
pub const ETHERTYPE_ARP: u16 = 0x0806;
pub const ETHERTYPE_IPV6: u16 = 0x86dd;

pub const IPV6_HDR_LEN: usize = 40;
pub const IPV6_PROTO_ICMPV6: u8 = 58;

pub const ICMPV6_TYPE_ECHO_REQUEST: u8 = 128;
pub const ICMPV6_TYPE_ECHO_REPLY: u8 = 129;
pub const ICMPV6_TYPE_RS: u8 = 133;
pub const ICMPV6_TYPE_RA: u8 = 134;
pub const ICMPV6_TYPE_NS: u8 = 135;
pub const ICMPV6_TYPE_NA: u8 = 136;

pub const NDP_OPT_SLLA: u8 = 1;
pub const NDP_OPT_TLLA: u8 = 2;

pub const DHCPV6_CLIENT_PORT: u16 = 546;
pub const DHCPV6_SERVER_PORT: u16 = 547;
pub const DHCPV6_SOLICIT: u8 = 1;
pub const DHCPV6_ADVERTISE: u8 = 2;
pub const DHCPV6_REQUEST: u8 = 3;
pub const DHCPV6_RENEW: u8 = 5;
pub const DHCPV6_REBIND: u8 = 6;
pub const DHCPV6_REPLY: u8 = 7;

pub const DHCPV6_OPT_CLIENTID: u16 = 1;
pub const DHCPV6_OPT_SERVERID: u16 = 2;
pub const DHCPV6_OPT_IA_NA: u16 = 3;
pub const DHCPV6_OPT_IAADDR: u16 = 5;
pub const DHCPV6_OPT_ELAPSED_TIME: u16 = 8;
pub const DHCPV6_OPT_STATUS_CODE: u16 = 13;

pub const ARP_PKT_LEN: usize = 28;
pub const ARP_FRAME_LEN: usize = 42; // 14 + 28
pub const ARP_HTYPE_ETHERNET: u16 = 1;
pub const ARP_OP_REQUEST: u16 = 1;
pub const ARP_OP_REPLY: u16 = 2;

pub const IPV4_HDR_LEN: usize = 20;
pub const IPV4_PROTO_ICMP: u8 = 1;
pub const IPV4_PROTO_TCP: u8 = 6;
pub const IPV4_PROTO_UDP: u8 = 17;

pub const ICMP_HDR_LEN: usize = 8;
pub const ICMP_TYPE_ECHO_REPLY: u8 = 0;
pub const ICMP_TYPE_ECHO_REQUEST: u8 = 8;

pub const UDP_HDR_LEN: usize = 8;

pub const TCP_MIN_HDR_LEN: usize = 20;
pub const TCP_MSS: usize = 1220;
pub const TCP_MSS_V4: usize = 1420;
pub const HTTP_PORT: u16 = 80;
pub const HTTPS_PORT: u16 = 443;

pub const TCP_FIN: u8 = 0x01;
pub const TCP_SYN: u8 = 0x02;
pub const TCP_RST: u8 = 0x04;
pub const TCP_PSH: u8 = 0x08;
pub const TCP_ACK: u8 = 0x10;

pub const TCP_CLOSED: u8 = 0;
pub const TCP_SYN_RCVD: u8 = 1;
pub const TCP_ESTABLISHED: u8 = 2;
pub const TCP_FIN_WAIT_1: u8 = 3;
pub const TCP_FIN_WAIT_2: u8 = 4;
pub const TCP_LAST_ACK: u8 = 5;

pub const DHCP_SERVER_PORT: u16 = 67;
pub const DHCP_CLIENT_PORT: u16 = 68;
pub const DHCP_MIN_LEN: usize = 240; // 236-byte BOOTP + 4-byte magic cookie
pub const DHCP_MAGIC_COOKIE: u32 = 0x6382_5363;
pub const DHCP_DISCOVER: u8 = 1;
pub const DHCP_OFFER: u8 = 2;
pub const DHCP_REQUEST: u8 = 3;
pub const DHCP_ACK: u8 = 5;

// ---------------------------------------------------------------------------
// Big-endian integer specifications & helpers
// ---------------------------------------------------------------------------

pub open spec fn spec_u16_be(b: Seq<u8>, off: int) -> u16 {
    (((b[off] as u16) << 8u16) | (b[off + 1] as u16))
}

pub open spec fn spec_u32_be(b: Seq<u8>, off: int) -> u32 {
    (((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32))
}

pub proof fn lemma_u16_be_roundtrip(v: u16)
    ensures
        ((((v >> 8u16) as u8) as u16) << 8u16) | ((v & 0xffu16) as u8 as u16) == v,
{
    assert(((((v >> 8u16) as u8) as u16) << 8u16) | ((v & 0xffu16) as u8 as u16) == v) by (bit_vector);
}

pub proof fn lemma_u32_be_roundtrip(v: u32)
    ensures
        ((((v >> 24u32) as u8) as u32) << 24u32)
            | ((((v >> 16u32) as u8) as u32) << 16u32)
            | ((((v >> 8u32) as u8) as u32) << 8u32)
            | ((v & 0xffu32) as u8 as u32) == v,
{
    assert(((((v >> 24u32) as u8) as u32) << 24u32)
        | ((((v >> 16u32) as u8) as u32) << 16u32)
        | ((((v >> 8u32) as u8) as u32) << 8u32)
        | ((v & 0xffu32) as u8 as u32) == v) by (bit_vector);
}

pub fn read_u16_be(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        r == spec_u16_be(b@, off as int),
{
    ((b[off] as u16) << 8u16) | (b[off + 1] as u16)
}

pub fn read_u32_be(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        r == spec_u32_be(b@, off as int),
{
    ((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)
}

pub fn write_u16_be(buf: &mut [u8], off: usize, v: u16)
    requires
        off + 2 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        spec_u16_be(final(buf)@, off as int) == v,
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + 2) ==> final(buf)@[k] == old(buf)@[k],
{
    proof {
        lemma_u16_be_roundtrip(v);
    }
    buf[off] = (v >> 8u16) as u8;
    buf[off + 1] = (v & 0xffu16) as u8;
}

pub fn write_u32_be(buf: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        spec_u32_be(final(buf)@, off as int) == v,
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + 4) ==> final(buf)@[k] == old(buf)@[k],
{
    proof {
        lemma_u32_be_roundtrip(v);
    }
    buf[off] = (v >> 24u32) as u8;
    buf[off + 1] = (v >> 16u32) as u8;
    buf[off + 2] = (v >> 8u32) as u8;
    buf[off + 3] = (v & 0xffu32) as u8;
}

#[inline(always)]
pub fn read_mac(b: &[u8], off: usize) -> (m: [u8; 6])
    requires
        off + 6 <= b@.len(),
    ensures
        m@ =~= b@.subrange(off as int, off as int + 6),
{
    let m = [b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5]];
    assert(m@ =~= b@.subrange(off as int, off as int + 6));
    m
}

pub fn read_ipv4_addr(b: &[u8], off: usize) -> (ip: [u8; 4])
    requires
        off + 4 <= b@.len(),
    ensures
        ip@ =~= b@.subrange(off as int, off as int + 4),
{
    let ip = [b[off], b[off + 1], b[off + 2], b[off + 3]];
    assert(ip@ =~= b@.subrange(off as int, off as int + 4));
    ip
}

pub fn write_mac(buf: &mut [u8], off: usize, mac: &[u8; 6])
    requires
        off + 6 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        final(buf)@.subrange(off as int, off as int + 6) =~= mac@,
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + 6) ==> final(buf)@[k] == old(buf)@[k],
{
    buf[off] = mac[0];
    buf[off + 1] = mac[1];
    buf[off + 2] = mac[2];
    buf[off + 3] = mac[3];
    buf[off + 4] = mac[4];
    buf[off + 5] = mac[5];
}

pub fn write_ipv4_addr(buf: &mut [u8], off: usize, ip: &[u8; 4])
    requires
        off + 4 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        final(buf)@.subrange(off as int, off as int + 4) =~= ip@,
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + 4) ==> final(buf)@[k] == old(buf)@[k],
{
    buf[off] = ip[0];
    buf[off + 1] = ip[1];
    buf[off + 2] = ip[2];
    buf[off + 3] = ip[3];
}

#[inline(always)]
pub fn read_ipv6_addr(b: &[u8], off: usize) -> (ip: [u8; 16])
    requires
        off + 16 <= b@.len(),
    ensures
        ip@ =~= b@.subrange(off as int, off as int + 16),
{
    let ip = [
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
        b[off + 8],
        b[off + 9],
        b[off + 10],
        b[off + 11],
        b[off + 12],
        b[off + 13],
        b[off + 14],
        b[off + 15],
    ];
    assert(ip@ =~= b@.subrange(off as int, off as int + 16));
    ip
}

#[inline(always)]
pub fn write_ipv6_addr(buf: &mut [u8], off: usize, ip: &[u8; 16])
    requires
        off + 16 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        final(buf)@.subrange(off as int, off as int + 16) =~= ip@,
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + 16) ==> final(buf)@[k] == old(buf)@[k],
{
    buf[off] = ip[0];
    buf[off + 1] = ip[1];
    buf[off + 2] = ip[2];
    buf[off + 3] = ip[3];
    buf[off + 4] = ip[4];
    buf[off + 5] = ip[5];
    buf[off + 6] = ip[6];
    buf[off + 7] = ip[7];
    buf[off + 8] = ip[8];
    buf[off + 9] = ip[9];
    buf[off + 10] = ip[10];
    buf[off + 11] = ip[11];
    buf[off + 12] = ip[12];
    buf[off + 13] = ip[13];
    buf[off + 14] = ip[14];
    buf[off + 15] = ip[15];
}

// ---------------------------------------------------------------------------
// RFC 1071 Internet Checksum
// ---------------------------------------------------------------------------

/// Specification of folding a 32-bit one's-complement accumulator into 16 bits (un-inverted).
pub open spec fn spec_fold_checksum_uninverted(sum: u32) -> u16 {
    let s1: u32 = ((sum & 0xffffu32) + (sum >> 16u32)) as u32;
    (((s1 & 0xffffu32) + (s1 >> 16u32)) as u16)
}

/// Fold a 32-bit one's-complement accumulator into 16 bits without inverting.
pub fn fold_checksum_uninverted(sum: u32) -> (r: u16)
    ensures
        r == spec_fold_checksum_uninverted(sum),
{
    let lo1 = sum & 0xffffu32;
    let hi1 = sum >> 16u32;
    assert(lo1 <= 0xffffu32 && hi1 <= 0xffffu32) by (bit_vector)
        requires
            lo1 == (sum & 0xffffu32),
            hi1 == (sum >> 16u32),
    ;
    let s1 = lo1 + hi1;
    let lo2 = s1 & 0xffffu32;
    let hi2 = s1 >> 16u32;
    assert(lo2 + hi2 <= 0xffffu32) by (bit_vector)
        requires
            s1 <= 0x1_fffeu32,
            lo2 == (s1 & 0xffffu32),
            hi2 == (s1 >> 16u32),
    ;
    let s2 = lo2 + hi2;
    s2 as u16
}

/// Fold a 32-bit one's-complement accumulator into 16 bits and complement.
pub fn fold_checksum(sum: u32) -> (r: u16)
    ensures
        r == !spec_fold_checksum_uninverted(sum),
{
    !fold_checksum_uninverted(sum)
}

/// Recursive specification of summing the first `k` 16-bit big-endian words of `b`.
pub open spec fn spec_sum_be16_pairs(b: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        spec_sum_be16_pairs(b, k - 1) + (spec_u16_be(b, (k - 1) * 2) as int)
    }
}

/// Add one big-endian `(b0, b1)` byte pair into `sum` (`#[inline(never)]` keeps
/// LLVM from unrolling `checksum_accumulate`'s pair loop).
#[inline(never)]
fn checksum_pair_step(b0: u8, b1: u8, sum: u32) -> (r: u32)
    requires
        sum <= 0xffff_0000u32,
    ensures
        r == sum + ((((b0 as u16) << 8u16) | (b1 as u16)) as u32),
{
    sum + ((((b0 as u16) << 8u16) | (b1 as u16)) as u32)
}

/// Add the 16-bit big-endian words of `data` into `acc` (`data.len() <= 65535`).
#[inline(never)]
pub fn checksum_accumulate(data: &[u8], acc: u32) -> (r: u32)
    requires
        data@.len() <= 0xffff,
        acc <= 0x3fff_ffff,
    ensures
        r <= acc + 0xffff * ((data@.len() as u32) / 2 + 1),
        r as int == (acc as int)
            + spec_sum_be16_pairs(data@, (data@.len() / 2) as int)
            + (if data@.len() % 2 == 1 {
                (((data@[data@.len() - 1] as u32) << 8u32) as int)
            } else {
                0
            }),
{
    let n = data.len();
    if n > 0xffff {
        return acc;
    }
    let mut sum: u32 = acc;
    let mut off: usize = 0;
    while off + 1 < n
        invariant
            n == data@.len(),
            n <= 0xffff,
            off <= n,
            off % 2 == 0,
            acc <= 0x3fff_ffff,
            sum <= acc + 0xffffu32 * ((off / 2) as u32),
            sum as int == (acc as int) + spec_sum_be16_pairs(data@, (off / 2) as int),
        decreases n - off,
    {
        let b0 = data[off];
        let b1 = data[off + 1];
        let next_sum = checksum_pair_step(b0, b1, sum);
        proof {
            assert((off + 2) / 2 == (off / 2) + 1);
            assert(spec_u16_be(data@, ((off / 2) as int) * 2) == (((b0 as u16) << 8u16) | (b1 as u16)));
            assert(spec_sum_be16_pairs(data@, ((off + 2) / 2) as int)
                == spec_sum_be16_pairs(data@, (off / 2) as int)
                    + ((((b0 as u16) << 8u16) | (b1 as u16)) as int));
            assert(next_sum <= acc + 0xffffu32 * (((off + 2) / 2) as u32));
        }
        sum = next_sum;
        off += 2;
    }
    if off < n {
        proof {
            assert(n % 2 == 1);
            assert(off == n - 1);
        }
        let b_last: u8 = data[off];
        let last = (b_last as u32) << 8u32;
        assert(last <= 0xff00u32) by (bit_vector)
            requires
                last == ((b_last as u32) << 8u32),
        ;
        sum += last;
    } else {
        proof {
            assert(n % 2 == 0);
            assert(off == n);
        }
    }
    sum
}

/// RFC 1071 Internet Checksum over `data` (`data.len() <= 65535`).
pub fn internet_checksum(data: &[u8]) -> (r: u16)
    requires
        data@.len() <= 0xffff,
{
    fold_checksum(checksum_accumulate(data, 0))
}


pub fn ipv4_eq(a: &[u8; 4], b: &[u8; 4]) -> (eq: bool)
    ensures
        eq == (a@ =~= b@),
{
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

pub fn ipv6_eq(a: &[u8; 16], b: &[u8; 16]) -> (eq: bool)
    ensures
        eq == (a@ =~= b@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases 16 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub fn mac_eq(a: &[u8; 6], b: &[u8; 6]) -> (eq: bool)
    ensures
        eq == (a@ =~= b@),
{
    a[0] == b[0]
        && a[1] == b[1]
        && a[2] == b[2]
        && a[3] == b[3]
        && a[4] == b[4]
        && a[5] == b[5]
}

} // verus!
