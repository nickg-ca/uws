use uws_tls::aead::ct_barrier_u8;
use vstd::prelude::*;

use crate::wire::*;

verus! {

// ---------------------------------------------------------------------------
// Ethernet II
// ---------------------------------------------------------------------------

pub open spec fn eth_valid(b: Seq<u8>) -> bool {
    b.len() >= ETH_HDR_LEN
}

pub struct EthFrame<'a> {
    pub dst_mac: [u8; 6],
    pub src_mac: [u8; 6],
    pub ethertype: u16,
    pub payload: &'a [u8],
}

impl<'a> EthFrame<'a> {
    pub fn parse(frame: &'a [u8]) -> (r: Option<EthFrame<'a>>)
        ensures
            r is Some <==> eth_valid(frame@),
            r matches Some(f) ==> {
                &&& f.dst_mac@ =~= frame@.subrange(0, 6)
                &&& f.src_mac@ =~= frame@.subrange(6, 12)
                &&& f.ethertype == spec_u16_be(frame@, 12)
                &&& f.payload@ == frame@.subrange(14, frame@.len() as int)
            },
    {
        if frame.len() < ETH_HDR_LEN {
            return None;
        }
        let dst_mac = read_mac(frame, 0);
        let src_mac = read_mac(frame, 6);
        let ethertype = read_u16_be(frame, 12);
        let payload = &frame[ETH_HDR_LEN..frame.len()];
        Some(EthFrame { dst_mac, src_mac, ethertype, payload })
    }
}

pub fn write_eth_header(buf: &mut [u8], dst_mac: &[u8; 6], src_mac: &[u8; 6], ethertype: u16)
    requires
        old(buf)@.len() >= ETH_HDR_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        final(buf)@.subrange(0, 6) =~= dst_mac@,
        final(buf)@.subrange(6, 12) =~= src_mac@,
        spec_u16_be(final(buf)@, 12) == ethertype,
        forall|k: int| 14 <= k < final(buf)@.len() ==> final(buf)@[k] == old(buf)@[k],
{
    write_mac(buf, 0, dst_mac);
    write_mac(buf, 6, src_mac);
    write_u16_be(buf, 12, ethertype);
}

// ---------------------------------------------------------------------------
// ARP (IPv4 over Ethernet)
// ---------------------------------------------------------------------------

pub open spec fn arp_valid(b: Seq<u8>) -> bool {
    &&& b.len() >= ARP_PKT_LEN
    &&& spec_u16_be(b, 0) == ARP_HTYPE_ETHERNET
    &&& spec_u16_be(b, 2) == ETHERTYPE_IPV4
    &&& b[4] == 6u8
    &&& b[5] == 4u8
    &&& (spec_u16_be(b, 6) == ARP_OP_REQUEST || spec_u16_be(b, 6) == ARP_OP_REPLY)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ArpPacket {
    pub oper: u16,
    pub sha: [u8; 6],
    pub spa: [u8; 4],
    pub tha: [u8; 6],
    pub tpa: [u8; 4],
}

impl ArpPacket {
    pub fn parse(b: &[u8]) -> (r: Option<ArpPacket>)
        ensures
            r is Some <==> arp_valid(b@),
            r matches Some(p) ==> {
                &&& p.oper == spec_u16_be(b@, 6)
                &&& p.sha@ =~= b@.subrange(8, 14)
                &&& p.spa@ =~= b@.subrange(14, 18)
                &&& p.tha@ =~= b@.subrange(18, 24)
                &&& p.tpa@ =~= b@.subrange(24, 28)
            },
    {
        if b.len() < ARP_PKT_LEN {
            return None;
        }
        let htype = read_u16_be(b, 0);
        let ptype = read_u16_be(b, 2);
        if htype != ARP_HTYPE_ETHERNET || ptype != ETHERTYPE_IPV4 || b[4] != 6 || b[5] != 4 {
            return None;
        }
        let oper = read_u16_be(b, 6);
        if oper != ARP_OP_REQUEST && oper != ARP_OP_REPLY {
            return None;
        }
        let sha = [b[8], b[9], b[10], b[11], b[12], b[13]];
        let tha = [b[18], b[19], b[20], b[21], b[22], b[23]];
        assert(sha@ =~= b@.subrange(8, 14));
        assert(tha@ =~= b@.subrange(18, 24));
        Some(ArpPacket {
            oper,
            sha,
            spa: read_ipv4_addr(b, 14),
            tha,
            tpa: read_ipv4_addr(b, 24),
        })
    }
}

/// Write a complete 42-byte Ethernet + ARP frame into `buf`.
#[inline(always)]
pub fn write_arp_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    oper: u16,
    sha: &[u8; 6],
    spa: &[u8; 4],
    tha: &[u8; 6],
    tpa: &[u8; 4],
) -> (n: usize)
    requires
        old(buf)@.len() >= ARP_FRAME_LEN,
        oper == ARP_OP_REQUEST || oper == ARP_OP_REPLY,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n == ARP_FRAME_LEN,
        eth_valid(final(buf)@.subrange(0, ARP_FRAME_LEN as int)),
        spec_u16_be(final(buf)@, 12) == ETHERTYPE_ARP,
        arp_valid(final(buf)@.subrange(ETH_HDR_LEN as int, ARP_FRAME_LEN as int)),
{
    let mut frame = [0u8; ARP_FRAME_LEN];
    write_eth_header(&mut frame, dst_mac, src_mac, ETHERTYPE_ARP);
    write_u16_be(&mut frame, 14, ARP_HTYPE_ETHERNET);
    write_u16_be(&mut frame, 16, ETHERTYPE_IPV4);
    frame[18] = 6;
    frame[19] = 4;
    write_u16_be(&mut frame, 20, oper);
    write_mac(&mut frame, 22, sha);
    write_ipv4_addr(&mut frame, 28, spa);
    write_mac(&mut frame, 32, tha);
    write_ipv4_addr(&mut frame, 38, tpa);
    let mut i: usize = 0;
    while i < ARP_FRAME_LEN
        invariant
            0 <= i <= ARP_FRAME_LEN,
            buf@.len() == old(buf)@.len(),
            buf@.len() >= ARP_FRAME_LEN,
            forall|k: int| 0 <= k < i ==> buf@[k] == frame@[k],
        decreases ARP_FRAME_LEN - i,
    {
        buf[i] = frame[i];
        i += 1;
    }
    let ghost arp_slice = buf@.subrange(ETH_HDR_LEN as int, ARP_FRAME_LEN as int);
    assert(arp_slice[0] == frame@[14] && arp_slice[1] == frame@[15]);
    assert(arp_slice[2] == frame@[16] && arp_slice[3] == frame@[17]);
    assert(arp_slice[4] == frame@[18] && arp_slice[5] == frame@[19]);
    assert(arp_slice[6] == frame@[20] && arp_slice[7] == frame@[21]);
    assert(buf@[12] == frame@[12] && buf@[13] == frame@[13]);
    ARP_FRAME_LEN
}

// ---------------------------------------------------------------------------
// IPv4
// ---------------------------------------------------------------------------

pub open spec fn ipv4_shape_valid(b: Seq<u8>) -> bool {
    &&& b.len() >= IPV4_HDR_LEN
    &&& b.len() <= 0xffff
    &&& (b[0] >> 4u8) == 4u8
    &&& (b[0] & 0x0fu8) >= 5u8
    &&& (((b[0] & 0x0fu8) as int) * 4) <= (spec_u16_be(b, 2) as int)
    &&& (spec_u16_be(b, 2) as int) <= b.len()
    &&& (spec_u16_be(b, 6) & 0x3fffu16) == 0u16
}

pub struct Ipv4Packet<'a> {
    pub proto: u8,
    pub src: [u8; 4],
    pub dst: [u8; 4],
    pub payload: &'a [u8],
}

impl<'a> Ipv4Packet<'a> {
    pub fn parse(b: &'a [u8]) -> (r: Option<Ipv4Packet<'a>>)
        ensures
            r is Some ==> ipv4_shape_valid(b@),
            r matches Some(p) ==> {
                &&& p.proto == b@[9]
                &&& p.src@ =~= b@.subrange(12, 16)
                &&& p.dst@ =~= b@.subrange(16, 20)
                &&& p.payload@.len() <= b@.len() - IPV4_HDR_LEN
            },
    {
        if b.len() < IPV4_HDR_LEN || b.len() > 0xffff {
            return None;
        }
        let b0: u8 = b[0];
        let ver = b0 >> 4u8;
        let ihl = b0 & 0x0fu8;
        if ver != 4 || ihl < 5 {
            return None;
        }
        assert(ihl <= 15u8) by (bit_vector)
            requires
                ihl == (b0 & 0x0fu8),
        ;
        let hdr_len = (ihl as usize) * 4;
        let total_len = read_u16_be(b, 2) as usize;
        if hdr_len > total_len || total_len > b.len() {
            return None;
        }
        let frag = read_u16_be(b, 6);
        if (frag & 0x3fffu16) != 0 {
            return None;
        }
        let hdr = &b[0..hdr_len];
        if internet_checksum(hdr) != 0 {
            return None;
        }
        let proto = b[9];
        let src = read_ipv4_addr(b, 12);
        let dst = read_ipv4_addr(b, 16);
        let payload = &b[hdr_len..total_len];
        Some(Ipv4Packet { proto, src, dst, payload })
    }
}

/// Write a 20-byte IPv4 header at `buf[off..off + 20]` and compute its checksum.
pub fn write_ipv4_header(
    buf: &mut [u8],
    off: usize,
    proto: u8,
    src: &[u8; 4],
    dst: &[u8; 4],
    ident: u16,
    payload_len: usize,
)
    requires
        off + IPV4_HDR_LEN <= old(buf)@.len(),
        IPV4_HDR_LEN + payload_len <= 0xffff,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < final(buf)@.len() && (k < off || k >= off + IPV4_HDR_LEN) ==> final(buf)@[k] == old(buf)@[k],
{
    let total_len = (IPV4_HDR_LEN + payload_len) as u16;
    buf[off] = 0x45; // Version 4, IHL 5
    buf[off + 1] = 0x00; // DSCP / ECN
    write_u16_be(buf, off + 2, total_len);
    write_u16_be(buf, off + 4, ident);
    write_u16_be(buf, off + 6, 0x4000); // Don't Fragment
    buf[off + 8] = 64; // TTL
    buf[off + 9] = proto;
    write_u16_be(buf, off + 10, 0); // Checksum placeholder
    write_ipv4_addr(buf, off + 12, src);
    write_ipv4_addr(buf, off + 16, dst);
    let csum = internet_checksum(&buf[off..off + IPV4_HDR_LEN]);
    write_u16_be(buf, off + 10, csum);
}

// ---------------------------------------------------------------------------
// ICMPv4 (Echo Request / Echo Reply)
// ---------------------------------------------------------------------------

pub struct IcmpEcho<'a> {
    pub id: u16,
    pub seq: u16,
    pub data: &'a [u8],
}

impl<'a> IcmpEcho<'a> {
    pub fn parse_request(b: &'a [u8]) -> (r: Option<IcmpEcho<'a>>)
        ensures
            r matches Some(e) ==> {
                &&& b@.len() >= ICMP_HDR_LEN
                &&& b@[0] == ICMP_TYPE_ECHO_REQUEST
                &&& b@[1] == 0
                &&& e.id == spec_u16_be(b@, 4)
                &&& e.seq == spec_u16_be(b@, 6)
                &&& e.data@ == b@.subrange(8, b@.len() as int)
            },
    {
        if b.len() < ICMP_HDR_LEN || b.len() > 0xffff {
            return None;
        }
        if b[0] != ICMP_TYPE_ECHO_REQUEST || b[1] != 0 {
            return None;
        }
        if internet_checksum(b) != 0 {
            return None;
        }
        Some(IcmpEcho {
            id: read_u16_be(b, 4),
            seq: read_u16_be(b, 6),
            data: &b[ICMP_HDR_LEN..b.len()],
        })
    }
}

/// Public-only ARP reply builder (`#[inline(never)]` module boundary).
#[inline(never)]
/// @ct_contract(id = NetWriteArpReply, public_only, tx_modes(tx, sink_pub_secret), dae_len(tx = 1514, rx = 42..=2048), exit_pub(tx, 0..42))
pub fn write_arp_reply_into(
    tx: &mut [u8],
    rx: &[u8],
    my_mac: &[u8; 6],
    my_ip: &[u8; 4],
)
    requires
        old(tx)@.len() >= ARP_FRAME_LEN,
        rx@.len() >= ARP_FRAME_LEN,
    ensures
        final(tx)@.len() == old(tx)@.len(),
{
    let reply_dst = [rx[6], rx[7], rx[8], rx[9], rx[10], rx[11]];
    let reply_sha = [rx[22], rx[23], rx[24], rx[25], rx[26], rx[27]];
    let reply_spa = [rx[28], rx[29], rx[30], rx[31]];
    let _ = write_arp_frame(
        tx,
        &reply_dst,
        my_mac,
        ARP_OP_REPLY,
        my_mac,
        my_ip,
        &reply_sha,
        &reply_spa,
    );
}

/// Build an Ethernet + IPv4 + ICMPv4 Echo Reply frame into `buf`.
pub fn write_icmp_echo_reply_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    echo: &IcmpEcho<'_>,
) -> (r: Option<usize>)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r matches Some(n) ==> n == ETH_HDR_LEN + IPV4_HDR_LEN + ICMP_HDR_LEN + echo.data@.len() && n <= final(buf)@.len(),
{
    if echo.data.len() > 1472 {
        return None;
    }
    let icmp_len = ICMP_HDR_LEN + echo.data.len();
    let total_len = ETH_HDR_LEN + IPV4_HDR_LEN + icmp_len;
    if buf.len() < total_len {
        return None;
    }
    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV4);
    write_ipv4_header(buf, ETH_HDR_LEN, IPV4_PROTO_ICMP, src_ip, dst_ip, ip_id, icmp_len);
    let icmp_hdr: [u8; 8] = [
        ICMP_TYPE_ECHO_REPLY,
        0,
        0,
        0,
        ((echo.id >> 8) & 0xff) as u8,
        (echo.id & 0xff) as u8,
        ((echo.seq >> 8) & 0xff) as u8,
        (echo.seq & 0xff) as u8,
    ];
    let sum0 = checksum_accumulate(&icmp_hdr, 0);
    let csum = fold_checksum(checksum_accumulate(echo.data, sum0));
    let icmp_off = ETH_HDR_LEN + IPV4_HDR_LEN;
    buf[icmp_off] = ICMP_TYPE_ECHO_REPLY;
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
        // CT-workaround: prevents write_icmp_echo_reply_frame from lowering to memcpy without symbolic PubMemRange merge.
        buf[data_off + i] = ct_barrier_u8(echo.data[i]);
        i += 1;
    }
    Some(total_len)
}


/// Build an Ethernet + IPv4 + ICMPv4 Echo Request frame into `buf`.
pub fn write_icmp_echo_request_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    ident: u16,
    seq: u16,
    payload: &[u8],
) -> (r: Option<usize>)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r matches Some(n) ==> n == ETH_HDR_LEN + IPV4_HDR_LEN + ICMP_HDR_LEN + payload@.len() && n <= final(buf)@.len(),
{
    if payload.len() > 1472 {
        return None;
    }
    let icmp_len = ICMP_HDR_LEN + payload.len();
    let total_len = ETH_HDR_LEN + IPV4_HDR_LEN + icmp_len;
    if buf.len() < total_len {
        return None;
    }
    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV4);
    write_ipv4_header(buf, ETH_HDR_LEN, IPV4_PROTO_ICMP, src_ip, dst_ip, ip_id, icmp_len);
    let icmp_off = ETH_HDR_LEN + IPV4_HDR_LEN;
    buf[icmp_off] = ICMP_TYPE_ECHO_REQUEST;
    buf[icmp_off + 1] = 0;
    write_u16_be(buf, icmp_off + 2, 0);
    write_u16_be(buf, icmp_off + 4, ident);
    write_u16_be(buf, icmp_off + 6, seq);
    let data_off = icmp_off + ICMP_HDR_LEN;
    let dlen = payload.len();
    let mut i: usize = 0;
    while i < dlen
        invariant
            dlen == payload@.len(),
            data_off + dlen == total_len,
            total_len <= buf@.len(),
            buf@.len() == old(buf)@.len(),
            i <= dlen,
        decreases dlen - i,
    {
        buf[data_off + i] = payload[i];
        i += 1;
    }
    let csum = internet_checksum(&buf[icmp_off..total_len]);
    write_u16_be(buf, icmp_off + 2, csum);
    Some(total_len)
}

} // verus!
