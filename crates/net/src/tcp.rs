use uws_content_format::Content;
use uws_http::{
    CachedResponse, PARSE_INCOMPLETE, parse_request_ranges,
    plan_cached_response_from_ranges_preauth_into,
};
use uws_tls::aead::zeroize_slice;
use uws_tls::sha256::sha256;
use vstd::prelude::*;

use crate::MIN_TX_BUF_LEN;
use crate::ipv6::*;
use crate::l2_l3::*;
use crate::virtio::{TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4, TX_OFFLOAD_TSO6, TxMeta};
use crate::wire::*;

verus! {

// ---------------------------------------------------------------------------
// TCP Segment Parser, Checksum, Frame Builder, and State Machine
// ---------------------------------------------------------------------------

pub const TLS_POOL_SIZE: usize = 128;
pub const MAX_TLS_CONNS: usize = TLS_POOL_SIZE;
pub const MAX_TX_FRAME_LEN: usize = 16_352;
pub const TCP_RCV_WND: u32 = 65535;
pub const TCP_ADV_WND: u16 = 65535;
/// Minimum clamped peer TCP MSS (RFC 879 / RFC 9293).
pub const TCP_MIN_MSS: usize = 536;
/// Maximum RFC 7323 TCP Window Scale shift count (`0..=14`).
pub const TCP_MAX_WSCALE: u8 = 14;
/// Sentinel `wscale4` nibble stored in a stateless SYN cookie when the client omitted WScale.
pub const SYN_COOKIE_WSCALE_NONE: u8 = 15;
/// Initial RFC 5681 congestion window for TLS connections (`1 * TLS_APP_RECORD_MAX_ENC`),
/// allowing the first full 16 KiB TLS 1.3 record to emit without partial-record splitting.
pub const TCP_INIT_CWND: u32 = 16_260;
/// Maximum in-flight TCP send window: exact multiple of `TLS_APP_RECORD_MAX_ENC` (`16 * 16_260`),
/// enabled via RFC 7323 Window Scaling (`peer_wscale` in `0..=14`).
pub const TCP_SEND_WND: usize = 260_160;

pub open spec fn spec_seq_add(a: u32, b: nat) -> u32 {
    (((a as nat) + b) % 0x1_0000_0000) as u32
}

proof fn lemma_seq_add_assoc(a: u32, b: nat, c: nat)
    ensures
        spec_seq_add(spec_seq_add(a, b), c) == spec_seq_add(a, b + c),
{
    let m: int = 0x1_0000_0000;
    let ab: int = (a as int) + (b as int);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(ab, c as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod((ab % m) as nat, m as nat);
}

#[inline]
pub fn seq_add(a: u32, b: u32) -> (r: u32)
    ensures
        r == spec_seq_add(a, b as nat),
{
    let sum: u64 = (a as u64) + (b as u64);
    let masked: u64 = sum & 0xffff_ffffu64;
    assert((sum & 0xffff_ffffu64) == sum % 0x1_0000_0000u64) by (bit_vector);
    masked as u32
}

pub open spec fn spec_seq_sub(a: u32, b: u32) -> u32 {
    (((a as nat) + 0x1_0000_0000 - (b as nat)) % 0x1_0000_0000) as u32
}

#[inline]
pub fn seq_sub(a: u32, b: u32) -> (r: u32)
    ensures
        r == spec_seq_sub(a, b),
{
    let diff: u64 = (a as u64) + 0x1_0000_0000u64 - (b as u64);
    let masked: u64 = diff & 0xffff_ffffu64;
    assert((diff & 0xffff_ffffu64) == diff % 0x1_0000_0000u64) by (bit_vector);
    masked as u32
}

#[inline]
pub fn seq_in_rcv_window(seq: u32, rcv_nxt: u32) -> bool {
    seq_sub(seq, rcv_nxt) < TCP_RCV_WND
}

#[inline]
pub fn is_valid_unicast_ipv4(ip: &[u8; 4]) -> bool {
    let zero_ip = [0u8, 0, 0, 0];
    let bcast_ip = [0xffu8, 0xff, 0xff, 0xff];
    !ipv4_eq(ip, &zero_ip) && !ipv4_eq(ip, &bcast_ip) && ip[0] < 224
}

/// Encode `(mss, peer_wscale_opt)` into the 6-bit stateless SYN cookie payload
/// `data6 = (wscale4 << 2) | mss2`:
/// - `wscale4` is `0..=14` (clamped per RFC 7323 §2.3) when WScale was offered, or `15` when absent.
/// - `mss2` is the floor-matched index into `[536, 1220, 1360, 1420]`.
#[inline]
pub fn encode_syn_cookie_data6(mss: u16, peer_wscale_opt: Option<u8>, is_ipv6: bool) -> (data6: u8)
    ensures
        data6 < 64u8,
{
    let eff_mss = clamp_peer_mss(mss, is_ipv6);
    let mss2: u8 = if eff_mss >= 1420 {
        3u8
    } else if eff_mss >= 1360 {
        2u8
    } else if eff_mss >= 1220 {
        1u8
    } else {
        0u8
    };
    let wscale4: u8 = match peer_wscale_opt {
        Some(ws) => {
            if ws > TCP_MAX_WSCALE {
                TCP_MAX_WSCALE
            } else {
                ws
            }
        },
        None => SYN_COOKIE_WSCALE_NONE,
    };
    let d: u8 = (wscale4 << 2u8) | mss2;
    proof {
        assert(((wscale4 << 2u8) | mss2) < 64u8) by (bit_vector)
            requires
                wscale4 <= 15u8,
                mss2 <= 3u8,
        ;
    }
    d
}

/// Decode the 6-bit stateless SYN cookie payload into `(peer_wscale, wscale_enabled, peer_mss)`.
/// When `wscale4 == 15`, returns `(0, false, peer_mss)` per RFC 7323 §2.2.
#[inline(always)]
pub fn decode_syn_cookie_data6(data6: u8, is_ipv6: bool) -> (res: (u8, bool, u16))
    ensures
        res.0 <= TCP_MAX_WSCALE,
        !res.1 ==> res.0 == 0,
        536u16 <= res.2,
        res.2 <= (if is_ipv6 { TCP_MSS as u16 } else { TCP_MSS_V4 as u16 }),
{
    let d = data6 & 0x3fu8;
    let wscale4: u8 = d >> 2u8;
    let mss2: u8 = d & 0x03u8;
    proof {
        assert((d >> 2u8) <= 15u8) by (bit_vector)
            requires
                d == (data6 & 0x3fu8),
        ;
    }
    let (peer_wscale, wscale_enabled) = if wscale4 == SYN_COOKIE_WSCALE_NONE {
        (0u8, false)
    } else {
        (wscale4, true)
    };
    let raw_mss: u16 = if mss2 == 3u8 {
        1420u16
    } else if mss2 == 2u8 {
        1360u16
    } else if mss2 == 1u8 {
        1220u16
    } else {
        536u16
    };
    let peer_mss = clamp_peer_mss(raw_mss, is_ipv6);
    (peer_wscale, wscale_enabled, peer_mss)
}

/// Compute a 32-bit authenticated `26+6`-bit SHA-256 stateless TCP SYN cookie over a
/// 53-byte preimage:
/// `secret (32) || src_ip (4) || src_port (2) || dst_ip (4) || dst_port (2) || client_isn (4) || epoch (4) || data6 (1)`.
#[inline(never)]
pub fn compute_syn_cookie(
    secret: &[u8; 32],
    src_ip: &[u8; 4],
    src_port: u16,
    dst_ip: &[u8; 4],
    dst_port: u16,
    client_isn: u32,
    epoch: u32,
    data6: u8,
) -> (cookie: u32)
    ensures
        (cookie & 0x3fu32) == ((data6 & 0x3fu8) as u32),
{
    let d6 = data6 & 0x3fu8;
    let mut preimage = [0u8; 53];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        preimage[i] = secret[i];
        i += 1;
    }
    preimage[32] = src_ip[0];
    preimage[33] = src_ip[1];
    preimage[34] = src_ip[2];
    preimage[35] = src_ip[3];
    write_u16_be(&mut preimage, 36, src_port);
    preimage[38] = dst_ip[0];
    preimage[39] = dst_ip[1];
    preimage[40] = dst_ip[2];
    preimage[41] = dst_ip[3];
    write_u16_be(&mut preimage, 42, dst_port);
    write_u32_be(&mut preimage, 44, client_isn);
    write_u32_be(&mut preimage, 48, epoch);
    preimage[52] = d6;
    let digest = sha256(&preimage);
    zeroize_slice(&mut preimage);
    let raw = read_u32_be(&digest, 0);
    let tag26 = raw >> 6u32;
    let d6_u32 = d6 as u32;
    let cookie = (tag26 << 6u32) | d6_u32;
    proof {
        assert((((raw >> 6u32) << 6u32) | (d6 as u32)) & 0x3fu32 == (d6 as u32)) by (bit_vector)
            requires
                d6 == (data6 & 0x3fu8),
        ;
    }
    cookie
}

/// Verify an authenticated `26+6`-bit stateless SHA-256 SYN cookie across the current and
/// immediately preceding 64-second epoch window (`[epoch - 1, epoch]`).
pub fn verify_syn_cookie(
    secret: &[u8; 32],
    src_ip: &[u8; 4],
    src_port: u16,
    dst_ip: &[u8; 4],
    dst_port: u16,
    client_isn: u32,
    cookie: u32,
    epoch: u32,
) -> bool {
    let data6 = (cookie & 0x3fu32) as u8;
    let c_now =
        compute_syn_cookie(secret, src_ip, src_port, dst_ip, dst_port, client_isn, epoch, data6);
    if cookie == c_now {
        return true;
    }
    let prev_epoch = seq_sub(epoch, 1);
    let c_prev = compute_syn_cookie(
        secret, src_ip, src_port, dst_ip, dst_port, client_isn, prev_epoch, data6,
    );
    cookie == c_prev
}

/// Compute a 32-bit authenticated `26+6`-bit SHA-256 stateless TCPv6 SYN cookie over a
/// 77-byte preimage:
/// `secret (32) || src_ip (16) || src_port (2) || dst_ip (16) || dst_port (2) || client_isn (4) || epoch (4) || data6 (1)`.
#[inline(never)]
pub fn compute_syn_cookie_v6(
    secret: &[u8; 32],
    src_ip: &[u8; 16],
    src_port: u16,
    dst_ip: &[u8; 16],
    dst_port: u16,
    client_isn: u32,
    epoch: u32,
    data6: u8,
) -> (cookie: u32)
    ensures
        (cookie & 0x3fu32) == ((data6 & 0x3fu8) as u32),
{
    let d6 = data6 & 0x3fu8;
    let mut preimage = [0u8; 77];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        preimage[i] = secret[i];
        i += 1;
    }
    write_ipv6_addr(&mut preimage, 32, src_ip);
    write_u16_be(&mut preimage, 48, src_port);
    write_ipv6_addr(&mut preimage, 50, dst_ip);
    write_u16_be(&mut preimage, 66, dst_port);
    write_u32_be(&mut preimage, 68, client_isn);
    write_u32_be(&mut preimage, 72, epoch);
    preimage[76] = d6;
    let digest = sha256(&preimage);
    zeroize_slice(&mut preimage);
    let raw = read_u32_be(&digest, 0);
    let tag26 = raw >> 6u32;
    let d6_u32 = d6 as u32;
    let cookie = (tag26 << 6u32) | d6_u32;
    proof {
        assert((((raw >> 6u32) << 6u32) | (d6 as u32)) & 0x3fu32 == (d6 as u32)) by (bit_vector)
            requires
                d6 == (data6 & 0x3fu8),
        ;
    }
    cookie
}

/// Verify an authenticated `26+6`-bit stateless SHA-256 IPv6 SYN cookie across `[epoch - 1, epoch]`.
pub fn verify_syn_cookie_v6(
    secret: &[u8; 32],
    src_ip: &[u8; 16],
    src_port: u16,
    dst_ip: &[u8; 16],
    dst_port: u16,
    client_isn: u32,
    cookie: u32,
    epoch: u32,
) -> bool {
    let data6 = (cookie & 0x3fu32) as u8;
    let c_now = compute_syn_cookie_v6(
        secret, src_ip, src_port, dst_ip, dst_port, client_isn, epoch, data6,
    );
    if cookie == c_now {
        return true;
    }
    let prev_epoch = seq_sub(epoch, 1);
    let c_prev = compute_syn_cookie_v6(
        secret, src_ip, src_port, dst_ip, dst_port, client_isn, prev_epoch, data6,
    );
    cookie == c_prev
}

/// Compute the un-inverted folded RFC 9293 IPv4 TCP pseudo-header sum for Virtio TX offload.
///
/// Pass `tcp_len = 0` for `VIRTIO_NET_HDR_GSO_TCPV4`, or `tcp_total_len` for `GSO_NONE`.
pub fn tcp_ipv4_pseudo_sum(src_ip: &[u8; 4], dst_ip: &[u8; 4], tcp_len: u16) -> (r: u16) {
    let s0 = (read_u16_be(src_ip, 0) as u32)
        + (read_u16_be(src_ip, 2) as u32)
        + (read_u16_be(dst_ip, 0) as u32)
        + (read_u16_be(dst_ip, 2) as u32)
        + (IPV4_PROTO_TCP as u32)
        + (tcp_len as u32);
    fold_checksum_uninverted(s0)
}

/// Compute the un-inverted folded RFC 8200 §8.1 IPv6 TCP pseudo-header sum for Virtio TX offload.
///
/// Pass `tcp_len = 0` for `VIRTIO_NET_HDR_GSO_TCPV6`, or `tcp_total_len` for `GSO_NONE`.
pub fn tcp_ipv6_pseudo_sum(src_ip: &[u8; 16], dst_ip: &[u8; 16], tcp_len: u16) -> (r: u16) {
    fold_checksum_uninverted(ipv6_pseudo_header_sum(
        src_ip,
        dst_ip,
        IPV4_PROTO_TCP,
        tcp_len as usize,
    ))
}

/// Compute the RFC 9293 TCP checksum over the IPv4 pseudo-header and `tcp_bytes`.
pub fn tcp_ipv4_checksum(src_ip: &[u8; 4], dst_ip: &[u8; 4], tcp_bytes: &[u8]) -> (r: u16)
    requires
        tcp_bytes@.len() <= 0xffff,
{
    let acc = checksum_accumulate(tcp_bytes, 0);
    let tlen = tcp_bytes.len() as u16;
    let s0 = (read_u16_be(src_ip, 0) as u32)
        + (read_u16_be(src_ip, 2) as u32)
        + (read_u16_be(dst_ip, 0) as u32)
        + (read_u16_be(dst_ip, 2) as u32)
        + (IPV4_PROTO_TCP as u32)
        + (tlen as u32);
    fold_checksum(s0 + acc)
}

/// Verify the RFC 9293 TCP checksum over the IPv4 pseudo-header and `tcp_bytes`.
pub fn tcp_ipv4_checksum_valid(src_ip: &[u8; 4], dst_ip: &[u8; 4], tcp_bytes: &[u8]) -> (ok: bool)
    requires
        tcp_bytes@.len() <= 0xffff,
{
    tcp_bytes.len() >= TCP_MIN_HDR_LEN && tcp_ipv4_checksum(src_ip, dst_ip, tcp_bytes) == 0
}

/// Compute the RFC 9293 / RFC 8200 §8.1 TCP checksum over the IPv6 pseudo-header and `tcp_bytes`.
pub fn tcp_ipv6_checksum(src_ip: &[u8; 16], dst_ip: &[u8; 16], tcp_bytes: &[u8]) -> (r: u16)
    requires
        tcp_bytes@.len() <= 0xffff,
{
    ipv6_upper_checksum(src_ip, dst_ip, IPV4_PROTO_TCP, tcp_bytes)
}

/// Verify the RFC 9293 / RFC 8200 §8.1 TCP checksum over the IPv6 pseudo-header and `tcp_bytes`.
pub fn tcp_ipv6_checksum_valid(src_ip: &[u8; 16], dst_ip: &[u8; 16], tcp_bytes: &[u8]) -> (ok: bool)
    requires
        tcp_bytes@.len() <= 0xffff,
{
    tcp_bytes.len() >= TCP_MIN_HDR_LEN && tcp_ipv6_checksum(src_ip, dst_ip, tcp_bytes) == 0
}

pub struct TcpSegment<'a> {
    pub src_port: u16,
    pub dst_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub payload: &'a [u8],
}

impl<'a> TcpSegment<'a> {
    #[inline(always)]
    pub fn parse(b: &'a [u8]) -> (r: Option<TcpSegment<'a>>)
        ensures
            r matches Some(seg) ==> {
                &&& b@.len() >= TCP_MIN_HDR_LEN
                &&& seg.src_port == spec_u16_be(b@, 0)
                &&& seg.dst_port == spec_u16_be(b@, 2)
                &&& seg.seq == spec_u32_be(b@, 4)
                &&& seg.ack == spec_u32_be(b@, 8)
                &&& seg.flags == b@[13]
                &&& seg.window == spec_u16_be(b@, 14)
                &&& seg.payload@.len() <= b@.len() - TCP_MIN_HDR_LEN
            },
    {
        if b.len() < TCP_MIN_HDR_LEN || b.len() > 0xffff {
            return None;
        }
        let dof_byte: u8 = b[12];
        let dof_words = (dof_byte >> 4u8) as usize;
        assert(dof_words <= 15usize) by (bit_vector)
            requires
                dof_words == ((dof_byte >> 4u8) as usize),
        ;
        let hdr_len = dof_words * 4;
        if hdr_len < TCP_MIN_HDR_LEN || hdr_len > b.len() {
            return None;
        }
        Some(TcpSegment {
            src_port: read_u16_be(b, 0),
            dst_port: read_u16_be(b, 2),
            seq: read_u32_be(b, 4),
            ack: read_u32_be(b, 8),
            flags: b[13],
            window: read_u16_be(b, 14),
            payload: &b[hdr_len..b.len()],
        })
    }

    /// Parse TCP `SYN` options for MSS (kind 2, len 4) and Window Scale (kind 3, len 3).
    ///
    /// - `mss` is clamped to `536..=1420` (IPv4) or `536..=1220` (IPv6); returns `1220` when
    ///   absent or malformed.
    /// - `peer_wscale_opt` is `Some(shift.min(14))` per RFC 7323 §2.3 when a valid Window Scale
    ///   option is present, or `None` when omitted.
    pub fn parse_syn_options(b: &[u8], is_ipv6: bool) -> (res: (u16, Option<u8>))
        ensures
            536u16 <= res.0,
            res.0 <= (if is_ipv6 { TCP_MSS as u16 } else { TCP_MSS_V4 as u16 }),
            res.1 matches Some(ws) ==> ws <= TCP_MAX_WSCALE,
    {
        let mut mss: u16 = TCP_MSS as u16;
        let mut wscale_opt: Option<u8> = None;
        if b.len() < TCP_MIN_HDR_LEN + 4 {
            return (mss, None);
        }
        let dof_byte: u8 = b[12];
        let dof_words = (dof_byte >> 4u8) as usize;
        assert(dof_words <= 15usize) by (bit_vector)
            requires
                dof_words == ((dof_byte >> 4u8) as usize),
        ;
        let hdr_len = dof_words * 4;
        if hdr_len <= TCP_MIN_HDR_LEN || hdr_len > b.len() {
            return (mss, None);
        }
        let blen = b.len();
        let mut off: usize = TCP_MIN_HDR_LEN;
        let mut saw_mss = false;
        while off < hdr_len && off < blen
            invariant
                TCP_MIN_HDR_LEN <= off <= hdr_len,
                hdr_len <= b@.len(),
                blen == b@.len(),
                536u16 <= mss,
                mss <= (if is_ipv6 { TCP_MSS as u16 } else { TCP_MSS_V4 as u16 }),
                wscale_opt matches Some(ws) ==> ws <= TCP_MAX_WSCALE,
            decreases hdr_len - off,
        {
            if off >= b.len() {
                break;
            }
            let kind = b[off];
            if kind == 0 {
                break;
            }
            if kind == 1 {
                off = off + 1;
            } else {
                if off + 1 >= hdr_len || off + 1 >= blen {
                    break;
                }
                let opt_len = b[off + 1] as usize;
                if opt_len < 2 || opt_len > hdr_len - off || opt_len > blen - off {
                    break;
                }
                if kind == 2 && opt_len == 4 && !saw_mss && off + 3 < blen {
                    let raw = read_u16_be(b, off + 2);
                    mss = clamp_peer_mss(raw, is_ipv6);
                    saw_mss = true;
                } else if kind == 3 && opt_len == 3 && wscale_opt.is_none() && off + 2 < blen {
                    let raw_ws = b[off + 2];
                    let clamped_ws = if raw_ws > TCP_MAX_WSCALE {
                        TCP_MAX_WSCALE
                    } else {
                        raw_ws
                    };
                    wscale_opt = Some(clamped_ws);
                }
                off = off + opt_len;
            }
        }
        (mss, wscale_opt)
    }

    /// Parse the TCP Maximum Segment Size option (kind 2, len 4) from a raw TCP segment `b`.
    /// Clamps any parsed MSS to `536..=1420` (IPv4) or `536..=1220` (IPv6); returns `1220`
    /// when the peer omits the option or provides a malformed option list.
    pub fn parse_mss(b: &[u8], is_ipv6: bool) -> (mss: u16)
        ensures
            536u16 <= mss,
            mss <= (if is_ipv6 { TCP_MSS as u16 } else { TCP_MSS_V4 as u16 }),
    {
        Self::parse_syn_options(b, is_ipv6).0
    }
}

/// Clamp a peer-advertised TCP MSS to `[536, 1420]` (IPv4) or `[536, 1220]` (IPv6).
/// A value of `0` yields the conservative default `TCP_MSS` (`1220`).
#[inline]
pub fn clamp_peer_mss(raw_mss: u16, is_ipv6: bool) -> (mss: u16)
    ensures
        536u16 <= mss,
        mss <= (if is_ipv6 { TCP_MSS as u16 } else { TCP_MSS_V4 as u16 }),
{
    let max_mss: u16 = if is_ipv6 {
        TCP_MSS as u16
    } else {
        TCP_MSS_V4 as u16
    };
    if raw_mss == 0 {
        TCP_MSS as u16
    } else if raw_mss < 536 {
        536
    } else if raw_mss > max_mss {
        max_mss
    } else {
        raw_mss
    }
}

/// Write a complete Ethernet + IPv4 + TCP frame into `buf` with optional Virtio CSUM / TSO offload.
///
/// Supports super-frames up to `MAX_TX_FRAME_LEN` (`16,352 B`) when `buf.len() >= frame_total_len`.
/// - When `gso_size > 0`: computes the IPv4 header checksum in SW, writes the un-inverted
///   pseudo-header sum with `tcp_len = 0` when `TX_OFFLOAD_TSO4` is active (or `0` for SW GSO),
///   and records `TxMeta::tcp_offload(gso_size, 34, false, true)` in `*meta_out`.
/// - When `gso_size == 0` and `TX_OFFLOAD_CSUM` is active: writes the un-inverted pseudo-header
///   sum with `tcp_len = tcp_total_len` and records `TxMeta::tcp_offload(0, 34, false, true)`.
/// - Otherwise: computes the full SW RFC 1071 TCP checksum and records `TxMeta::plain()`.
pub fn write_tcp_ipv4_frame_ex(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    with_mss_opt: bool,
    payload: &[u8],
    gso_size: u16,
    hw_offloads: u8,
    meta_out: &mut TxMeta,
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MAX_TX_FRAME_LEN,
{
    *meta_out = TxMeta::plain();
    let opts_len: usize = if with_mss_opt { 4 } else { 0 };
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN + opts_len;
    let hdr_end: usize = ETH_HDR_LEN + IPV4_HDR_LEN + tcp_hdr_len;
    if buf.len() < hdr_end || buf.len() < MIN_TX_BUF_LEN {
        return 0;
    }
    let max_frame: usize = if buf.len() < MAX_TX_FRAME_LEN {
        buf.len()
    } else {
        MAX_TX_FRAME_LEN
    };
    if payload.len() > max_frame - hdr_end {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload.len();
    let ip_total_len: usize = IPV4_HDR_LEN + tcp_total_len;
    let frame_total_len: usize = ETH_HDR_LEN + ip_total_len;

    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV4);

    // IPv4 header at offset 14..34
    let ip_off: usize = ETH_HDR_LEN;
    buf[ip_off] = 0x45;
    buf[ip_off + 1] = 0;
    write_u16_be(buf, ip_off + 2, ip_total_len as u16);
    write_u16_be(buf, ip_off + 4, ip_id);
    write_u16_be(buf, ip_off + 6, 0x4000); // DF
    buf[ip_off + 8] = 64;
    buf[ip_off + 9] = IPV4_PROTO_TCP;
    write_u16_be(buf, ip_off + 10, 0);
    write_ipv4_addr(buf, ip_off + 12, src_ip);
    write_ipv4_addr(buf, ip_off + 16, dst_ip);
    let ip_csum = internet_checksum(&buf[ip_off..ip_off + IPV4_HDR_LEN]);
    write_u16_be(buf, ip_off + 10, ip_csum);

    // TCP header at offset 34
    let tcp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(buf, tcp_off, src_port);
    write_u16_be(buf, tcp_off + 2, dst_port);
    write_u32_be(buf, tcp_off + 4, seq);
    write_u32_be(buf, tcp_off + 8, ack);
    buf[tcp_off + 12] = if with_mss_opt { 0x60 } else { 0x50 };
    buf[tcp_off + 13] = flags;
    write_u16_be(buf, tcp_off + 14, window);
    write_u16_be(buf, tcp_off + 16, 0); // checksum placeholder
    write_u16_be(buf, tcp_off + 18, 0); // urgent pointer

    if with_mss_opt {
        buf[tcp_off + 20] = 2;
        buf[tcp_off + 21] = 4;
        write_u16_be(buf, tcp_off + 22, TCP_MSS_V4 as u16);
    }

    let plen = payload.len();
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen,
            plen == payload@.len(),
            hdr_end + plen == frame_total_len,
            frame_total_len <= max_frame,
            max_frame <= buf@.len(),
            buf@.len() == old(buf)@.len(),
        decreases plen - i,
    {
        buf[hdr_end + i] = payload[i];
        i += 1;
    }

    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum && (hw_offloads & TX_OFFLOAD_TSO4) != 0;
    if gso_size > 0 {
        let tcp_csum = if hw_tso {
            tcp_ipv4_pseudo_sum(src_ip, dst_ip, 0)
        } else {
            0u16
        };
        write_u16_be(buf, tcp_off + 16, tcp_csum);
        *meta_out = TxMeta::tcp_offload(gso_size, tcp_off as u16, false, true);
    } else if hw_csum {
        let tcp_csum = tcp_ipv4_pseudo_sum(src_ip, dst_ip, tcp_total_len as u16);
        write_u16_be(buf, tcp_off + 16, tcp_csum);
        *meta_out = TxMeta::tcp_offload(0, tcp_off as u16, false, true);
    } else {
        let tcp_csum = tcp_ipv4_checksum(src_ip, dst_ip, &buf[tcp_off..frame_total_len]);
        write_u16_be(buf, tcp_off + 16, tcp_csum);
    }
    frame_total_len
}

/// Write a complete Ethernet + IPv6 + TCP frame into `buf` with optional Virtio CSUM / TSO offload.
pub fn write_tcp_ipv6_frame_ex(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    with_mss_opt: bool,
    payload: &[u8],
    gso_size: u16,
    hw_offloads: u8,
    meta_out: &mut TxMeta,
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MAX_TX_FRAME_LEN,
{
    *meta_out = TxMeta::plain();
    let opts_len: usize = if with_mss_opt { 4 } else { 0 };
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN + opts_len;
    let hdr_end: usize = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_hdr_len;
    if buf.len() < hdr_end || buf.len() < MIN_TX_BUF_LEN {
        return 0;
    }
    let max_frame: usize = if buf.len() < MAX_TX_FRAME_LEN {
        buf.len()
    } else {
        MAX_TX_FRAME_LEN
    };
    if payload.len() > max_frame - hdr_end {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload.len();
    let frame_total_len: usize = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_total_len;

    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        buf,
        ETH_HDR_LEN,
        IPV4_PROTO_TCP,
        64,
        src_ip,
        dst_ip,
        tcp_total_len,
    );

    let tcp_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN; // 54
    write_u16_be(buf, tcp_off, src_port);
    write_u16_be(buf, tcp_off + 2, dst_port);
    write_u32_be(buf, tcp_off + 4, seq);
    write_u32_be(buf, tcp_off + 8, ack);
    buf[tcp_off + 12] = if with_mss_opt { 0x60 } else { 0x50 };
    buf[tcp_off + 13] = flags;
    write_u16_be(buf, tcp_off + 14, window);
    write_u16_be(buf, tcp_off + 16, 0);
    write_u16_be(buf, tcp_off + 18, 0);

    if with_mss_opt {
        buf[tcp_off + 20] = 2;
        buf[tcp_off + 21] = 4;
        write_u16_be(buf, tcp_off + 22, TCP_MSS as u16);
    }

    let plen = payload.len();
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen,
            plen == payload@.len(),
            hdr_end + plen == frame_total_len,
            frame_total_len <= max_frame,
            max_frame <= buf@.len(),
            buf@.len() == old(buf)@.len(),
        decreases plen - i,
    {
        buf[hdr_end + i] = payload[i];
        i += 1;
    }

    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum && (hw_offloads & TX_OFFLOAD_TSO6) != 0;
    if gso_size > 0 {
        let tcp_csum = if hw_tso {
            tcp_ipv6_pseudo_sum(src_ip, dst_ip, 0)
        } else {
            0u16
        };
        write_u16_be(buf, tcp_off + 16, tcp_csum);
        *meta_out = TxMeta::tcp_offload(gso_size, tcp_off as u16, true, true);
    } else if hw_csum {
        let tcp_csum = tcp_ipv6_pseudo_sum(src_ip, dst_ip, tcp_total_len as u16);
        write_u16_be(buf, tcp_off + 16, tcp_csum);
        *meta_out = TxMeta::tcp_offload(0, tcp_off as u16, true, true);
    } else {
        let tcp_csum = tcp_ipv6_checksum(src_ip, dst_ip, &buf[tcp_off..frame_total_len]);
        write_u16_be(buf, tcp_off + 16, tcp_csum);
    }
    frame_total_len
}

/// Write ONLY the `54 B` Ethernet + IPv4 + TCP header for a zero-copy `SG-2` scatter-gather
/// transmission where the TCP payload (`payload_len` bytes) resides in `d1` (`BuddyCtZone`).
/// Never reads payload bytes; requires `TX_OFFLOAD_CSUM` (and `TX_OFFLOAD_TSO4` when `gso_size > 0`).
#[inline(always)]
pub fn write_tcp_ipv4_hdr_sg2(
    hdr_buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    payload_len: usize,
    gso_size: u16,
    hw_offloads: u8,
    meta_out: &mut TxMeta,
) -> (n: usize)
    requires
        old(hdr_buf)@.len() >= ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN,
    ensures
        final(hdr_buf)@.len() == old(hdr_buf)@.len(),
        n == 0 || n == ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN,
{
    *meta_out = TxMeta::plain();
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN;
    let hdr_end: usize = ETH_HDR_LEN + IPV4_HDR_LEN + tcp_hdr_len;
    if hdr_buf.len() < hdr_end || payload_len == 0 || payload_len > MAX_TX_FRAME_LEN - hdr_end {
        return 0;
    }
    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum && (hw_offloads & TX_OFFLOAD_TSO4) != 0;
    if !hw_csum || (gso_size > 0 && !hw_tso) {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload_len;
    let ip_total_len: usize = IPV4_HDR_LEN + tcp_total_len;

    write_eth_header(hdr_buf, dst_mac, src_mac, ETHERTYPE_IPV4);

    let ip_off: usize = ETH_HDR_LEN;
    hdr_buf[ip_off] = 0x45;
    hdr_buf[ip_off + 1] = 0;
    write_u16_be(hdr_buf, ip_off + 2, ip_total_len as u16);
    write_u16_be(hdr_buf, ip_off + 4, ip_id);
    write_u16_be(hdr_buf, ip_off + 6, 0x4000); // DF
    hdr_buf[ip_off + 8] = 64;
    hdr_buf[ip_off + 9] = IPV4_PROTO_TCP;
    write_u16_be(hdr_buf, ip_off + 10, 0);
    write_ipv4_addr(hdr_buf, ip_off + 12, src_ip);
    write_ipv4_addr(hdr_buf, ip_off + 16, dst_ip);
    let ip_csum = internet_checksum(&hdr_buf[ip_off..ip_off + IPV4_HDR_LEN]);
    write_u16_be(hdr_buf, ip_off + 10, ip_csum);

    let tcp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(hdr_buf, tcp_off, src_port);
    write_u16_be(hdr_buf, tcp_off + 2, dst_port);
    write_u32_be(hdr_buf, tcp_off + 4, seq);
    write_u32_be(hdr_buf, tcp_off + 8, ack);
    hdr_buf[tcp_off + 12] = 0x50;
    hdr_buf[tcp_off + 13] = flags;
    write_u16_be(hdr_buf, tcp_off + 14, window);
    let tcp_csum = if gso_size > 0 {
        tcp_ipv4_pseudo_sum(src_ip, dst_ip, 0)
    } else {
        tcp_ipv4_pseudo_sum(src_ip, dst_ip, tcp_total_len as u16)
    };
    write_u16_be(hdr_buf, tcp_off + 16, tcp_csum);
    write_u16_be(hdr_buf, tcp_off + 18, 0);
    *meta_out = TxMeta::tcp_offload(gso_size, tcp_off as u16, false, true);
    hdr_end
}

/// Write ONLY the `74 B` Ethernet + IPv6 + TCP header for a zero-copy `SG-2` scatter-gather
/// transmission where the TCP payload (`payload_len` bytes) resides in `d1` (`BuddyCtZone`).
/// Never reads payload bytes; requires `TX_OFFLOAD_CSUM` (and `TX_OFFLOAD_TSO6` when `gso_size > 0`).
#[inline(always)]
pub fn write_tcp_ipv6_hdr_sg2(
    hdr_buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    payload_len: usize,
    gso_size: u16,
    hw_offloads: u8,
    meta_out: &mut TxMeta,
) -> (n: usize)
    requires
        old(hdr_buf)@.len() >= ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN,
    ensures
        final(hdr_buf)@.len() == old(hdr_buf)@.len(),
        n == 0 || n == ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN,
{
    *meta_out = TxMeta::plain();
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN;
    let hdr_end: usize = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_hdr_len;
    if hdr_buf.len() < hdr_end || payload_len == 0 || payload_len > MAX_TX_FRAME_LEN - hdr_end {
        return 0;
    }
    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum && (hw_offloads & TX_OFFLOAD_TSO6) != 0;
    if !hw_csum || (gso_size > 0 && !hw_tso) {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload_len;

    write_eth_header(hdr_buf, dst_mac, src_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        hdr_buf,
        ETH_HDR_LEN,
        IPV4_PROTO_TCP,
        64,
        src_ip,
        dst_ip,
        tcp_total_len,
    );

    let tcp_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN;
    write_u16_be(hdr_buf, tcp_off, src_port);
    write_u16_be(hdr_buf, tcp_off + 2, dst_port);
    write_u32_be(hdr_buf, tcp_off + 4, seq);
    write_u32_be(hdr_buf, tcp_off + 8, ack);
    hdr_buf[tcp_off + 12] = 0x50;
    hdr_buf[tcp_off + 13] = flags;
    write_u16_be(hdr_buf, tcp_off + 14, window);
    let tcp_csum = if gso_size > 0 {
        tcp_ipv6_pseudo_sum(src_ip, dst_ip, 0)
    } else {
        tcp_ipv6_pseudo_sum(src_ip, dst_ip, tcp_total_len as u16)
    };
    write_u16_be(hdr_buf, tcp_off + 16, tcp_csum);
    write_u16_be(hdr_buf, tcp_off + 18, 0);
    *meta_out = TxMeta::tcp_offload(gso_size, tcp_off as u16, true, true);
    hdr_end
}

/// Fill in the software RFC 9293 TCP checksum in-place on a framed Ethernet+IP+TCP packet
/// whose payload was already copied after the `54 B` (IPv4) or `74 B` (IPv6) header.
pub fn finalize_tcp_sw_csum(frame: &mut [u8], is_ipv6: bool, frame_len: usize)
    ensures
        final(frame)@.len() == old(frame)@.len(),
{
    if frame_len > frame.len() || frame_len > MAX_TX_FRAME_LEN {
        return;
    }
    if is_ipv6 {
        let tcp_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN; // 54
        if frame_len < tcp_off + TCP_MIN_HDR_LEN || frame_len - tcp_off > 0xffff {
            return;
        }
        let mut src_ip = [0u8; 16];
        let mut dst_ip = [0u8; 16];
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                frame_len <= frame@.len(),
                frame_len >= tcp_off + TCP_MIN_HDR_LEN,
                tcp_off == ETH_HDR_LEN + IPV6_HDR_LEN,
            decreases 16 - i,
        {
            src_ip[i] = frame[ETH_HDR_LEN + 8 + i];
            dst_ip[i] = frame[ETH_HDR_LEN + 24 + i];
            i += 1;
        }
        write_u16_be(frame, tcp_off + 16, 0);
        let csum = tcp_ipv6_checksum(&src_ip, &dst_ip, &frame[tcp_off..frame_len]);
        write_u16_be(frame, tcp_off + 16, csum);
    } else {
        let tcp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN; // 34
        if frame_len < tcp_off + TCP_MIN_HDR_LEN || frame_len - tcp_off > 0xffff {
            return;
        }
        let src_ip: [u8; 4] = [
            frame[ETH_HDR_LEN + 12],
            frame[ETH_HDR_LEN + 13],
            frame[ETH_HDR_LEN + 14],
            frame[ETH_HDR_LEN + 15],
        ];
        let dst_ip: [u8; 4] = [
            frame[ETH_HDR_LEN + 16],
            frame[ETH_HDR_LEN + 17],
            frame[ETH_HDR_LEN + 18],
            frame[ETH_HDR_LEN + 19],
        ];
        write_u16_be(frame, tcp_off + 16, 0);
        let csum = tcp_ipv4_checksum(&src_ip, &dst_ip, &frame[tcp_off..frame_len]);
        write_u16_be(frame, tcp_off + 16, csum);
    }
}

/// Verified software-GSO segment builder: extracts one valid Ethernet+IP+TCP segment from a
/// TCP super-frame into `dst`, updating `tot_len`/`payload_len`, `ip_id`, `seq`, `FIN`/`PSH`
/// (kept only when `is_last`), and full RFC 1071 IPv4/TCP checksums.
#[inline(never)]
/// @ct_contract(id = NetBuildGsoSegment, public_only, tx_modes(dst, sink_pub_secret), len(superframe = 0..=16352), dae_len(dst = 16352), ret = opt_usize(0..=16352))
pub fn build_gso_segment_from_superframe(
    superframe: &[u8],
    tcp_off: usize,
    is_ipv6: bool,
    seg_idx: usize,
    payload_off: usize,
    seg_payload_len: usize,
    is_last: bool,
    dst: &mut [u8],
) -> (res: Option<usize>)
    ensures
        final(dst)@.len() == old(dst)@.len(),
        res matches Some(n) ==> n <= final(dst)@.len() && n >= tcp_off + TCP_MIN_HDR_LEN,
{
    let expected_tcp_off: usize = if is_ipv6 {
        ETH_HDR_LEN + IPV6_HDR_LEN
    } else {
        ETH_HDR_LEN + IPV4_HDR_LEN
    };
    if tcp_off != expected_tcp_off {
        return None;
    }
    let t_off = expected_tcp_off;
    if superframe.len() < t_off + TCP_MIN_HDR_LEN {
        return None;
    }
    if superframe.len() > 0xffff {
        return None;
    }
    let dof_byte: u8 = if is_ipv6 {
        superframe[ETH_HDR_LEN + IPV6_HDR_LEN + 12]
    } else {
        superframe[ETH_HDR_LEN + IPV4_HDR_LEN + 12]
    };
    let dof_words = (dof_byte >> 4u8) as usize;
    assert(dof_words <= 15usize) by (bit_vector)
        requires
            dof_words == ((dof_byte >> 4u8) as usize),
    ;
    let tcp_hdr_len = dof_words * 4;
    if tcp_hdr_len < TCP_MIN_HDR_LEN || tcp_hdr_len > superframe.len() - tcp_off {
        return None;
    }
    let hdr_end = tcp_off + tcp_hdr_len;
    let total_payload = superframe.len() - hdr_end;
    if payload_off > total_payload || seg_payload_len > total_payload - payload_off {
        return None;
    }
    if hdr_end > dst.len() || seg_payload_len > dst.len() - hdr_end {
        return None;
    }
    let out_len = hdr_end + seg_payload_len;
    if out_len > 0xffff {
        return None;
    }
    let tcp_total_len = tcp_hdr_len + seg_payload_len;
    if tcp_total_len > 0xffff {
        return None;
    }

    // Copy Ethernet + IP + TCP headers.
    let mut h: usize = 0;
    while h < hdr_end
        invariant
            0 <= h <= hdr_end,
            hdr_end <= superframe@.len(),
            hdr_end <= dst@.len(),
            dst@.len() == old(dst)@.len(),
        decreases hdr_end - h,
    {
        dst[h] = superframe[h];
        h += 1;
    }

    // Copy segment payload slice.
    let src_pay_off = hdr_end + payload_off;
    let mut p: usize = 0;
    while p < seg_payload_len
        invariant
            0 <= p <= seg_payload_len,
            src_pay_off + seg_payload_len <= superframe@.len(),
            superframe@.len() <= 0xffff,
            hdr_end + seg_payload_len == out_len,
            out_len <= dst@.len(),
            dst@.len() == old(dst)@.len(),
        decreases seg_payload_len - p,
    {
        let di = hdr_end + p;
        let si = src_pay_off + p;
        if di >= dst.len() || si >= superframe.len() {
            break;
        }
        dst[di] = superframe[si];
        p += 1;
    }

    // Advance TCP sequence number and mask FIN/PSH on non-final segments.
    if is_ipv6 {
        let v6_tcp_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN;
        if out_len < v6_tcp_off + TCP_MIN_HDR_LEN || out_len > dst.len() {
            return None;
        }
        let orig_seq = read_u32_be(dst, v6_tcp_off + 4);
        let seg_seq = seq_add(orig_seq, payload_off as u32);
        write_u32_be(dst, v6_tcp_off + 4, seg_seq);
        if !is_last {
            let orig_flags = dst[v6_tcp_off + 13];
            dst[v6_tcp_off + 13] = orig_flags & !(TCP_FIN | TCP_PSH);
        }
        // Zero TCP checksum before software RFC 1071 computation.
        write_u16_be(dst, v6_tcp_off + 16, 0);
        write_u16_be(dst, ETH_HDR_LEN + 4, tcp_total_len as u16);
        let src_ip6 = read_ipv6_addr(dst, ETH_HDR_LEN + 8);
        let dst_ip6 = read_ipv6_addr(dst, ETH_HDR_LEN + 24);
        let csum = tcp_ipv6_checksum(&src_ip6, &dst_ip6, &dst[v6_tcp_off..out_len]);
        write_u16_be(dst, v6_tcp_off + 16, csum);
    } else {
        let v4_tcp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
        if out_len < v4_tcp_off + TCP_MIN_HDR_LEN || out_len > dst.len() {
            return None;
        }
        let orig_seq = read_u32_be(dst, v4_tcp_off + 4);
        let seg_seq = seq_add(orig_seq, payload_off as u32);
        write_u32_be(dst, v4_tcp_off + 4, seg_seq);
        if !is_last {
            let orig_flags = dst[v4_tcp_off + 13];
            dst[v4_tcp_off + 13] = orig_flags & !(TCP_FIN | TCP_PSH);
        }
        // Zero TCP checksum before software RFC 1071 computation.
        write_u16_be(dst, v4_tcp_off + 16, 0);
        let ip_total_len = IPV4_HDR_LEN + tcp_total_len;
        write_u16_be(dst, ETH_HDR_LEN + 2, ip_total_len as u16);
        let orig_id = read_u16_be(dst, ETH_HDR_LEN + 4);
        let seg_lo_usize: usize = seg_idx & 0xffffusize;
        proof {
            assert(seg_lo_usize <= 0xffffusize) by (bit_vector)
                requires
                    seg_lo_usize == (seg_idx & 0xffffusize),
            ;
        }
        let seg_lo: u32 = seg_lo_usize as u32;
        let sum_id: u32 = (orig_id as u32) + seg_lo;
        let masked_id: u32 = sum_id & 0xffffu32;
        proof {
            assert(masked_id <= 0xffffu32) by (bit_vector)
                requires
                    masked_id == (sum_id & 0xffffu32),
            ;
        }
        let new_id = masked_id as u16;
        write_u16_be(dst, ETH_HDR_LEN + 4, new_id);
        write_u16_be(dst, ETH_HDR_LEN + 10, 0);
        let ip_csum = internet_checksum(&dst[ETH_HDR_LEN..ETH_HDR_LEN + IPV4_HDR_LEN]);
        write_u16_be(dst, ETH_HDR_LEN + 10, ip_csum);
        let src_ip4 = read_ipv4_addr(dst, ETH_HDR_LEN + 12);
        let dst_ip4 = read_ipv4_addr(dst, ETH_HDR_LEN + 16);
        let csum = tcp_ipv4_checksum(&src_ip4, &dst_ip4, &dst[v4_tcp_off..out_len]);
        write_u16_be(dst, v4_tcp_off + 16, csum);
    }
    Some(out_len)
}

/// Write a complete Ethernet + IPv4 + TCP frame into `buf` with explicit SYN option framing:
/// - `opts_mode == 0`: no options (`20 B` TCP header)
/// - `opts_mode == 1`: 4-byte MSS option (`[2, 4, mss_hi, mss_lo]`)
/// - `opts_mode == 2`: 8-byte MSS + NOP + WScale(0) options (`[2, 4, mss_hi, mss_lo, 1, 3, 3, 0]`)
pub fn write_tcp_ipv4_frame_syn_opts(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    opts_mode: u8,
    payload: &[u8],
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
        payload@.len() <= TCP_MSS,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MIN_TX_BUF_LEN,
{
    let opts_len: usize = if opts_mode == 2 {
        8
    } else if opts_mode == 1 {
        4
    } else {
        0
    };
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN + opts_len;
    let data_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN + tcp_hdr_len;
    let max_payload: usize = MIN_TX_BUF_LEN - (ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN + 8);
    if buf.len() < MIN_TX_BUF_LEN || payload.len() > max_payload {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload.len();
    let ip_total_len: usize = IPV4_HDR_LEN + tcp_total_len;
    let frame_total_len: usize = ETH_HDR_LEN + ip_total_len;

    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV4);

    // IPv4 header at offset 14..34
    let ip_off: usize = ETH_HDR_LEN;
    buf[ip_off] = 0x45;
    buf[ip_off + 1] = 0;
    write_u16_be(buf, ip_off + 2, ip_total_len as u16);
    write_u16_be(buf, ip_off + 4, ip_id);
    write_u16_be(buf, ip_off + 6, 0x4000); // DF
    buf[ip_off + 8] = 64;
    buf[ip_off + 9] = IPV4_PROTO_TCP;
    write_u16_be(buf, ip_off + 10, 0);
    write_ipv4_addr(buf, ip_off + 12, src_ip);
    write_ipv4_addr(buf, ip_off + 16, dst_ip);
    let ip_csum = internet_checksum(&buf[ip_off..ip_off + IPV4_HDR_LEN]);
    write_u16_be(buf, ip_off + 10, ip_csum);

    // TCP header at offset 34
    let tcp_off: usize = ETH_HDR_LEN + IPV4_HDR_LEN;
    write_u16_be(buf, tcp_off, src_port);
    write_u16_be(buf, tcp_off + 2, dst_port);
    write_u32_be(buf, tcp_off + 4, seq);
    write_u32_be(buf, tcp_off + 8, ack);
    buf[tcp_off + 12] = if opts_mode == 2 {
        0x70
    } else if opts_mode == 1 {
        0x60
    } else {
        0x50
    };
    buf[tcp_off + 13] = flags;
    write_u16_be(buf, tcp_off + 14, window);
    write_u16_be(buf, tcp_off + 16, 0); // checksum placeholder
    write_u16_be(buf, tcp_off + 18, 0); // urgent pointer

    if opts_mode == 1 || opts_mode == 2 {
        buf[tcp_off + 20] = 2;
        buf[tcp_off + 21] = 4;
        write_u16_be(buf, tcp_off + 22, TCP_MSS_V4 as u16);
    }
    if opts_mode == 2 {
        buf[tcp_off + 24] = 1; // NOP
        buf[tcp_off + 25] = 3; // Window Scale kind
        buf[tcp_off + 26] = 3; // Window Scale length
        buf[tcp_off + 27] = 0; // rcv_wscale = 0
    }

    let plen = payload.len();
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen,
            plen == payload@.len(),
            plen <= TCP_MSS,
            data_off + plen == frame_total_len,
            frame_total_len <= buf@.len(),
            buf@.len() == old(buf)@.len(),
        decreases plen - i,
    {
        let di = data_off + i;
        if di >= buf.len() {
            break;
        }
        buf[di] = payload[i];
        i += 1;
    }

    let tcp_csum = tcp_ipv4_checksum(src_ip, dst_ip, &buf[tcp_off..frame_total_len]);
    write_u16_be(buf, tcp_off + 16, tcp_csum);
    frame_total_len
}

/// Write a complete Ethernet + IPv4 + TCP frame into `buf`.
/// When `with_mss_opt` is true, appends the 4-byte MSS option (`1420` bytes) to the TCP header.
pub fn write_tcp_ipv4_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 4],
    dst_ip: &[u8; 4],
    ip_id: u16,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    with_mss_opt: bool,
    payload: &[u8],
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
        payload@.len() <= TCP_MSS,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MIN_TX_BUF_LEN,
{
    write_tcp_ipv4_frame_syn_opts(
        buf,
        dst_mac,
        src_mac,
        src_ip,
        dst_ip,
        ip_id,
        src_port,
        dst_port,
        seq,
        ack,
        flags,
        window,
        if with_mss_opt { 1 } else { 0 },
        payload,
    )
}

/// Emit an RFC 9293 §3.5.2 TCP `RST` reply for an incoming segment targeting a closed
/// or unknown 4-tuple on an open port, suppressing replies to `RST`, non-unicast
/// Ethernet frames, and invalid broadcast/zero source IPs.
pub fn write_closed_rst_reply(
    tx: &mut [u8],
    frame_dst_mac: &[u8; 6],
    frame_src_mac: &[u8; 6],
    my_mac: &[u8; 6],
    my_ip: &[u8; 4],
    peer_ip: &[u8; 4],
    ip_id: u16,
    seg: &TcpSegment<'_>,
) -> (r: Option<usize>)
    requires
        old(tx)@.len() >= MIN_TX_BUF_LEN,
    ensures
        final(tx)@.len() == old(tx)@.len(),
        r matches Some(n) ==> n <= final(tx)@.len(),
{
    if (seg.flags & TCP_RST) != 0 {
        return None;
    }
    let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
    if !mac_eq(frame_dst_mac, my_mac)
        || (frame_dst_mac[0] & 1u8) != 0
        || mac_eq(frame_src_mac, &bcast_mac)
        || (frame_src_mac[0] & 1u8) != 0
        || !is_valid_unicast_ipv4(peer_ip)
    {
        return None;
    }
    let mut seq: u32 = 0;
    let mut ack: u32 = 0;
    let mut flags: u8 = TCP_RST;
    if (seg.flags & TCP_ACK) != 0 {
        seq = seg.ack;
    } else {
        let syn_inc: u32 = if (seg.flags & TCP_SYN) != 0 { 1 } else { 0 };
        let fin_inc: u32 = if (seg.flags & TCP_FIN) != 0 { 1 } else { 0 };
        let plen_u32: u32 = if seg.payload.len() <= 0xffff {
            seg.payload.len() as u32
        } else {
            0xffff
        };
        let seg_len = seq_add(plen_u32, syn_inc + fin_inc);
        ack = seq_add(seg.seq, seg_len);
        flags = TCP_RST | TCP_ACK;
    }
    let dummy_v6_src: [u8; 16] = [0u8; 16];
    let dummy_v6_dst: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let n = crate::tls_conn::TlsTcpConn::write_conn_tcp_ctrl_frame(
        tx,
        frame_src_mac,
        my_mac,
        my_ip,
        peer_ip,
        false,
        &dummy_v6_src,
        &dummy_v6_dst,
        ip_id,
        seg.dst_port,
        seg.src_port,
        seq,
        ack,
        flags,
        0,
        false,
    );
    Some(n)
}

/// Write a complete Ethernet + IPv6 + TCP frame into `buf` with explicit SYN option framing:
/// - `opts_mode == 0`: no options (`20 B` TCP header)
/// - `opts_mode == 1`: 4-byte MSS option (`[2, 4, mss_hi, mss_lo]`)
/// - `opts_mode == 2`: 8-byte MSS + NOP + WScale(0) options (`[2, 4, mss_hi, mss_lo, 1, 3, 3, 0]`)
pub fn write_tcp_ipv6_frame_syn_opts(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    opts_mode: u8,
    payload: &[u8],
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
        payload@.len() <= TCP_MSS,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MIN_TX_BUF_LEN,
{
    let opts_len: usize = if opts_mode == 2 {
        8
    } else if opts_mode == 1 {
        4
    } else {
        0
    };
    let tcp_hdr_len: usize = TCP_MIN_HDR_LEN + opts_len;
    let data_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_hdr_len;
    let max_payload: usize = MIN_TX_BUF_LEN - (ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN + 8);
    if buf.len() < MIN_TX_BUF_LEN || payload.len() > max_payload {
        return 0;
    }
    let tcp_total_len: usize = tcp_hdr_len + payload.len();
    let frame_total_len: usize = ETH_HDR_LEN + IPV6_HDR_LEN + tcp_total_len;

    write_eth_header(buf, dst_mac, src_mac, ETHERTYPE_IPV6);
    write_ipv6_header(
        buf,
        ETH_HDR_LEN,
        IPV4_PROTO_TCP,
        64,
        src_ip,
        dst_ip,
        tcp_total_len,
    );

    let tcp_off: usize = ETH_HDR_LEN + IPV6_HDR_LEN; // 54
    write_u16_be(buf, tcp_off, src_port);
    write_u16_be(buf, tcp_off + 2, dst_port);
    write_u32_be(buf, tcp_off + 4, seq);
    write_u32_be(buf, tcp_off + 8, ack);
    buf[tcp_off + 12] = if opts_mode == 2 {
        0x70
    } else if opts_mode == 1 {
        0x60
    } else {
        0x50
    };
    buf[tcp_off + 13] = flags;
    write_u16_be(buf, tcp_off + 14, window);
    write_u16_be(buf, tcp_off + 16, 0);
    write_u16_be(buf, tcp_off + 18, 0);

    if opts_mode == 1 || opts_mode == 2 {
        buf[tcp_off + 20] = 2;
        buf[tcp_off + 21] = 4;
        write_u16_be(buf, tcp_off + 22, TCP_MSS as u16);
    }
    if opts_mode == 2 {
        buf[tcp_off + 24] = 1; // NOP
        buf[tcp_off + 25] = 3; // Window Scale kind
        buf[tcp_off + 26] = 3; // Window Scale length
        buf[tcp_off + 27] = 0; // rcv_wscale = 0
    }

    let plen = payload.len();
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen,
            plen == payload@.len(),
            plen <= TCP_MSS,
            data_off + plen == frame_total_len,
            frame_total_len <= buf@.len(),
            buf@.len() == old(buf)@.len(),
        decreases plen - i,
    {
        let di = data_off + i;
        if di >= buf.len() {
            break;
        }
        buf[di] = payload[i];
        i += 1;
    }

    let tcp_csum = tcp_ipv6_checksum(src_ip, dst_ip, &buf[tcp_off..frame_total_len]);
    write_u16_be(buf, tcp_off + 16, tcp_csum);
    frame_total_len
}

/// Write a complete Ethernet + IPv6 + TCP frame into `buf`.
/// When `with_mss_opt` is true, appends the 4-byte MSS option (`1220` bytes) to the TCP header.
pub fn write_tcp_ipv6_frame(
    buf: &mut [u8],
    dst_mac: &[u8; 6],
    src_mac: &[u8; 6],
    src_ip: &[u8; 16],
    dst_ip: &[u8; 16],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    with_mss_opt: bool,
    payload: &[u8],
) -> (n: usize)
    requires
        old(buf)@.len() >= MIN_TX_BUF_LEN,
        payload@.len() <= TCP_MSS,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        n <= final(buf)@.len(),
        n <= MIN_TX_BUF_LEN,
{
    write_tcp_ipv6_frame_syn_opts(
        buf,
        dst_mac,
        src_mac,
        src_ip,
        dst_ip,
        src_port,
        dst_port,
        seq,
        ack,
        flags,
        window,
        if with_mss_opt { 1 } else { 0 },
        payload,
    )
}

/// Emit an RFC 9293 §3.5.2 TCPv6 `RST` reply for an incoming segment targeting a closed
/// or unknown 4-tuple on an open port.
pub fn write_closed_rst_reply_v6(
    tx: &mut [u8],
    frame_dst_mac: &[u8; 6],
    reply_dst_mac: &[u8; 6],
    my_mac: &[u8; 6],
    my_ip: &[u8; 16],
    peer_ip: &[u8; 16],
    seg: &TcpSegment<'_>,
) -> (r: Option<usize>)
    requires
        old(tx)@.len() >= MIN_TX_BUF_LEN,
    ensures
        final(tx)@.len() == old(tx)@.len(),
        r matches Some(n) ==> n <= final(tx)@.len(),
{
    if (seg.flags & TCP_RST) != 0 {
        return None;
    }
    if !mac_eq(frame_dst_mac, my_mac)
        || (frame_dst_mac[0] & 1u8) != 0
        || !mac_is_valid_unicast(reply_dst_mac)
        || !is_valid_unicast_ipv6(peer_ip)
    {
        return None;
    }
    let mut seq: u32 = 0;
    let mut ack: u32 = 0;
    let mut flags: u8 = TCP_RST;
    if (seg.flags & TCP_ACK) != 0 {
        seq = seg.ack;
    } else {
        let syn_inc: u32 = if (seg.flags & TCP_SYN) != 0 { 1 } else { 0 };
        let fin_inc: u32 = if (seg.flags & TCP_FIN) != 0 { 1 } else { 0 };
        let plen_u32: u32 = if seg.payload.len() <= 0xffff {
            seg.payload.len() as u32
        } else {
            0xffff
        };
        let seg_len = seq_add(plen_u32, syn_inc + fin_inc);
        ack = seq_add(seg.seq, seg_len);
        flags = TCP_RST | TCP_ACK;
    }
    let dummy_v4_src: [u8; 4] = [0u8; 4];
    let dummy_v4_dst: [u8; 4] = [0, 0, 0, 1];
    let n = crate::tls_conn::TlsTcpConn::write_conn_tcp_ctrl_frame(
        tx,
        reply_dst_mac,
        my_mac,
        &dummy_v4_src,
        &dummy_v4_dst,
        true,
        my_ip,
        peer_ip,
        0,
        seg.dst_port,
        seg.src_port,
        seq,
        ack,
        flags,
        0,
        false,
    );
    Some(n)
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TcpConn {
    pub rx_buf: [u8; 16384],
    pub rx_len: usize,
    pub cached_resp: CachedResponse,
    pub resp_len: usize,
    pub resp_sent: usize,
    pub resp_acked: usize,
    pub idle_ticks: u64,
    pub iss: u32,
    pub rcv_nxt: u32,
    pub peer_port: u16,
    pub local_port: u16,
    pub peer_wnd: u16,
    pub resp_status: u16,
    pub state: u8,
    pub peer_mac: [u8; 6],
    pub peer_ip: [u8; 4],
    pub resp_ready: bool,
    pub fin_sent: bool,
    pub fin_acked: bool,
    pub last_seg_flags: u8,
    pub peer_ip6: [u8; 16],
    pub local_ip6: [u8; 16],
    pub peer_is_ipv6: bool,
}

impl TcpConn {
    pub open spec fn wf(&self) -> bool {
        &&& self.rx_len <= 16384
        &&& self.cached_resp.wf()
        &&& self.resp_acked <= self.resp_sent
        &&& self.resp_sent <= self.resp_len
    }

    pub const fn zeroed() -> (c: TcpConn)
        ensures
            c.wf(),
            c.state == TCP_CLOSED,
    {
        TcpConn {
            rx_buf: [0u8; 16384],
            rx_len: 0,
            cached_resp: CachedResponse::zeroed(),
            resp_len: 0,
            resp_sent: 0,
            resp_acked: 0,
            idle_ticks: 0,
            iss: 0,
            rcv_nxt: 0,
            peer_port: 0,
            local_port: 0,
            peer_wnd: 0,
            resp_status: 0,
            state: TCP_CLOSED,
            peer_mac: [0, 0, 0, 0, 0, 0],
            peer_ip: [0, 0, 0, 0],
            resp_ready: false,
            fin_sent: false,
            fin_acked: false,
            last_seg_flags: 0,
            peer_ip6: [0u8; 16],
            local_ip6: [0u8; 16],
            peer_is_ipv6: false,
        }
    }

    pub fn reset_in_place(&mut self)
        ensures
            final(self).wf(),
            final(self).state == TCP_CLOSED,
    {
        self.state = TCP_CLOSED;
        self.peer_mac = [0, 0, 0, 0, 0, 0];
        self.peer_ip = [0, 0, 0, 0];
        self.peer_ip6 = [0u8; 16];
        self.local_ip6 = [0u8; 16];
        self.peer_is_ipv6 = false;
        self.peer_port = 0;
        self.local_port = HTTP_PORT;
        self.peer_wnd = 0;
        self.iss = 0;
        self.rcv_nxt = 0;
        zeroize_slice(&mut self.rx_buf);
        self.rx_len = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_status = 0;
        self.resp_len = 0;
        self.resp_sent = 0;
        self.resp_acked = 0;
        self.fin_sent = false;
        self.fin_acked = false;
        self.idle_ticks = 0;
    }

    pub const fn new() -> (c: TcpConn)
        ensures
            c.wf(),
            c.state == TCP_CLOSED,
    {
        TcpConn {
            rx_buf: [0u8; 16384],
            rx_len: 0,
            cached_resp: CachedResponse::zeroed(),
            resp_len: 0,
            resp_sent: 0,
            resp_acked: 0,
            idle_ticks: 0,
            iss: 0,
            rcv_nxt: 0,
            peer_port: 0,
            local_port: HTTP_PORT,
            peer_wnd: TCP_ADV_WND,
            resp_status: 0,
            state: TCP_CLOSED,
            peer_mac: [0, 0, 0, 0, 0, 0],
            peer_ip: [0, 0, 0, 0],
            resp_ready: false,
            fin_sent: false,
            fin_acked: false,
            last_seg_flags: 0,
            peer_ip6: [0u8; 16],
            local_ip6: [0u8; 16],
            peer_is_ipv6: false,
        }
    }

    #[inline]
    pub fn matches_peer(&self, peer_ip: &[u8; 4], peer_port: u16, local_port: u16) -> bool {
        self.state != TCP_CLOSED
            && !self.peer_is_ipv6
            && ipv4_eq(&self.peer_ip, peer_ip)
            && self.peer_port == peer_port
            && self.local_port == local_port
    }

    #[inline]
    pub fn matches_peer_v6(
        &self,
        peer_ip: &[u8; 16],
        local_ip: &[u8; 16],
        peer_port: u16,
        local_port: u16,
    ) -> bool {
        self.state != TCP_CLOSED
            && self.peer_is_ipv6
            && ipv6_eq(&self.peer_ip6, peer_ip)
            && ipv6_eq(&self.local_ip6, local_ip)
            && self.peer_port == peer_port
            && self.local_port == local_port
    }

    #[inline]
    #[allow(dead_code)]
    fn write_conn_frame(
        &self,
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        with_mss_opt: bool,
        payload: &[u8],
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            payload@.len() <= TCP_MSS,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
    {
        if self.peer_is_ipv6 {
            write_tcp_ipv6_frame(
                tx,
                dst_mac,
                my_mac,
                &self.local_ip6,
                &self.peer_ip6,
                self.local_port,
                self.peer_port,
                seq,
                ack,
                flags,
                window,
                with_mss_opt,
                payload,
            )
        } else {
            write_tcp_ipv4_frame(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                ip_id,
                self.local_port,
                self.peer_port,
                seq,
                ack,
                flags,
                window,
                with_mss_opt,
                payload,
            )
        }
    }

    #[inline]
    pub fn is_reclaimable(&self) -> bool {
        self.state == TCP_CLOSED || self.state == TCP_FIN_WAIT_2 || self.fin_acked
    }

    #[inline]
    fn effective_send_wnd(&self) -> usize {
        let pw = self.peer_wnd as usize;
        if pw < TCP_SEND_WND {
            pw
        } else {
            TCP_SEND_WND
        }
    }

    pub fn accept_syn(
        &mut self,
        peer_mac: &[u8; 6],
        peer_ip: &[u8; 4],
        peer_port: u16,
        local_port: u16,
        peer_isn: u32,
        iss: u32,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
    {
        self.state = TCP_SYN_RCVD;
        self.peer_mac = *peer_mac;
        self.peer_ip = *peer_ip;
        self.peer_ip6 = [0u8; 16];
        self.local_ip6 = [0u8; 16];
        self.peer_is_ipv6 = false;
        self.peer_port = peer_port;
        self.local_port = local_port;
        self.peer_wnd = TCP_ADV_WND;
        self.iss = iss;
        self.rcv_nxt = seq_add(peer_isn, 1);
        self.rx_len = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_status = 0;
        self.resp_len = 0;
        self.resp_sent = 0;
        self.resp_acked = 0;
        self.fin_sent = false;
        self.fin_acked = false;
        self.idle_ticks = 0;

        let empty: [u8; 0] = [];
        write_tcp_ipv4_frame(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            ip_id,
            self.local_port,
            self.peer_port,
            self.iss,
            self.rcv_nxt,
            TCP_SYN | TCP_ACK,
            TCP_ADV_WND,
            true,
            &empty,
        )
    }

    #[inline]
    #[allow(clippy::implicit_saturating_sub)]
    fn compute_wnd_cap(&self, allow_zwp: bool) -> (cap: usize)
        requires
            self.wf(),
        ensures
            cap <= TCP_MSS,
    {
        let eff_wnd = self.effective_send_wnd();
        let in_flight = self.resp_sent - self.resp_acked;
        let avail_wnd = if eff_wnd > in_flight {
            eff_wnd - in_flight
        } else {
            0
        };
        let eff_avail = if avail_wnd == 0 && allow_zwp && in_flight == 0 {
            1
        } else {
            avail_wnd
        };
        if eff_avail < TCP_MSS {
            eff_avail
        } else {
            TCP_MSS
        }
    }

    pub fn send_next_chunk<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.send_next_chunk_inner(content, my_mac, my_ip, ip_id, tx, false)
    }

    fn send_next_chunk_inner<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        allow_zwp: bool,
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if !self.resp_ready || self.fin_sent {
            return None;
        }
        let total = self.cached_resp.len();
        self.resp_len = total;
        if self.resp_sent > total {
            self.resp_sent = total;
        }
        if self.resp_acked > self.resp_sent {
            self.resp_acked = self.resp_sent;
        }

        let rem = total - self.resp_sent;
        let wnd_cap = self.compute_wnd_cap(allow_zwp);
        if rem > 0 && wnd_cap == 0 {
            return None;
        }
        let max_chunk = if rem < wnd_cap { rem } else { wnd_cap };
        let mut payload_buf = [0u8; TCP_MSS];
        let written =
            self.cached_resp
                .copy_range(content, self.resp_sent, &mut payload_buf[..max_chunk]);
        let seq = seq_add(seq_add(self.iss, 1), self.resp_sent as u32);
        self.resp_sent = self.resp_sent + written;
        let is_last = self.resp_sent >= total || written == 0;
        if is_last && self.resp_sent < self.resp_len {
            self.resp_len = self.resp_sent;
        }
        let flags = if is_last {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let n = write_tcp_ipv4_frame(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            ip_id,
            self.local_port,
            self.peer_port,
            seq,
            self.rcv_nxt,
            flags,
            TCP_ADV_WND,
            false,
            &payload_buf[..written],
        );
        Some(n)
    }

    #[inline(never)]
    fn write_incomplete_ack(
        &self,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
    {
        let empty: [u8; 0] = [];
        write_tcp_ipv4_frame(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            ip_id,
            self.local_port,
            self.peer_port,
            seq_add(self.iss, 1),
            self.rcv_nxt,
            TCP_ACK,
            TCP_ADV_WND,
            false,
            &empty,
        )
    }

    #[inline(never)]
    pub fn handle_segment<'a>(
        &mut self,
        content: &Content<'a>,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_seg_flags = 0;
        if self.state == TCP_CLOSED {
            return None;
        }
        let fin_off_cur: u32 = if self.fin_sent { 1 } else { 0 };
        let cur_my_seq = if self.state == TCP_SYN_RCVD {
            seq_add(self.iss, 1)
        } else {
            seq_add(seq_add(self.iss, 1), seq_add(self.resp_sent as u32, fin_off_cur))
        };
        if (seg.flags & TCP_RST) != 0 {
            if seg.seq == self.rcv_nxt {
                self.state = TCP_CLOSED;
                return None;
            }
            if self.state != TCP_SYN_RCVD && seq_in_rcv_window(seg.seq, self.rcv_nxt) {
                let empty: [u8; 0] = [];
                let n = write_tcp_ipv4_frame(
                    tx,
                    src_mac,
                    my_mac,
                    my_ip,
                    &self.peer_ip,
                    ip_id,
                    self.local_port,
                    self.peer_port,
                    cur_my_seq,
                    self.rcv_nxt,
                    TCP_ACK,
                    TCP_ADV_WND,
                    false,
                    &empty,
                );
                return Some(n);
            }
            return None;
        }
        if (seg.flags & TCP_SYN) != 0 {
            let is_syn_ack_retx = self.state == TCP_SYN_RCVD
                && (seg.flags & TCP_ACK) == 0
                && seq_add(seg.seq, 1) == self.rcv_nxt;
            let (reply_seq, reply_flags, reply_mss) = if is_syn_ack_retx {
                (self.iss, TCP_SYN | TCP_ACK, true)
            } else {
                (cur_my_seq, TCP_ACK, false)
            };
            let empty: [u8; 0] = [];
            let n = write_tcp_ipv4_frame(
                tx,
                src_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                ip_id,
                self.local_port,
                self.peer_port,
                reply_seq,
                self.rcv_nxt,
                reply_flags,
                TCP_ADV_WND,
                reply_mss,
                &empty,
            );
            return Some(n);
        }
        if (seg.flags & TCP_ACK) == 0 {
            return None;
        }

        if self.state == TCP_SYN_RCVD {
            if seg.ack == seq_add(self.iss, 1) {
                self.state = TCP_ESTABLISHED;
                self.idle_ticks = 0;
            } else {
                return None;
            }
        }

        // RFC 793 §3.9: reject premature future ACKs (`SEG.ACK > SND.NXT`) without
        // advancing state, updating peer metadata, or resetting `idle_ticks`.
        let ack_base = seq_add(self.iss, 1);
        let acked_rel_chk = seq_sub(seg.ack, ack_base) as usize;
        let valid_fin_ack_chk = self.fin_sent
            && self.resp_sent == self.resp_len
            && self.resp_len < 0x7fff_ffff
            && acked_rel_chk == self.resp_len + 1;
        if acked_rel_chk > self.resp_sent && !valid_fin_ack_chk && acked_rel_chk < 0x8000_0000 {
            return None;
        }

        let seq_valid = seq_in_rcv_window(seg.seq, self.rcv_nxt)
            || (seg.payload.len() > 0
                && (seq_sub(self.rcv_nxt, seg.seq) as usize) < seg.payload.len());
        let had_pending_tx = self.resp_ready || self.resp_sent > self.resp_acked;
        let prev_resp_acked = self.resp_acked;
        let prev_fin_acked = self.fin_acked;

        if seq_valid {
            self.peer_mac = *src_mac;
            self.peer_wnd = seg.window;
        }

        // 1. Update ACK progress if response has been planned (strictly bounded by `resp_sent`).
        if seq_valid && self.resp_ready {
            if acked_rel_chk <= self.resp_sent {
                if acked_rel_chk > self.resp_acked {
                    self.resp_acked = acked_rel_chk;
                }
            } else if valid_fin_ack_chk {
                self.resp_acked = self.resp_len;
                self.fin_acked = true;
                if self.state == TCP_FIN_WAIT_1 {
                    self.state = TCP_FIN_WAIT_2;
                }
            }
        }
        let ack_progress =
            self.resp_acked > prev_resp_acked || (self.fin_acked && !prev_fin_acked);
        let mut rx_progress = false;

        // 2. Accumulate incoming HTTP request payload when in-order (including RFC 793 §3.3
        //    overlapping retransmissions that start before `rcv_nxt` and extend past `rcv_nxt`).
        if !self.resp_ready && seg.payload.len() > 0 {
            let already_rcvd = seq_sub(self.rcv_nxt, seg.seq) as usize;
            if already_rcvd < seg.payload.len() {
                let new_payload = &seg.payload[already_rcvd..];
                let avail = 16384 - self.rx_len;
                let copy_len = if new_payload.len() < avail {
                    new_payload.len()
                } else {
                    avail
                };
                let mut i: usize = 0;
                while i < copy_len
                    invariant
                        0 <= i <= copy_len,
                        self.rx_len + copy_len <= 16384,
                        copy_len <= new_payload@.len(),
                        self.cached_resp.wf(),
                        self.resp_acked <= self.resp_sent,
                        self.resp_sent <= self.resp_len,
                    decreases copy_len - i,
                {
                    self.rx_buf[self.rx_len + i] = new_payload[i];
                    i += 1;
                }
                self.rx_len = self.rx_len + copy_len;
                self.rcv_nxt = seq_add(self.rcv_nxt, copy_len as u32);
                if copy_len > 0 {
                    rx_progress = true;
                }

                let req_slice = &self.rx_buf[..self.rx_len];
                let parsed = parse_request_ranges(req_slice);
                if parsed.status != PARSE_INCOMPLETE {
                    plan_cached_response_from_ranges_preauth_into(
                        content,
                        &self.rx_buf[..self.rx_len],
                        &parsed,
                        false,
                        false,
                        &mut self.cached_resp,
                    );
                    let total = self.cached_resp.len();
                    self.resp_ready = true;
                    self.resp_status = self.cached_resp.status_code;
                    self.resp_len = total;
                    self.resp_sent = 0;
                    self.resp_acked = 0;
                    self.last_seg_flags = 1;
                } else {
                    if seq_valid && (!had_pending_tx || ack_progress || rx_progress) {
                        self.idle_ticks = 0;
                    }
                    let n = self.write_incomplete_ack(my_mac, my_ip, ip_id, tx);
                    return Some(n);
                }
            } else {
                let empty: [u8; 0] = [];
                let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
                let my_seq = seq_add(seq_add(self.iss, 1), seq_add(self.resp_sent as u32, fin_off));
                let n = write_tcp_ipv4_frame(
                    tx,
                    &self.peer_mac,
                    my_mac,
                    my_ip,
                    &self.peer_ip,
                    ip_id,
                    self.local_port,
                    self.peer_port,
                    my_seq,
                    self.rcv_nxt,
                    TCP_ACK,
                    TCP_ADV_WND,
                    false,
                    &empty,
                );
                return Some(n);
            }
        }

        if seq_valid && (!had_pending_tx || ack_progress || rx_progress) {
            self.idle_ticks = 0;
        }

        // 3. Handle incoming FIN.
        if (seg.flags & TCP_FIN) != 0 {
            let fin_seq = seq_add(seg.seq, seg.payload.len() as u32);
            let is_new_fin = fin_seq == self.rcv_nxt;
            let is_dup_fin = seq_add(fin_seq, 1) == self.rcv_nxt;
            if is_new_fin {
                self.rcv_nxt = seq_add(self.rcv_nxt, 1);
            }
            if (is_new_fin || is_dup_fin) && (!self.resp_ready || self.fin_sent) {
                let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
                let my_seq = seq_add(seq_add(self.iss, 1), seq_add(self.resp_sent as u32, fin_off));
                if self.fin_acked {
                    self.state = TCP_CLOSED;
                }
                let empty: [u8; 0] = [];
                let n = write_tcp_ipv4_frame(
                    tx,
                    &self.peer_mac,
                    my_mac,
                    my_ip,
                    &self.peer_ip,
                    ip_id,
                    self.local_port,
                    self.peer_port,
                    my_seq,
                    self.rcv_nxt,
                    TCP_ACK,
                    TCP_ADV_WND,
                    false,
                    &empty,
                );
                return Some(n);
            }
        }

        // 4. Send next response segment if we have unsent bytes within peer's receive window.
        let eff_wnd = self.effective_send_wnd();
        if self.resp_ready && !self.fin_sent && self.resp_sent - self.resp_acked < eff_wnd {
            return self.send_next_chunk(content, my_mac, my_ip, ip_id, tx);
        }

        None
    }

    /// Burst up to `32 * TCP_MSS` (`39,040` B) in-flight bytes without waiting for delayed ACKs.
    pub fn poll_tx<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let eff_wnd = self.effective_send_wnd();
        if self.state != TCP_CLOSED
            && self.resp_ready
            && !self.fin_sent
            && self.resp_sent - self.resp_acked < eff_wnd
        {
            self.send_next_chunk(content, my_mac, my_ip, ip_id, tx)
        } else {
            None
        }
    }

    /// Retransmit unacknowledged `SYN|ACK` or HTTP response segments via Go-Back-N,
    /// or close stale connections after 6 timeout intervals.
    pub fn poll_retransmit<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if self.state == TCP_CLOSED {
            return None;
        }
        if self.idle_ticks < 0xffff_ffff_ffff_ffff {
            self.idle_ticks += 1;
        }
        if self.idle_ticks > 6 || self.state == TCP_FIN_WAIT_2 || self.fin_acked {
            self.state = TCP_CLOSED;
            return None;
        }
        if self.state == TCP_SYN_RCVD {
            let empty: [u8; 0] = [];
            let n = write_tcp_ipv4_frame(
                tx,
                &self.peer_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                ip_id,
                self.local_port,
                self.peer_port,
                self.iss,
                self.rcv_nxt,
                TCP_SYN | TCP_ACK,
                TCP_ADV_WND,
                true,
                &empty,
            );
            return Some(n);
        }
        if self.resp_ready && !self.fin_acked {
            self.resp_sent = self.resp_acked;
            self.fin_sent = false;
            self.state = TCP_ESTABLISHED;
            return self.send_next_chunk_inner(content, my_mac, my_ip, ip_id, tx, true);
        }
        None
    }
}

// ---------------------------------------------------------------------------
// Outbound TCP Stream Reassembler (In-Order, RFC 793 §3.3 Overlap, 4-Slot OOO)
// ---------------------------------------------------------------------------

pub const CLIENT_OOO_MTU: usize = 1500;
pub const CLIENT_OOO_SLOTS: usize = 4;
pub const CLIENT_OOO_WINDOW: u32 = 16_384;

#[derive(Clone, Copy)]
pub struct OooSlot {
    pub valid: u8,
    pub seq: u32,
    pub len: usize,
    pub fin: bool,
    pub buf: [u8; 1500],
    pub _pad: [u8; 6],
}

impl OooSlot {
    pub open spec fn wf(&self) -> bool {
        (self.valid == 0 || self.valid == 1)
            && self.len <= CLIENT_OOO_MTU
            && (self.valid == 0 ==> self.len == 0 && !self.fin)
    }

    pub const fn empty() -> (s: OooSlot)
        ensures
            s.wf(),
            s.valid == 0,
    {
        OooSlot {
            valid: 0,
            seq: 0,
            len: 0,
            fin: false,
            buf: [0u8; 1500],
            _pad: [0u8; 6],
        }
    }
}

#[derive(Clone, Copy)]
pub struct ClientTcpAssembler {
    pub slots: [OooSlot; 4],
}

impl ClientTcpAssembler {
    pub open spec fn wf(&self) -> bool {
        self.slots@[0].wf()
            && self.slots@[1].wf()
            && self.slots@[2].wf()
            && self.slots@[3].wf()
    }

    pub const fn new() -> (s: ClientTcpAssembler)
        ensures
            s.wf(),
            s.slots@[0].valid == 0,
            s.slots@[1].valid == 0,
            s.slots@[2].valid == 0,
            s.slots@[3].valid == 0,
    {
        ClientTcpAssembler {
            slots: [
                OooSlot::empty(),
                OooSlot::empty(),
                OooSlot::empty(),
                OooSlot::empty(),
            ],
        }
    }

    /// Ingest an inbound TCP segment into `out_buf[..*out_len]`, handling in-order delivery,
    /// RFC 793 §3.3 overlapping retransmissions across sequence-number wraparound, and
    /// 4-slot out-of-order reassembly within `CLIENT_OOO_WINDOW` (`16 KiB`).
    ///
    /// Returns `(bytes_appended, fin_reached, should_send_ack)`.
    /// @ct_contract(id = ClientTcpAssemblerIngest, pub_buf(self, rcv_nxt, out_len), pub_out_alt(out_buf), range(seg_fin = 0..=1), len(payload = 0..=2048, out_buf = 0..=24576), entry_pub(self, rcv_nxt, out_buf, out_len), exit_pub(self, rcv_nxt, out_buf, out_len), ret = u32_m3)
    #[verifier::rlimit(40)]
    pub fn ingest(
        &mut self,
        rcv_nxt: &mut u32,
        seg_seq: u32,
        payload: &[u8],
        seg_fin: bool,
        out_buf: &mut [u8],
        out_len: &mut usize,
    ) -> (res: (bool, bool, bool))
        requires
            old(self).wf(),
            *old(out_len) <= old(out_buf)@.len(),
            old(out_buf)@.len() <= 0x7fff_ffff,
        ensures
            final(self).wf(),
            final(out_buf)@.len() == old(out_buf)@.len(),
            *old(out_len) <= *final(out_len) <= final(out_buf)@.len(),
            res.0 <==> (*final(out_len) > *old(out_len)),
            *final(rcv_nxt)
                == spec_seq_add(*old(rcv_nxt), (*final(out_len) - *old(out_len)) as nat),
            forall|k: int| 0 <= k < *old(out_len) ==> final(out_buf)@[k] == old(out_buf)@[k],
            (spec_seq_sub(seg_seq, *old(rcv_nxt)) > 0
                && spec_seq_sub(seg_seq, *old(rcv_nxt)) <= 0x8000_0000u32)
                ==> (!res.0
                    && !res.1
                    && *final(out_len) == *old(out_len)
                    && *final(rcv_nxt) == *old(rcv_nxt)),
    {
        let ghost start_len: usize = *out_len;
        let out_cap: usize = out_buf.len();
        proof {
            vstd::arithmetic::div_mod::lemma_small_mod(*old(rcv_nxt) as nat, 0x1_0000_0000);
        }

        let mut appended = false;
        let mut fin_now = false;
        let ahead = seq_sub(seg_seq, *rcv_nxt);

        if ahead == 0 {
            if payload.len() > 0 {
                let raw_out_len = *out_len;
                let base_out = if raw_out_len <= out_cap { raw_out_len } else { out_cap };
                let avail = out_cap - base_out;
                let copy_n = if payload.len() <= avail {
                    payload.len()
                } else {
                    avail
                };
                let mut c: usize = 0;
                while c < copy_n
                    invariant
                        0 <= c <= copy_n,
                        copy_n <= payload@.len(),
                        start_len <= base_out,
                        base_out + copy_n <= out_cap,
                        out_cap == out_buf@.len(),
                        out_buf@.len() == old(out_buf)@.len(),
                        forall|k: int| 0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
                    decreases copy_n - c,
                {
                    out_buf[base_out + c] = payload[c];
                    c += 1;
                }
                let ghost prev_added: nat = (*out_len - start_len) as nat;
                *out_len = base_out + copy_n;
                *rcv_nxt = seq_add(*rcv_nxt, copy_n as u32);
                proof {
                    lemma_seq_add_assoc(*old(rcv_nxt), prev_added, copy_n as nat);
                }
                if copy_n > 0 {
                    appended = true;
                }
                if copy_n == payload.len() && seg_fin {
                    fin_now = true;
                }
            } else if seg_fin {
                fin_now = true;
            }
        } else if ahead > 0x8000_0000 {
            // Segment starts before `rcv_nxt`: trim already-received prefix per RFC 793 §3.3.
            let plen = payload.len();
            let overlap = seq_sub(*rcv_nxt, seg_seq) as usize;
            if overlap < plen {
                let rem_len = plen - overlap;
                let raw_out_len = *out_len;
                let base_out = if raw_out_len <= out_cap { raw_out_len } else { out_cap };
                let avail = out_cap - base_out;
                let copy_n = if rem_len <= avail { rem_len } else { avail };
                let mut c: usize = 0;
                while c < copy_n
                    invariant
                        0 <= c <= copy_n,
                        overlap + copy_n <= plen,
                        plen == payload@.len(),
                        start_len <= base_out,
                        base_out + copy_n <= out_cap,
                        out_cap == out_buf@.len(),
                        out_buf@.len() == old(out_buf)@.len(),
                        forall|k: int| 0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
                    decreases copy_n - c,
                {
                    out_buf[base_out + c] = payload[overlap + c];
                    c += 1;
                }
                let ghost prev_added: nat = (*out_len - start_len) as nat;
                *out_len = base_out + copy_n;
                *rcv_nxt = seq_add(*rcv_nxt, copy_n as u32);
                proof {
                    lemma_seq_add_assoc(*old(rcv_nxt), prev_added, copy_n as nat);
                }
                if copy_n > 0 {
                    appended = true;
                }
                if copy_n == rem_len && seg_fin {
                    fin_now = true;
                }
            } else if overlap == plen && seg_fin {
                fin_now = true;
            } else {
                // Pure duplicate segment already acknowledged: re-ACK `rcv_nxt` if non-empty.
                return (false, false, plen > 0 || seg_fin);
            }
        } else {
            // Future out-of-order segment (`0 < ahead <= 0x8000_0000`): buffer if within window.
            // Check `payload.len() <= CLIENT_OOO_MTU` before `(payload.len() > 0 || seg_fin)` so
            // both `len == 0 && seg_fin` and `len > 0` share the same upper-bound guard in M2.
            if ahead <= CLIENT_OOO_WINDOW
                && payload.len() <= CLIENT_OOO_MTU
                && (payload.len() > 0 || seg_fin)
            {
                let mut target_idx: usize = CLIENT_OOO_SLOTS;
                let mut i: usize = 0;
                while i < CLIENT_OOO_SLOTS
                    invariant
                        0 <= i <= CLIENT_OOO_SLOTS,
                        target_idx <= CLIENT_OOO_SLOTS,
                        self.wf(),
                    decreases CLIENT_OOO_SLOTS - i,
                {
                    if self.slots[i].valid != 0 && self.slots[i].seq == seg_seq {
                        target_idx = i;
                        break;
                    }
                    i += 1;
                }
                if target_idx == CLIENT_OOO_SLOTS {
                    let mut j: usize = 0;
                    while j < CLIENT_OOO_SLOTS
                        invariant
                            0 <= j <= CLIENT_OOO_SLOTS,
                            target_idx <= CLIENT_OOO_SLOTS,
                            self.wf(),
                        decreases CLIENT_OOO_SLOTS - j,
                    {
                        if self.slots[j].valid == 0 {
                            target_idx = j;
                            break;
                        }
                        j += 1;
                    }
                }
                if target_idx == CLIENT_OOO_SLOTS {
                    // Evict only a slot strictly farther ahead than `ahead`
                    let mut max_gap: u32 = ahead;
                    let mut m: usize = 0;
                    while m < CLIENT_OOO_SLOTS
                        invariant
                            0 <= m <= CLIENT_OOO_SLOTS,
                            target_idx <= CLIENT_OOO_SLOTS,
                            self.wf(),
                        decreases CLIENT_OOO_SLOTS - m,
                    {
                        let gap = seq_sub(self.slots[m].seq, *rcv_nxt);
                        if self.slots[m].valid != 0 && gap > max_gap {
                            max_gap = gap;
                            target_idx = m;
                        }
                        m += 1;
                    }
                }
                if target_idx < CLIENT_OOO_SLOTS {
                    let cur = self.slots[target_idx];
                    if cur.valid == 0 || cur.seq != seg_seq || payload.len() >= cur.len {
                        let merged_fin = if cur.valid != 0
                            && cur.seq == seg_seq
                            && payload.len() == cur.len
                        {
                            cur.fin || seg_fin
                        } else {
                            seg_fin
                        };
                        let mut new_slot = OooSlot::empty();
                        let plen = payload.len();
                        let mut b: usize = 0;
                        while b < plen
                            invariant
                                0 <= b <= plen,
                                plen == payload@.len(),
                                plen <= CLIENT_OOO_MTU,
                            decreases plen - b,
                        {
                            new_slot.buf[b] = payload[b];
                            b += 1;
                        }
                        new_slot.seq = seg_seq;
                        new_slot.len = plen;
                        new_slot.fin = merged_fin;
                        new_slot.valid = 1;
                        self.slots[target_idx] = new_slot;
                    }
                }
            }
            return (false, false, payload.len() > 0 || seg_fin);
        }

        // Drain any buffered out-of-order segments now contiguous or overlapping with `rcv_nxt`.
        // At most `CLIENT_OOO_SLOTS` (4) passes can consume valid slots.
        let mut pass: usize = 0;
        while pass < CLIENT_OOO_SLOTS && !fin_now
            invariant
                0 <= pass <= CLIENT_OOO_SLOTS,
                self.wf(),
                out_cap == out_buf@.len(),
                out_buf@.len() == old(out_buf)@.len(),
                out_cap <= 0x7fff_ffff,
                start_len <= *out_len <= out_cap,
                appended <==> (*out_len > start_len),
                *rcv_nxt == spec_seq_add(*old(rcv_nxt), (*out_len - start_len) as nat),
                forall|k: int| 0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
            decreases CLIENT_OOO_SLOTS - pass,
        {
            let mut progressed = false;
            let mut s_idx: usize = 0;
            while s_idx < CLIENT_OOO_SLOTS
                invariant
                    0 <= s_idx <= CLIENT_OOO_SLOTS,
                    self.wf(),
                    out_cap == out_buf@.len(),
                    out_buf@.len() == old(out_buf)@.len(),
                    out_cap <= 0x7fff_ffff,
                    start_len <= *out_len <= out_cap,
                    appended <==> (*out_len > start_len),
                    *rcv_nxt == spec_seq_add(*old(rcv_nxt), (*out_len - start_len) as nat),
                    forall|k: int| 0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
                decreases CLIENT_OOO_SLOTS - s_idx,
            {
                if self.slots[s_idx].valid != 0 {
                    let slot_seq = self.slots[s_idx].seq;
                    let raw_slot_len = self.slots[s_idx].len;
                    let slot_len = if raw_slot_len <= CLIENT_OOO_MTU {
                        raw_slot_len
                    } else {
                        CLIENT_OOO_MTU
                    };
                    let slot_fin = self.slots[s_idx].fin;
                    let s_ahead = seq_sub(slot_seq, *rcv_nxt);
                    if s_ahead == 0 {
                        let raw_out_len = *out_len;
                        let base_out = if raw_out_len <= out_cap { raw_out_len } else { out_cap };
                        let avail = out_cap - base_out;
                        let copy_n = if slot_len <= avail { slot_len } else { avail };
                        let mut c: usize = 0;
                        while c < copy_n
                            invariant
                                0 <= c <= copy_n,
                                s_idx < CLIENT_OOO_SLOTS,
                                copy_n <= slot_len,
                                slot_len <= CLIENT_OOO_MTU,
                                start_len <= base_out,
                                base_out + copy_n <= out_cap,
                                out_cap == out_buf@.len(),
                                out_buf@.len() == old(out_buf)@.len(),
                                self.wf(),
                                forall|k: int|
                                    0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
                            decreases copy_n - c,
                        {
                            out_buf[base_out + c] = self.slots[s_idx].buf[c];
                            c += 1;
                        }
                        let ghost prev_added: nat = (*out_len - start_len) as nat;
                        *out_len = base_out + copy_n;
                        *rcv_nxt = seq_add(*rcv_nxt, copy_n as u32);
                        proof {
                            lemma_seq_add_assoc(*old(rcv_nxt), prev_added, copy_n as nat);
                        }
                        if copy_n > 0 {
                            appended = true;
                        }
                        if copy_n == slot_len {
                            if slot_fin {
                                fin_now = true;
                            }
                            self.slots[s_idx] = OooSlot::empty();
                            progressed = true;
                        } else {
                            break;
                        }
                    } else if s_ahead > 0x8000_0000 {
                        let overlap = seq_sub(*rcv_nxt, slot_seq) as usize;
                        if overlap < slot_len {
                            let rem_len = slot_len - overlap;
                            let raw_out_len = *out_len;
                            let base_out = if raw_out_len <= out_cap { raw_out_len } else { out_cap };
                            let avail = out_cap - base_out;
                            let copy_n = if rem_len <= avail { rem_len } else { avail };
                            let mut c: usize = 0;
                            while c < copy_n
                                invariant
                                    0 <= c <= copy_n,
                                    s_idx < CLIENT_OOO_SLOTS,
                                    overlap + copy_n <= slot_len,
                                    slot_len <= CLIENT_OOO_MTU,
                                    start_len <= base_out,
                                    base_out + copy_n <= out_cap,
                                    out_cap == out_buf@.len(),
                                    out_buf@.len() == old(out_buf)@.len(),
                                    self.wf(),
                                    forall|k: int|
                                        0 <= k < start_len ==> out_buf@[k] == old(out_buf)@[k],
                                decreases copy_n - c,
                            {
                                out_buf[base_out + c] = self.slots[s_idx].buf[overlap + c];
                                c += 1;
                            }
                            let ghost prev_added: nat = (*out_len - start_len) as nat;
                            *out_len = base_out + copy_n;
                            *rcv_nxt = seq_add(*rcv_nxt, copy_n as u32);
                            proof {
                                lemma_seq_add_assoc(*old(rcv_nxt), prev_added, copy_n as nat);
                            }
                            if copy_n > 0 {
                                appended = true;
                            }
                            if copy_n == rem_len {
                                if slot_fin {
                                    fin_now = true;
                                }
                                self.slots[s_idx] = OooSlot::empty();
                                progressed = true;
                            } else {
                                break;
                            }
                        } else {
                            if overlap == slot_len && slot_fin {
                                fin_now = true;
                            }
                            self.slots[s_idx] = OooSlot::empty();
                            progressed = true;
                        }
                    }
                }
                if fin_now {
                    break;
                }
                s_idx += 1;
            }
            if !progressed {
                break;
            }
            pass += 1;
        }

        let need_ack = appended || fin_now || payload.len() > 0 || seg_fin;
        (appended, fin_now, need_ack)
    }
}

} // verus!
