use uws_content_format::Content;
use uws_tls::aead::{ct_barrier_u64, zeroize_32};
use uws_tls::sha256::sha256;
use vstd::prelude::*;

use crate::buddy::{
    BUDDY_CH_WIRE_CAP, BuddyAeadKeyIv, BuddyHsSecrets, BuddyNstReqSecrets, BuddyReqPub,
};
#[cfg(verus_only)]
use crate::buddy::{REQ_KIND_NONE, REQ_KIND_SEAL_NST, REQ_KIND_TLS13_HS};
use crate::ipv6::*;
use crate::l2_l3::*;
use crate::tcp::*;
use crate::tls_conn::*;
use crate::udp::*;
use crate::virtio::{TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4, TX_OFFLOAD_TSO6, TxMeta};
use crate::wire::*;

verus! {

pub const PHASE_DISCOVERING: u8 = 0;
pub const PHASE_REQUESTING: u8 = 1;
pub const PHASE_BOUND: u8 = 2;

pub const MIN_TX_BUF_LEN: usize = 1514;

/// Fair round-robin TX burst quantum for single-MSS frames (GSO records always use quantum `1`).
pub const TX_RR_QUANTUM_MAX: u8 = 4;

// `ConnMeta.flags` bit assignments.
pub const CONN_FLAG_IS_V6: u8 = 1u8 << 0;
pub const CONN_FLAG_RESP_READY: u8 = 1u8 << 1;
pub const CONN_FLAG_FIN_SENT: u8 = 1u8 << 2;
pub const CONN_FLAG_FIN_ACKED: u8 = 1u8 << 3;
pub const CONN_FLAG_TX_LEN_NZ: u8 = 1u8 << 4;
pub const CONN_FLAG_RX_LEN_NZ: u8 = 1u8 << 5;
pub const CONN_FLAG_HTTP_REQ_NZ: u8 = 1u8 << 6;
pub const CONN_FLAG_TX_PENDING: u8 = 1u8 << 7;

/// Compact 32-byte L1-resident metadata summary mirroring one `TlsTcpConn` slot.
/// All 128 entries occupy exactly `4,096 B` (1 page / 64 cache lines) inside `LIVE_NET.meta`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnMeta {
    pub peer_ip6_prefix: [u8; 8], // 0..8
    pub peer_ip4: [u8; 4],        // 8..12
    pub peer_ip6_hash: u32,       // 12..16
    pub peer_port: u16,           // 16..18
    pub local_port: u16,          // 18..20
    pub idle_ticks: u16,          // 20..22
    pub cycle_age_ticks: u16,     // 22..24
    pub state: u8,                // 24
    pub tls_stage: u8,            // 25
    pub flags: u8,                // 26
    pub _pad: u8,                 // 27
    pub peer_ip6_extra: u32,      // 28..32
}

impl ConnMeta {
    #[inline]
    pub const fn zeroed() -> (m: ConnMeta)
        ensures
            forall|k: int| 0 <= k < 8 ==> m.peer_ip6_prefix@[k] == 0u8,
            forall|k: int| 0 <= k < 4 ==> m.peer_ip4@[k] == 0u8,
            m.peer_ip6_hash == 0,
            m.peer_port == 0,
            m.local_port == 0,
            m.idle_ticks == 0,
            m.cycle_age_ticks == 0,
            m.state == TCP_CLOSED,
            m.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO,
            m.flags == 0,
    {
        ConnMeta {
            peer_ip6_prefix: [0u8; 8],
            peer_ip4: [0u8; 4],
            peer_ip6_hash: 0,
            peer_port: 0,
            local_port: 0,
            idle_ticks: 0,
            cycle_age_ticks: 0,
            state: TCP_CLOSED,
            tls_stage: TLS_STAGE_WAIT_CLIENT_HELLO,
            flags: 0,
            _pad: 0,
            peer_ip6_extra: 0,
        }
    }

    #[inline]
    pub fn is_reclaimable(&self) -> bool {
        self.state == TCP_CLOSED
            || self.state == TCP_FIN_WAIT_2
            || (self.flags & CONN_FLAG_FIN_ACKED) != 0
    }

    #[inline]
    pub fn is_idle_keepalive(&self) -> bool {
        self.state == TCP_ESTABLISHED
            && self.tls_stage == TLS_STAGE_APP_DATA
            && (self.flags
                & (CONN_FLAG_RESP_READY
                    | CONN_FLAG_TX_LEN_NZ
                    | CONN_FLAG_RX_LEN_NZ
                    | CONN_FLAG_HTTP_REQ_NZ))
                == 0
            && self.idle_ticks >= 1
    }

    #[inline]
    pub fn is_stale_handshake(&self) -> bool {
        (self.flags & CONN_FLAG_RESP_READY) == 0 && self.idle_ticks >= 3
    }

    #[inline]
    pub fn is_stalled_conn(&self) -> bool {
        self.idle_ticks >= 6 || self.cycle_age_ticks >= MAX_CYCLE_AGE_TICKS
    }

    #[inline]
    pub fn is_incomplete_handshake(&self) -> bool {
        !self.is_reclaimable()
            && !(self.state == TCP_ESTABLISHED && self.tls_stage == TLS_STAGE_APP_DATA)
    }

    #[inline]
    pub fn is_v6(&self) -> bool {
        (self.flags & CONN_FLAG_IS_V6) != 0
    }

    #[inline]
    pub fn prefix_v6_eq(&self, peer_ip6: &[u8; 16]) -> bool {
        self.is_v6()
            && self.peer_ip6_prefix[0] == peer_ip6[0]
            && self.peer_ip6_prefix[1] == peer_ip6[1]
            && self.peer_ip6_prefix[2] == peer_ip6[2]
            && self.peer_ip6_prefix[3] == peer_ip6[3]
            && self.peer_ip6_prefix[4] == peer_ip6[4]
            && self.peer_ip6_prefix[5] == peer_ip6[5]
            && self.peer_ip6_prefix[6] == peer_ip6[6]
            && self.peer_ip6_prefix[7] == peer_ip6[7]
    }

    #[inline]
    pub fn same_bucket(&self, other: &ConnMeta) -> bool {
        let a_v6 = self.is_v6();
        let b_v6 = other.is_v6();
        if a_v6 != b_v6 {
            return false;
        }
        if a_v6 {
            self.peer_ip6_prefix[0] == other.peer_ip6_prefix[0]
                && self.peer_ip6_prefix[1] == other.peer_ip6_prefix[1]
                && self.peer_ip6_prefix[2] == other.peer_ip6_prefix[2]
                && self.peer_ip6_prefix[3] == other.peer_ip6_prefix[3]
                && self.peer_ip6_prefix[4] == other.peer_ip6_prefix[4]
                && self.peer_ip6_prefix[5] == other.peer_ip6_prefix[5]
                && self.peer_ip6_prefix[6] == other.peer_ip6_prefix[6]
                && self.peer_ip6_prefix[7] == other.peer_ip6_prefix[7]
        } else {
            ipv4_eq(&self.peer_ip4, &other.peer_ip4)
        }
    }
}

pub open spec fn spec_bit_set(mask: u64, bit: int) -> bool {
    ((mask >> (bit as u64)) & 1u64) != 0u64
}

pub open spec fn spec_bit_pair_set(lo: u64, hi: u64, idx: int) -> bool {
    if idx < 64 {
        spec_bit_set(lo, idx)
    } else {
        spec_bit_set(hi, idx - 64)
    }
}

pub open spec fn spec_ip6_hash(peer_ip6: Seq<u8>, local_ip6: Seq<u8>) -> u32 {
    spec_u32_be(peer_ip6, 8)
        ^ spec_u32_be(peer_ip6, 12)
        ^ spec_u32_be(local_ip6, 0)
        ^ spec_u32_be(local_ip6, 4)
        ^ spec_u32_be(local_ip6, 8)
        ^ spec_u32_be(local_ip6, 12)
}

#[inline]
fn compute_ip6_hash(peer_ip6: &[u8; 16], local_ip6: &[u8; 16]) -> (h: u32)
    ensures
        h == spec_ip6_hash(peer_ip6@, local_ip6@),
{
    let p2 = read_u32_be(peer_ip6, 8);
    let p3 = read_u32_be(peer_ip6, 12);
    let l0 = read_u32_be(local_ip6, 0);
    let l1 = read_u32_be(local_ip6, 4);
    let l2 = read_u32_be(local_ip6, 8);
    let l3 = read_u32_be(local_ip6, 12);
    p2 ^ p3 ^ l0 ^ l1 ^ l2 ^ l3
}

pub open spec fn spec_conn_active(c: &TlsTcpConn) -> bool {
    c.state != TCP_CLOSED
}

pub open spec fn spec_conn_tx_pending(c: &TlsTcpConn) -> bool {
    c.spec_can_emit_tx()
}

pub open spec fn spec_conn_flags(c: &TlsTcpConn) -> u8 {
    (if c.peer_is_ipv6 { CONN_FLAG_IS_V6 } else { 0u8 })
        | (if c.resp_ready { CONN_FLAG_RESP_READY } else { 0u8 })
        | (if c.fin_sent { CONN_FLAG_FIN_SENT } else { 0u8 })
        | (if c.fin_acked { CONN_FLAG_FIN_ACKED } else { 0u8 })
        | (if c.tx_len != 0 { CONN_FLAG_TX_LEN_NZ } else { 0u8 })
        | (if c.rx_len != 0 { CONN_FLAG_RX_LEN_NZ } else { 0u8 })
        | (if c.http_req_len != 0 { CONN_FLAG_HTTP_REQ_NZ } else { 0u8 })
        | (if spec_conn_tx_pending(c) { CONN_FLAG_TX_PENDING } else { 0u8 })
}

pub open spec fn spec_conn_meta_matches(m: &ConnMeta, c: &TlsTcpConn) -> bool {
    &&& m.peer_ip6_prefix@ =~= c.peer_ip6@.subrange(0, 8)
    &&& m.peer_ip4@ =~= c.peer_ip@
    &&& m.peer_ip6_hash == spec_ip6_hash(c.peer_ip6@, c.local_ip6@)
    &&& m.peer_port == c.peer_port
    &&& m.local_port == c.local_port
    &&& m.idle_ticks == c.idle_ticks
    &&& m.cycle_age_ticks == c.cycle_age_ticks
    &&& m.state == c.state
    &&& m.tls_stage == c.tls_stage
    &&& m.flags == spec_conn_flags(c)
}

proof fn lemma_spec_u32_be_zero(b: Seq<u8>, off: int)
    requires
        0 <= off,
        off + 4 <= b.len(),
        b[off] == 0u8,
        b[off + 1] == 0u8,
        b[off + 2] == 0u8,
        b[off + 3] == 0u8,
    ensures
        spec_u32_be(b, off) == 0u32,
{
    assert((((0u8 as u32) << 24u32)
        | ((0u8 as u32) << 16u32)
        | ((0u8 as u32) << 8u32)
        | (0u8 as u32)) == 0u32) by (bit_vector);
}

proof fn lemma_zero_bit_u64(b: u64)
    requires
        b < 64u64,
    ensures
        ((0u64 >> b) & 1u64) == 0u64,
{
    assert(((0u64 >> b) & 1u64) == 0u64) by (bit_vector)
        requires
            b < 64u64,
    ;
}

#[inline]
fn set_bit_u64(mask: u64, bit: usize, val: bool) -> (r: u64)
    requires
        bit < 64,
    ensures
        forall|b: int|
            0 <= b < 64 ==> spec_bit_set(r, b) == (if b == bit as int {
                val
            } else {
                spec_bit_set(mask, b)
            }),
{
    let b_u64 = bit as u64;
    let shifted = 1u64 << b_u64;
    // Prevent LLVM from lowering `mask & !(1 << bit)` to `btr`, which is absent from `x86-ct`.
    let r = if val {
        mask | shifted
    } else {
        mask & ct_barrier_u64(!shifted)
    };
    proof {
        assert forall|b: int| 0 <= b < 64 implies spec_bit_set(r, b) == (if b == bit as int {
            val
        } else {
            spec_bit_set(mask, b)
        }) by {
            let b2 = b as u64;
            if val {
                assert((((mask | (1u64 << b_u64)) >> b2) & 1u64) != 0u64
                    <==> (if b2 == b_u64 { true } else { ((mask >> b2) & 1u64) != 0u64 }))
                    by (bit_vector)
                    requires
                        b_u64 < 64u64,
                        b2 < 64u64,
                ;
            } else {
                assert((((mask & !(1u64 << b_u64)) >> b2) & 1u64) != 0u64
                    <==> (if b2 == b_u64 { false } else { ((mask >> b2) & 1u64) != 0u64 }))
                    by (bit_vector)
                    requires
                        b_u64 < 64u64,
                        b2 < 64u64,
                ;
            }
        }
    }
    r
}

#[inline]
fn test_bit_u64(mask: u64, bit: usize) -> (set: bool)
    requires
        bit < 64,
    ensures
        set == spec_bit_set(mask, bit as int),
{
    ((mask >> (bit as u64)) & 1u64) != 0u64
}

#[inline]
fn build_conn_meta(c: &TlsTcpConn) -> (m: ConnMeta)
    requires
        c.wf(),
    ensures
        spec_conn_meta_matches(&m, c),
{
    let prefix = [
        c.peer_ip6[0],
        c.peer_ip6[1],
        c.peer_ip6[2],
        c.peer_ip6[3],
        c.peer_ip6[4],
        c.peer_ip6[5],
        c.peer_ip6[6],
        c.peer_ip6[7],
    ];
    let hash = compute_ip6_hash(&c.peer_ip6, &c.local_ip6);
    let tx_pending = c.can_emit_tx();
    let f0 = if c.peer_is_ipv6 { CONN_FLAG_IS_V6 } else { 0u8 };
    let f1 = if c.resp_ready { CONN_FLAG_RESP_READY } else { 0u8 };
    let f2 = if c.fin_sent { CONN_FLAG_FIN_SENT } else { 0u8 };
    let f3 = if c.fin_acked { CONN_FLAG_FIN_ACKED } else { 0u8 };
    let f4 = if c.tx_len != 0 { CONN_FLAG_TX_LEN_NZ } else { 0u8 };
    let f5 = if c.rx_len != 0 { CONN_FLAG_RX_LEN_NZ } else { 0u8 };
    let f6 = if c.http_req_len != 0 { CONN_FLAG_HTTP_REQ_NZ } else { 0u8 };
    let f7 = if tx_pending { CONN_FLAG_TX_PENDING } else { 0u8 };
    let flags = f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7;
    let m = ConnMeta {
        peer_ip6_prefix: prefix,
        peer_ip4: c.peer_ip,
        peer_ip6_hash: hash,
        peer_port: c.peer_port,
        local_port: c.local_port,
        idle_ticks: c.idle_ticks,
        cycle_age_ticks: c.cycle_age_ticks,
        state: c.state,
        tls_stage: c.tls_stage,
        flags,
        _pad: 0,
        peer_ip6_extra: 0,
    };
    proof {
        assert(prefix@ =~= c.peer_ip6@.subrange(0, 8));
    }
    m
}

/// Maximum active incomplete-handshake (non-`app_established`) TLS slots a single `/32`
/// source IP may occupy before new SYN-cookie completions recycle that IP's own oldest slot.
/// Established `app_established` keep-alive connections remain uncapped per IP so shared
/// CDN edge POP IPs can use up to all 128 slots.
pub const MAX_HANDSHAKE_SLOTS_PER_IP: usize = 64;

/// Soft per-`/32` active-slot fair-share threshold when all 128 TLS slots are actively busy
/// under multi-IP load. A single CDN edge POP IP can still occupy all 128 slots when uncontested.
pub const MAX_FAIR_SHARE_SLOTS_PER_IP: usize = 32;

#[repr(C)]
pub struct NetState {
    // [0x00..0x20): 256-bit SYN cookie secret
    pub isn_secret: [u8; 32],
    // [0x20..0x68): 9 x 8-byte public counters & cursors (exact 72 B, zero padding)
    pub active_tx_slot: usize,
    pub tls_rr: usize,
    pub arp_replies_sent: u64,
    pub icmp_echo_replies_sent: u64,
    pub icmp_echo_replies_rcvd: u64,
    pub tls_handshakes_started: u64,
    pub tls_resumptions_served: u64,
    pub http_requests_served: u64,
    pub https_requests_served: u64,
    // [0x68..): 128-slot TLS connection pool
    pub tls: [TlsTcpConn; TLS_POOL_SIZE],
    // Plaintext HTTP slots
    pub tcp0: TcpConn,
    pub tcp1: TcpConn,
    // LIVE_NET.meta tail (after tcp1)
    pub xid: u32,
    pub syn_cookie_epoch: u32,
    pub dhcp_lease_secs: u32,
    pub mtu: u16,
    pub ip_id: u16,
    pub last_http_status: u16,
    pub last_https_status: u16,
    pub mac: [u8; 6],
    pub router_mac: [u8; 6],
    pub ip: [u8; 4],
    pub subnet_mask: [u8; 4],
    pub router: [u8; 4],
    pub dns: [u8; 4],
    pub server_id: [u8; 4],
    pub phase: u8,
    pub router_mac_known: bool,
    pub allow_plaintext_http: bool,
    pub dhcp_lease_gen: u8,
    pub ipv6: Ipv6NetState,
    // Compact L1-resident connection metadata & bitmasks (appended inside `LIVE_NET.meta`
    // so `isn_secret`, `LIVE_NET.tls`, and `LIVE_NET.tcp` offsets remain 100% unchanged).
    pub conn_meta: [ConnMeta; TLS_POOL_SIZE],
    pub active_lo: u64,
    pub active_hi: u64,
    pub tx_pending_lo: u64,
    pub tx_pending_hi: u64,
    pub tx_rr_quantum: u8,
    pub tx_offload_flags: u8,
    pub core_id: u8,
    pub _meta_pad: [u8; 5],
    pub last_tx_meta: TxMeta,
}

impl NetState {
    pub open spec fn wf(&self) -> bool {
        &&& self.tcp0.wf()
        &&& self.tcp1.wf()
        &&& self.active_tx_slot < TLS_POOL_SIZE
        &&& self.ipv6.wf()
        &&& forall|i: int| 0 <= i < TLS_POOL_SIZE ==> (#[trigger] self.tls@[i]).wf()
        &&& forall|i: int|
            0 <= i < TLS_POOL_SIZE
                ==> spec_conn_meta_matches(&#[trigger] self.conn_meta@[i], &self.tls@[i])
        &&& forall|i: int|
            0 <= i < TLS_POOL_SIZE
                ==> spec_bit_pair_set(self.active_lo, self.active_hi, i)
                    == spec_conn_active(&#[trigger] self.tls@[i])
        &&& forall|i: int|
            0 <= i < TLS_POOL_SIZE
                ==> spec_bit_pair_set(self.tx_pending_lo, self.tx_pending_hi, i)
                    == spec_conn_tx_pending(&#[trigger] self.tls@[i])
    }

    /// All-zero compile-time initializer suitable for static `.bss` placement (`0` stack bytes).
    pub const fn zeroed() -> (s: NetState)
        ensures
            s.wf(),
            s.phase == PHASE_DISCOVERING,
    {
        let s = NetState {
            isn_secret: [0u8; 32],
            active_tx_slot: 0,
            tls_rr: 0,
            arp_replies_sent: 0,
            icmp_echo_replies_sent: 0,
            icmp_echo_replies_rcvd: 0,
            tls_handshakes_started: 0,
            tls_resumptions_served: 0,
            http_requests_served: 0,
            https_requests_served: 0,
            tls: [TlsTcpConn::zeroed(); TLS_POOL_SIZE],
            tcp0: TcpConn::zeroed(),
            tcp1: TcpConn::zeroed(),
            xid: 0,
            syn_cookie_epoch: 0,
            dhcp_lease_secs: 0,
            mtu: 0,
            ip_id: 0,
            last_http_status: 0,
            last_https_status: 0,
            mac: [0, 0, 0, 0, 0, 0],
            router_mac: [0, 0, 0, 0, 0, 0],
            ip: [0, 0, 0, 0],
            subnet_mask: [0, 0, 0, 0],
            router: [0, 0, 0, 0],
            dns: [0, 0, 0, 0],
            server_id: [0, 0, 0, 0],
            phase: PHASE_DISCOVERING,
            router_mac_known: false,
            allow_plaintext_http: false,
            dhcp_lease_gen: 0,
            ipv6: Ipv6NetState::zeroed(),
            conn_meta: [ConnMeta::zeroed(); TLS_POOL_SIZE],
            active_lo: 0,
            active_hi: 0,
            tx_pending_lo: 0,
            tx_pending_hi: 0,
            tx_rr_quantum: 0,
            tx_offload_flags: 0,
            core_id: 0,
            _meta_pad: [0u8; 5],
            last_tx_meta: TxMeta::plain(),
        };
        proof {
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_conn_meta_matches(&#[trigger] s.conn_meta@[i], &s.tls@[i]) by {
                assert(s.conn_meta@[i].peer_ip6_prefix@ =~= s.tls@[i].peer_ip6@.subrange(0, 8));
                assert(s.conn_meta@[i].peer_ip4@ =~= s.tls@[i].peer_ip@);
                assert(spec_ip6_hash(s.tls@[i].peer_ip6@, s.tls@[i].local_ip6@) == 0u32) by {
                    lemma_spec_u32_be_zero(s.tls@[i].peer_ip6@, 8);
                    lemma_spec_u32_be_zero(s.tls@[i].peer_ip6@, 12);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 0);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 4);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 8);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 12);
                    assert((((((0u32 ^ 0u32) ^ 0u32) ^ 0u32) ^ 0u32) ^ 0u32) == 0u32)
                        by (bit_vector);
                }
                assert(spec_conn_flags(&s.tls@[i]) == 0u8) by {
                    assert((((((((0u8 | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) == 0u8)
                        by (bit_vector);
                }
            }
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_bit_pair_set(s.active_lo, s.active_hi, i)
                    == spec_conn_active(&#[trigger] s.tls@[i]) by {
                if i < 64 {
                    lemma_zero_bit_u64(i as u64);
                } else {
                    lemma_zero_bit_u64((i - 64) as u64);
                }
            }
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_bit_pair_set(s.tx_pending_lo, s.tx_pending_hi, i)
                    == spec_conn_tx_pending(&#[trigger] s.tls@[i]) by {
                if i < 64 {
                    lemma_zero_bit_u64(i as u64);
                } else {
                    lemma_zero_bit_u64((i - 64) as u64);
                }
            }
        }
        s
    }

    /// Re-initialize an existing `NetState` (e.g. `.bss` `LIVE_NET`) in place without
    /// constructing any `NetState` or `[TlsTcpConn; 128]` temporary on the stack.
    pub fn reset_in_place(&mut self, mac: [u8; 6], xid: u32)
        ensures
            final(self).wf(),
            final(self).phase == PHASE_DISCOVERING,
            final(self).mac@ =~= mac@,
            final(self).xid == xid,
    {
        let mut seed_in = [0u8; 16];
        seed_in[0] = mac[0];
        seed_in[1] = mac[1];
        seed_in[2] = mac[2];
        seed_in[3] = mac[3];
        seed_in[4] = mac[4];
        seed_in[5] = mac[5];
        write_u32_be(&mut seed_in, 6, xid);
        seed_in[10] = 0x75;
        seed_in[11] = 0x77;
        seed_in[12] = 0x73;
        let default_secret = sha256(&seed_in);

        self.mac = mac;
        self.xid = xid;
        self.phase = PHASE_DISCOVERING;
        self.ip = [0, 0, 0, 0];
        self.subnet_mask = [255, 255, 255, 255];
        self.router = [0, 0, 0, 0];
        self.dns = [169, 254, 169, 254];
        self.server_id = [0, 0, 0, 0];
        self.mtu = 1460;
        self.router_mac = [0, 0, 0, 0, 0, 0];
        self.router_mac_known = false;
        self.ip_id = 1;
        self.arp_replies_sent = 0;
        self.icmp_echo_replies_sent = 0;
        self.icmp_echo_replies_rcvd = 0;
        self.allow_plaintext_http = true;
        self.isn_secret = default_secret;
        self.syn_cookie_epoch = 0;
        self.tcp0.reset_in_place();
        self.tcp1.reset_in_place();
        self.active_tx_slot = 0;
        self.tls_rr = 0;
        self.tls_handshakes_started = 0;
        self.tls_resumptions_served = 0;
        self.http_requests_served = 0;
        self.last_http_status = 0;
        self.https_requests_served = 0;
        self.last_https_status = 0;
        self.dhcp_lease_secs = 0;
        self.dhcp_lease_gen = 0;
        self.ipv6 = Ipv6NetState::new(&mac, xid);
        self.active_lo = 0;
        self.active_hi = 0;
        self.tx_pending_lo = 0;
        self.tx_pending_hi = 0;
        self.tx_rr_quantum = 0;
        self.last_tx_meta = TxMeta::plain();

        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                self.tcp0.wf(),
                self.tcp1.wf(),
                self.active_tx_slot < TLS_POOL_SIZE,
                self.ipv6.wf(),
                self.phase == PHASE_DISCOVERING,
                self.mac@ =~= mac@,
                self.xid == xid,
                self.active_lo == 0,
                self.active_hi == 0,
                self.tx_pending_lo == 0,
                self.tx_pending_hi == 0,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.tls@[j]).wf(),
                forall|j: int|
                    0 <= j < i
                        ==> spec_conn_meta_matches(&#[trigger] self.conn_meta@[j], &self.tls@[j]),
                forall|j: int| 0 <= j < i ==> !spec_conn_active(&#[trigger] self.tls@[j]),
                forall|j: int| 0 <= j < i ==> !spec_conn_tx_pending(&#[trigger] self.tls@[j]),
            decreases TLS_POOL_SIZE - i,
        {
            let ghost prev_tls = self.tls@;
            let ghost prev_meta = self.conn_meta@;
            self.tls[i].reset_and_zeroize();
            self.tls[i].local_port = HTTPS_PORT;
            let m = build_conn_meta(&self.tls[i]);
            self.conn_meta[i] = m;
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies (
                    (#[trigger] self.tls@[j]).wf()
                    && spec_conn_meta_matches(&self.conn_meta@[j], &self.tls@[j])
                    && !spec_conn_active(&self.tls@[j])
                    && !spec_conn_tx_pending(&self.tls@[j])
                ) by {
                    if j < i as int {
                        assert((prev_tls[j]).wf());
                        assert(spec_conn_meta_matches(&prev_meta[j], &prev_tls[j]));
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|i: int| 0 <= i < TLS_POOL_SIZE implies (
                spec_bit_pair_set(self.active_lo, self.active_hi, i)
                    == spec_conn_active(&#[trigger] self.tls@[i])
                && spec_bit_pair_set(self.tx_pending_lo, self.tx_pending_hi, i)
                    == spec_conn_tx_pending(&self.tls@[i])
            ) by {
                assert(!spec_bit_pair_set(0u64, 0u64, i)) by {
                    if i < 64 {
                        lemma_zero_bit_u64(i as u64);
                    } else {
                        lemma_zero_bit_u64((i - 64) as u64);
                    }
                }
            }
        }
    }

    pub fn new(mac: [u8; 6], xid: u32) -> (s: NetState)
        ensures
            s.wf(),
            s.phase == PHASE_DISCOVERING,
            s.mac@ =~= mac@,
            s.xid == xid,
    {
        let mut seed_in = [0u8; 16];
        seed_in[0] = mac[0];
        seed_in[1] = mac[1];
        seed_in[2] = mac[2];
        seed_in[3] = mac[3];
        seed_in[4] = mac[4];
        seed_in[5] = mac[5];
        write_u32_be(&mut seed_in, 6, xid);
        seed_in[10] = 0x75;
        seed_in[11] = 0x77;
        seed_in[12] = 0x73;
        let default_secret = sha256(&seed_in);
        let ipv6 = Ipv6NetState::new(&mac, xid);
        let mut default_meta = ConnMeta::zeroed();
        default_meta.local_port = HTTPS_PORT;
        let s = NetState {
            isn_secret: default_secret,
            active_tx_slot: 0,
            tls_rr: 0,
            arp_replies_sent: 0,
            icmp_echo_replies_sent: 0,
            icmp_echo_replies_rcvd: 0,
            tls_handshakes_started: 0,
            tls_resumptions_served: 0,
            http_requests_served: 0,
            https_requests_served: 0,
            tls: [TlsTcpConn::new(); TLS_POOL_SIZE],
            tcp0: TcpConn::new(),
            tcp1: TcpConn::new(),
            xid,
            syn_cookie_epoch: 0,
            dhcp_lease_secs: 0,
            mtu: 1460,
            ip_id: 1,
            last_http_status: 0,
            last_https_status: 0,
            mac,
            router_mac: [0, 0, 0, 0, 0, 0],
            ip: [0, 0, 0, 0],
            subnet_mask: [255, 255, 255, 255],
            router: [0, 0, 0, 0],
            dns: [169, 254, 169, 254],
            server_id: [0, 0, 0, 0],
            phase: PHASE_DISCOVERING,
            router_mac_known: false,
            allow_plaintext_http: true,
            dhcp_lease_gen: 0,
            ipv6,
            conn_meta: [default_meta; TLS_POOL_SIZE],
            active_lo: 0,
            active_hi: 0,
            tx_pending_lo: 0,
            tx_pending_hi: 0,
            tx_rr_quantum: 0,
            tx_offload_flags: 0,
            core_id: 0,
            _meta_pad: [0u8; 5],
            last_tx_meta: TxMeta::plain(),
        };
        proof {
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_conn_meta_matches(&#[trigger] s.conn_meta@[i], &s.tls@[i]) by {
                assert(s.conn_meta@[i].peer_ip6_prefix@ =~= s.tls@[i].peer_ip6@.subrange(0, 8));
                assert(s.conn_meta@[i].peer_ip4@ =~= s.tls@[i].peer_ip@);
                assert(spec_ip6_hash(s.tls@[i].peer_ip6@, s.tls@[i].local_ip6@) == 0u32) by {
                    lemma_spec_u32_be_zero(s.tls@[i].peer_ip6@, 8);
                    lemma_spec_u32_be_zero(s.tls@[i].peer_ip6@, 12);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 0);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 4);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 8);
                    lemma_spec_u32_be_zero(s.tls@[i].local_ip6@, 12);
                    assert((((((0u32 ^ 0u32) ^ 0u32) ^ 0u32) ^ 0u32) ^ 0u32) == 0u32)
                        by (bit_vector);
                }
                assert(spec_conn_flags(&s.tls@[i]) == 0u8) by {
                    assert((((((((0u8 | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) | 0u8) == 0u8)
                        by (bit_vector);
                }
            }
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_bit_pair_set(s.active_lo, s.active_hi, i)
                    == spec_conn_active(&#[trigger] s.tls@[i]) by {
                if i < 64 {
                    lemma_zero_bit_u64(i as u64);
                } else {
                    lemma_zero_bit_u64((i - 64) as u64);
                }
            }
            assert forall|i: int|
                0 <= i < TLS_POOL_SIZE
                implies spec_bit_pair_set(s.tx_pending_lo, s.tx_pending_hi, i)
                    == spec_conn_tx_pending(&#[trigger] s.tls@[i]) by {
                if i < 64 {
                    lemma_zero_bit_u64(i as u64);
                } else {
                    lemma_zero_bit_u64((i - 64) as u64);
                }
            }
        }
        s
    }

    /// Synchronize `conn_meta[idx]` and the `active`/`tx_pending` bitmasks from `tls[idx]`.
    #[inline]
    fn sync_conn_meta(&mut self, idx: usize)
        requires
            idx < TLS_POOL_SIZE,
            old(self).tcp0.wf(),
            old(self).tcp1.wf(),
            old(self).active_tx_slot < TLS_POOL_SIZE,
            old(self).ipv6.wf(),
            forall|j: int| 0 <= j < TLS_POOL_SIZE ==> (#[trigger] old(self).tls@[j]).wf(),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_conn_meta_matches(&#[trigger] old(self).conn_meta@[j], &old(self).tls@[j]),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_bit_pair_set(old(self).active_lo, old(self).active_hi, j)
                        == spec_conn_active(&#[trigger] old(self).tls@[j]),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_bit_pair_set(old(self).tx_pending_lo, old(self).tx_pending_hi, j)
                        == spec_conn_tx_pending(&#[trigger] old(self).tls@[j]),
        ensures
            final(self).wf(),
            final(self).tls@ == old(self).tls@,
            final(self).last_tx_meta == old(self).last_tx_meta,
            final(self).tx_offload_flags == old(self).tx_offload_flags,
            final(self).tx_rr_quantum == old(self).tx_rr_quantum,
            final(self).active_tx_slot == old(self).active_tx_slot,
            final(self).tls_rr == old(self).tls_rr,
            final(self).mac == old(self).mac,
            final(self).ip == old(self).ip,
            final(self).ip_id == old(self).ip_id,
    {
        let m = build_conn_meta(&self.tls[idx]);
        let is_active = m.state != TCP_CLOSED;
        let is_tx_pending = (m.flags & CONN_FLAG_TX_PENDING) != 0;
        self.conn_meta[idx] = m;
        if idx < 64 {
            self.active_lo = set_bit_u64(self.active_lo, idx, is_active);
            self.tx_pending_lo = set_bit_u64(self.tx_pending_lo, idx, is_tx_pending);
        } else {
            let hi_bit = idx - 64;
            self.active_hi = set_bit_u64(self.active_hi, hi_bit, is_active);
            self.tx_pending_hi = set_bit_u64(self.tx_pending_hi, hi_bit, is_tx_pending);
        }
        proof {
            let c = &self.tls@[idx as int];
            let f0 = c.peer_is_ipv6;
            let f1 = c.resp_ready;
            let f2 = c.fin_sent;
            let f3 = c.fin_acked;
            let f4 = c.tx_len != 0;
            let f5 = c.rx_len != 0;
            let f6 = c.http_req_len != 0;
            let f7 = spec_conn_tx_pending(c);
            let fl = m.flags;
            assert(((fl & CONN_FLAG_TX_PENDING) != 0u8) <==> f7) by (bit_vector)
                requires
                    fl == ((if f0 { CONN_FLAG_IS_V6 } else { 0u8 })
                        | (if f1 { CONN_FLAG_RESP_READY } else { 0u8 })
                        | (if f2 { CONN_FLAG_FIN_SENT } else { 0u8 })
                        | (if f3 { CONN_FLAG_FIN_ACKED } else { 0u8 })
                        | (if f4 { CONN_FLAG_TX_LEN_NZ } else { 0u8 })
                        | (if f5 { CONN_FLAG_RX_LEN_NZ } else { 0u8 })
                        | (if f6 { CONN_FLAG_HTTP_REQ_NZ } else { 0u8 })
                        | (if f7 { CONN_FLAG_TX_PENDING } else { 0u8 })),
            ;
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (
                spec_conn_meta_matches(&#[trigger] self.conn_meta@[j], &self.tls@[j])
                && spec_bit_pair_set(self.active_lo, self.active_hi, j)
                    == spec_conn_active(&self.tls@[j])
                && spec_bit_pair_set(self.tx_pending_lo, self.tx_pending_hi, j)
                    == spec_conn_tx_pending(&self.tls@[j])
            ) by {
                if j != idx as int {
                    assert(self.conn_meta@[j] == old(self).conn_meta@[j]);
                    assert(self.tls@[j] == old(self).tls@[j]);
                    assert(spec_conn_meta_matches(&old(self).conn_meta@[j], &old(self).tls@[j]));
                    assert(spec_bit_pair_set(old(self).active_lo, old(self).active_hi, j)
                        == spec_conn_active(&old(self).tls@[j]));
                    assert(spec_bit_pair_set(old(self).tx_pending_lo, old(self).tx_pending_hi, j)
                        == spec_conn_tx_pending(&old(self).tls@[j]));
                } else {
                    assert(self.conn_meta@[j] == m);
                    assert(spec_conn_meta_matches(&m, &self.tls@[idx as int]));
                }
            }
        }
    }

    #[inline]
    fn is_active_mask(&self, idx: usize) -> (set: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
        ensures
            set == spec_conn_active(&self.tls@[idx as int]),
    {
        proof {
            assert(spec_bit_pair_set(self.active_lo, self.active_hi, idx as int)
                == spec_conn_active(&self.tls@[idx as int]));
        }
        if idx < 64 {
            test_bit_u64(self.active_lo, idx)
        } else {
            test_bit_u64(self.active_hi, idx - 64)
        }
    }

    #[inline]
    fn is_tx_pending_mask(&self, idx: usize) -> (set: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
        ensures
            set == spec_conn_tx_pending(&self.tls@[idx as int]),
    {
        proof {
            assert(spec_bit_pair_set(self.tx_pending_lo, self.tx_pending_hi, idx as int)
                == spec_conn_tx_pending(&self.tls@[idx as int]));
        }
        if idx < 64 {
            test_bit_u64(self.tx_pending_lo, idx)
        } else {
            test_bit_u64(self.tx_pending_hi, idx - 64)
        }
    }

    /// Configure negotiated Virtio-net TX offload flags (`TX_OFFLOAD_CSUM | TSO4 | TSO6`).
    /// Clears `TSO4`/`TSO6` if `TX_OFFLOAD_CSUM` is absent.
    #[inline]
    pub fn set_tx_offload_flags(&mut self, flags: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if (flags & TX_OFFLOAD_CSUM) == 0 {
            self.tx_offload_flags = 0;
        } else {
            self.tx_offload_flags = flags & (TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6);
        }
    }

    /// Clear `conn_meta`, `active_{lo,hi}`, `tx_pending_{lo,hi}`, `tx_rr_quantum`, and
    /// `last_tx_meta` after bulk-scrubbing all `LIVE_NET.tls` slots before `serve_loop`.
    /// Preserves `tx_offload_flags`.
    pub fn reset_conn_meta(&mut self) {
        self.active_lo = 0;
        self.active_hi = 0;
        self.tx_pending_lo = 0;
        self.tx_pending_hi = 0;
        self.tx_rr_quantum = 0;
        self.last_tx_meta = TxMeta::plain();
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
            decreases TLS_POOL_SIZE - i,
        {
            self.conn_meta[i] = ConnMeta::zeroed();
            i += 1;
        }
    }

    /// Test helper: rebuild `conn_meta[0..128]` and `active`/`tx_pending` bitmasks after
    /// direct unit-test mutations to `self.tls[i]`.
    #[cfg(test)]
    pub fn rebuild_conn_meta(&mut self) {
        let mut alo: u64 = 0;
        let mut ahi: u64 = 0;
        let mut tlo: u64 = 0;
        let mut thi: u64 = 0;
        for i in 0..TLS_POOL_SIZE {
            let m = build_conn_meta(&self.tls[i]);
            let is_active = m.state != TCP_CLOSED;
            let is_tx = (m.flags & CONN_FLAG_TX_PENDING) != 0;
            self.conn_meta[i] = m;
            if i < 64 {
                if is_active {
                    alo |= 1u64 << i;
                }
                if is_tx {
                    tlo |= 1u64 << i;
                }
            } else {
                let b = i - 64;
                if is_active {
                    ahi |= 1u64 << b;
                }
                if is_tx {
                    thi |= 1u64 << b;
                }
            }
        }
        self.active_lo = alo;
        self.active_hi = ahi;
        self.tx_pending_lo = tlo;
        self.tx_pending_hi = thi;
    }

    /// Configure the IPv6 address prefix length (clamped to `64..=128`).
    #[inline]
    pub fn set_ipv6_prefix_len(&mut self, prefix_len: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.ipv6.set_prefix_len(prefix_len);
    }

    /// Expire the current DHCPv6 `IA_NA` lease and return IPv6 state to `DISCOVERING`.
    #[inline]
    pub fn expire_ipv6_lease(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).ipv6.addr_valid,
            final(self).ipv6.phase == IPV6_PHASE_DISCOVERING,
    {
        self.ipv6.expire_lease();
    }

    /// Write an ICMPv6 Router Solicitation frame into `tx`.
    pub fn write_ipv6_rs(&self, tx: &mut [u8]) -> (n: usize)
        requires
            old(tx)@.len() >= NDP_RS_FRAME_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n == NDP_RS_FRAME_LEN,
            n <= final(tx)@.len(),
    {
        write_icmpv6_rs_frame(tx, &self.mac, &self.ipv6.ll)
    }

    /// Resend DHCPv6 `SOLICIT` (in `DISCOVERING`) or `REQUEST` (in `REQUESTING`).
    pub fn write_dhcpv6_retry(&self, tx: &mut [u8]) -> (r: Option<usize>)
        requires
            self.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if self.ipv6.phase == IPV6_PHASE_DISCOVERING {
            let empty: [u8; 0] = [];
            write_dhcpv6_client_frame(
                tx,
                &self.mac,
                &self.ipv6.ll,
                &self.ipv6.xid,
                DHCPV6_SOLICIT,
                &empty,
                None,
            )
        } else if self.ipv6.phase == IPV6_PHASE_REQUESTING {
            let sid_len = self.ipv6.server_duid_len;
            if sid_len > 64 {
                return None;
            }
            write_dhcpv6_client_frame(
                tx,
                &self.mac,
                &self.ipv6.ll,
                &self.ipv6.xid,
                DHCPV6_REQUEST,
                &self.ipv6.server_duid[..sid_len],
                Some(&self.ipv6.addr),
            )
        } else {
            None
        }
    }

    /// Write a DHCPv6 `RENEW` (includes `SERVERID`) or `REBIND` (omits `SERVERID`) frame
    /// while in `IPV6_PHASE_BOUND`.
    pub fn write_dhcpv6_renew(&self, tx: &mut [u8], rebind: bool) -> (r: Option<usize>)
        requires
            self.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if self.ipv6.phase != IPV6_PHASE_BOUND || !self.ipv6.addr_valid {
            return None;
        }
        if rebind {
            let empty: [u8; 0] = [];
            write_dhcpv6_client_frame(
                tx,
                &self.mac,
                &self.ipv6.ll,
                &self.ipv6.xid,
                DHCPV6_REBIND,
                &empty,
                Some(&self.ipv6.addr),
            )
        } else {
            let sid_len = self.ipv6.server_duid_len;
            if sid_len == 0 || sid_len > 64 {
                return None;
            }
            write_dhcpv6_client_frame(
                tx,
                &self.mac,
                &self.ipv6.ll,
                &self.ipv6.xid,
                DHCPV6_RENEW,
                &self.ipv6.server_duid[..sid_len],
                Some(&self.ipv6.addr),
            )
        }
    }

    /// Seed the 256-bit secret key used for CSPRNG TCP ISNs and stateless SHA-256 SYN cookies.
    #[inline]
    pub fn set_isn_secret(&mut self, secret: [u8; 32])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.isn_secret = secret;
    }

    /// Update the 64-second epoch counter used in stateless SHA-256 SYN cookies.
    #[inline]
    pub fn set_syn_cookie_epoch(&mut self, epoch: u32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.syn_cookie_epoch = epoch;
    }

    /// Apply a public control-plane snapshot published by Core 0 via `CORE0_CTRL_READ_BASE`.
    /// Preserves `self.wf()` and never modifies secrets, connection pools, or `core_id`.
    #[allow(clippy::too_many_arguments)]
    pub fn apply_ctrl_snapshot(
        &mut self,
        syn_cookie_epoch: u32,
        ip: [u8; 4],
        subnet_mask: [u8; 4],
        router: [u8; 4],
        router_mac: [u8; 6],
        router_mac_known: bool,
        phase: u8,
        ipv6_addr: [u8; 16],
        ipv6_router_ll: [u8; 16],
        ipv6_router_mac: [u8; 6],
        ipv6_prefix_len: u8,
        ipv6_flags: u8,
        ipv6_phase: u8,
    )
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).core_id == old(self).core_id,
            final(self).syn_cookie_epoch == syn_cookie_epoch,
            final(self).ip@ =~= ip@,
            final(self).subnet_mask@ =~= subnet_mask@,
            final(self).router@ =~= router@,
            final(self).router_mac@ =~= router_mac@,
            final(self).router_mac_known == router_mac_known,
            final(self).phase == phase,
    {
        self.syn_cookie_epoch = syn_cookie_epoch;
        self.ip = ip;
        self.subnet_mask = subnet_mask;
        self.router = router;
        self.router_mac = router_mac;
        self.router_mac_known = router_mac_known;
        self.phase = phase;
        self.ipv6.addr = ipv6_addr;
        self.ipv6.router_ll = ipv6_router_ll;
        self.ipv6.router_mac = ipv6_router_mac;
        self.ipv6.addr_valid = (ipv6_flags & 1u8) != 0;
        self.ipv6.router_known = (ipv6_flags & 2u8) != 0;
        self.ipv6.phase = ipv6_phase;
        if ipv6_prefix_len == 0 || (ipv6_prefix_len >= 64 && ipv6_prefix_len <= 128) {
            self.ipv6.prefix_len = ipv6_prefix_len;
        }
    }

    /// Enable or disable inbound plaintext HTTP (`:80`) serving.
    /// Production `BOOTX64.EFI` disables plaintext `:80` (`false`) so all traffic uses TLS 1.3 `:443`.
    #[inline]
    pub fn set_allow_plaintext_http(&mut self, allow: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).allow_plaintext_http == allow,
    {
        self.allow_plaintext_http = allow;
    }

    /// Borrow one of the 128 TLS connection slots by index (`0..TLS_POOL_SIZE`).
    #[inline]
    pub fn tls_slot(&self, idx: usize) -> (c: &TlsTcpConn)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
        ensures
            c.wf(),
    {
        assert((self.tls@[idx as int]).wf());
        &self.tls[idx]
    }

    pub(crate) fn find_matching_tls_slot(
        &self,
        peer_ip: &[u8; 4],
        peer_port: u16,
        local_port: u16,
    ) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        if self.active_lo == 0 && self.active_hi == 0 {
            return None;
        }
        let mut half: usize = 0;
        while half < 2
            invariant
                0 <= half <= 2,
                self.wf(),
            decreases 2 - half,
        {
            let mask = if half == 0 {
                self.active_lo
            } else {
                self.active_hi
            };
            if mask != 0 {
                let base = half * 64;
                let mut bit: usize = 0;
                while bit < 64
                    invariant
                        0 <= bit <= 64,
                        half < 2,
                        base == half * 64,
                        self.wf(),
                    decreases 64 - bit,
                {
                    if test_bit_u64(mask, bit) {
                        let i = base + bit;
                        let m = &self.conn_meta[i];
                        if m.state != TCP_CLOSED
                            && !m.is_v6()
                            && m.peer_port == peer_port
                            && m.local_port == local_port
                            && ipv4_eq(&m.peer_ip4, peer_ip)
                        {
                            return Some(i);
                        }
                    }
                    bit += 1;
                }
            }
            half += 1;
        }
        None
    }

    #[inline(never)]
    fn tls_slot_matches_pass(&self, idx: usize, pass: u8) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        let m = &self.conn_meta[idx];
        if pass == 0 {
            m.is_reclaimable()
        } else if pass == 1 {
            m.is_idle_keepalive()
        } else if pass == 2 {
            m.is_stale_handshake()
        } else {
            m.is_stalled_conn()
        }
    }

    pub(crate) fn find_matching_tls_slot_v6(
        &self,
        peer_ip: &[u8; 16],
        local_ip: &[u8; 16],
        peer_port: u16,
        local_port: u16,
    ) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        if self.active_lo == 0 && self.active_hi == 0 {
            return None;
        }
        let target_hash = compute_ip6_hash(peer_ip, local_ip);
        let mut half: usize = 0;
        while half < 2
            invariant
                0 <= half <= 2,
                self.wf(),
            decreases 2 - half,
        {
            let mask = if half == 0 {
                self.active_lo
            } else {
                self.active_hi
            };
            if mask != 0 {
                let base = half * 64;
                let mut bit: usize = 0;
                while bit < 64
                    invariant
                        0 <= bit <= 64,
                        half < 2,
                        base == half * 64,
                        self.wf(),
                    decreases 64 - bit,
                {
                    if test_bit_u64(mask, bit) {
                        let i = base + bit;
                        let m = &self.conn_meta[i];
                        if m.state != TCP_CLOSED
                            && m.is_v6()
                            && m.peer_port == peer_port
                            && m.local_port == local_port
                            && m.peer_ip6_hash == target_hash
                            && m.prefix_v6_eq(peer_ip)
                        {
                            // Full 128-bit verification in `tls[i]` only on hash + prefix hit.
                            if self.tls[i].matches_peer_v6(peer_ip, local_ip, peer_port, local_port)
                            {
                                return Some(i);
                            }
                        }
                    }
                    bit += 1;
                }
            }
            half += 1;
        }
        None
    }

    #[inline(never)]
    fn find_fair_share_eviction_slot_common(
        &self,
        is_v6: bool,
        peer_ip4: &[u8; 4],
        peer_ip6: &[u8; 16],
    ) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        let mut peer_count: usize = 0;
        let mut peer_oldest_idx: usize = TLS_POOL_SIZE;
        let mut peer_oldest_cycle: u16 = 0;
        let mut peer_oldest_idle: u16 = 0;
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                peer_count <= i,
                peer_oldest_idx <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - i,
        {
            let m = &self.conn_meta[i];
            let matches = if is_v6 {
                m.prefix_v6_eq(peer_ip6)
            } else {
                !m.is_v6() && ipv4_eq(&m.peer_ip4, peer_ip4)
            };
            if !m.is_reclaimable() && matches {
                let cyc = m.cycle_age_ticks;
                let idl = m.idle_ticks;
                if peer_oldest_idx == TLS_POOL_SIZE
                    || cyc > peer_oldest_cycle
                    || (cyc == peer_oldest_cycle && idl > peer_oldest_idle)
                {
                    peer_oldest_idx = i;
                    peer_oldest_cycle = cyc;
                    peer_oldest_idle = idl;
                }
                peer_count += 1;
            }
            i += 1;
        }
        if peer_count >= MAX_FAIR_SHARE_SLOTS_PER_IP && peer_oldest_idx < TLS_POOL_SIZE {
            return Some(peer_oldest_idx);
        }

        let mut best_idx: usize = TLS_POOL_SIZE;
        let mut best_count: usize = MAX_FAIR_SHARE_SLOTS_PER_IP;
        let mut best_cycle: u16 = 0;
        let mut best_idle: u16 = 0;
        let mut outer: usize = 0;
        while outer < TLS_POOL_SIZE
            invariant
                0 <= outer <= TLS_POOL_SIZE,
                best_idx <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - outer,
        {
            let mo = &self.conn_meta[outer];
            if !mo.is_reclaimable() {
                let mut ip_count: usize = 0;
                let mut inner: usize = 0;
                while inner < TLS_POOL_SIZE
                    invariant
                        0 <= inner <= TLS_POOL_SIZE,
                        ip_count <= inner,
                        outer < TLS_POOL_SIZE,
                        self.wf(),
                    decreases TLS_POOL_SIZE - inner,
                {
                    let mi = &self.conn_meta[inner];
                    if !mi.is_reclaimable() && mi.same_bucket(mo) {
                        ip_count += 1;
                    }
                    inner += 1;
                }
                if ip_count > MAX_FAIR_SHARE_SLOTS_PER_IP {
                    let cyc = mo.cycle_age_ticks;
                    let idl = mo.idle_ticks;
                    if best_idx == TLS_POOL_SIZE
                        || ip_count > best_count
                        || (ip_count == best_count
                            && (cyc > best_cycle || (cyc == best_cycle && idl > best_idle)))
                    {
                        best_idx = outer;
                        best_count = ip_count;
                        best_cycle = cyc;
                        best_idle = idl;
                    }
                }
            }
            outer += 1;
        }
        if best_idx < TLS_POOL_SIZE {
            Some(best_idx)
        } else {
            None
        }
    }

    #[inline(never)]
    pub(crate) fn find_allocatable_tls_slot_for_ip(&self, peer_ip: &[u8; 4]) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        let mut count: usize = 0;
        let mut oldest_idx: usize = TLS_POOL_SIZE;
        let mut oldest_cycle: u16 = 0;
        let mut oldest_ticks: u16 = 0;
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                count <= i,
                oldest_idx <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - i,
        {
            let m = &self.conn_meta[i];
            if m.is_incomplete_handshake() && !m.is_v6() && ipv4_eq(&m.peer_ip4, peer_ip) {
                let cyc = m.cycle_age_ticks;
                let ticks = m.idle_ticks;
                if oldest_idx == TLS_POOL_SIZE
                    || cyc > oldest_cycle
                    || (cyc == oldest_cycle && ticks > oldest_ticks)
                {
                    oldest_idx = i;
                    oldest_cycle = cyc;
                    oldest_ticks = ticks;
                }
                count += 1;
            }
            i += 1;
        }
        if count >= MAX_HANDSHAKE_SLOTS_PER_IP && oldest_idx < TLS_POOL_SIZE {
            return Some(oldest_idx);
        }
        if let Some(idx) = self.find_allocatable_tls_slot() {
            return Some(idx);
        }
        let zero6 = [0u8; 16];
        self.find_fair_share_eviction_slot_common(false, peer_ip, &zero6)
    }

    #[inline(never)]
    pub(crate) fn find_allocatable_tls_slot_for_ip6(
        &self,
        peer_ip6: &[u8; 16],
    ) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        let mut count: usize = 0;
        let mut oldest_idx: usize = TLS_POOL_SIZE;
        let mut oldest_cycle: u16 = 0;
        let mut oldest_ticks: u16 = 0;
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                count <= i,
                oldest_idx <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - i,
        {
            let m = &self.conn_meta[i];
            if m.is_incomplete_handshake() && m.prefix_v6_eq(peer_ip6) {
                let cyc = m.cycle_age_ticks;
                let ticks = m.idle_ticks;
                if oldest_idx == TLS_POOL_SIZE
                    || cyc > oldest_cycle
                    || (cyc == oldest_cycle && ticks > oldest_ticks)
                {
                    oldest_idx = i;
                    oldest_cycle = cyc;
                    oldest_ticks = ticks;
                }
                count += 1;
            }
            i += 1;
        }
        if count >= MAX_HANDSHAKE_SLOTS_PER_IP && oldest_idx < TLS_POOL_SIZE {
            return Some(oldest_idx);
        }
        if let Some(idx) = self.find_allocatable_tls_slot() {
            return Some(idx);
        }
        let zero4 = [0u8; 4];
        self.find_fair_share_eviction_slot_common(true, &zero4, peer_ip6)
    }

    #[inline(never)]
    pub(crate) fn find_allocatable_tls_slot(&self) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        let mut pass: u8 = 0;
        while pass < 4
            invariant
                0 <= pass <= 4,
                self.wf(),
            decreases 4 - pass,
        {
            let mut i: usize = 0;
            while i < TLS_POOL_SIZE
                invariant
                    0 <= i <= TLS_POOL_SIZE,
                    0 <= pass < 4,
                    self.wf(),
                decreases TLS_POOL_SIZE - i,
            {
                if self.tls_slot_matches_pass(i, pass) {
                    return Some(i);
                }
                i += 1;
            }
            pass += 1;
        }
        None
    }

    #[inline(always)]
    pub(crate) fn tls_close_slot(&mut self, idx: usize)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        self.tls[idx].close_and_zeroize();
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
    }

    pub(crate) fn tls_accept_cookie_slot(
        &mut self,
        idx: usize,
        peer_mac: &[u8; 6],
        peer_ip: &[u8; 4],
        peer_port: u16,
        local_port: u16,
        cookie_iss: u32,
        client_next_seq: u32,
        peer_wnd: u16,
    )
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        let (peer_wscale, _wscale_enabled, peer_mss) =
            decode_syn_cookie_data6((cookie_iss & 0x3fu32) as u8, false);
        self.tls[idx].accept_syn_cookie(
            peer_mac,
            peer_ip,
            peer_port,
            local_port,
            cookie_iss,
            client_next_seq,
        );
        self.tls[idx].peer_wnd = peer_wnd;
        self.tls[idx].peer_wscale = if peer_wscale <= TCP_MAX_WSCALE {
            peer_wscale
        } else {
            TCP_MAX_WSCALE
        };
        self.tls[idx].peer_mss = clamp_peer_mss(peer_mss, false);
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
    }

    fn tls_accept_cookie_slot_v6(
        &mut self,
        idx: usize,
        reply_mac: &[u8; 6],
        peer_ip6: &[u8; 16],
        local_ip6: &[u8; 16],
        peer_port: u16,
        local_port: u16,
        cookie_iss: u32,
        client_next_seq: u32,
        peer_wnd: u16,
    )
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        let (peer_wscale, _wscale_enabled, peer_mss) =
            decode_syn_cookie_data6((cookie_iss & 0x3fu32) as u8, true);
        self.tls[idx].accept_syn_cookie_v6(
            reply_mac,
            peer_ip6,
            local_ip6,
            peer_port,
            local_port,
            cookie_iss,
            client_next_seq,
        );
        self.tls[idx].peer_wnd = peer_wnd;
        self.tls[idx].peer_wscale = if peer_wscale <= TCP_MAX_WSCALE {
            peer_wscale
        } else {
            TCP_MAX_WSCALE
        };
        self.tls[idx].peer_mss = clamp_peer_mss(peer_mss, true);
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
    }

    #[inline]
    fn resolve_reply_mac_v6(&self, eth_src_mac: &[u8; 6], peer_ip6: &[u8; 16]) -> Option<[u8; 6]> {
        if is_link_local_ipv6(peer_ip6) {
            if mac_is_valid_unicast(eth_src_mac) {
                Some(*eth_src_mac)
            } else {
                None
            }
        } else if self.ipv6.router_known && mac_is_valid_unicast(&self.ipv6.router_mac) {
            Some(self.ipv6.router_mac)
        } else {
            None
        }
    }

    #[inline(never)]
    fn tls_post_handle_slot(
        &mut self,
        idx: usize,
        status: u16,
        planned: bool,
        hs_started: bool,
        hs_resumed: bool,
        meta: TxMeta,
    )
        requires
            idx < TLS_POOL_SIZE,
            old(self).tcp0.wf(),
            old(self).tcp1.wf(),
            old(self).active_tx_slot < TLS_POOL_SIZE,
            old(self).ipv6.wf(),
            forall|j: int| 0 <= j < TLS_POOL_SIZE ==> (#[trigger] old(self).tls@[j]).wf(),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_conn_meta_matches(&#[trigger] old(self).conn_meta@[j], &old(self).tls@[j]),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_bit_pair_set(old(self).active_lo, old(self).active_hi, j)
                        == spec_conn_active(&#[trigger] old(self).tls@[j]),
            forall|j: int|
                0 <= j < TLS_POOL_SIZE && j != idx as int
                    ==> spec_bit_pair_set(old(self).tx_pending_lo, old(self).tx_pending_hi, j)
                        == spec_conn_tx_pending(&#[trigger] old(self).tls@[j]),
        ensures
            final(self).wf(),
    {
        self.last_tx_meta = meta;
        if hs_started {
            if self.tls_handshakes_started < 0xffff_ffff_ffff_ffff {
                self.tls_handshakes_started += 1;
            } else {
                self.tls_handshakes_started = 0;
            }
        }
        if hs_resumed {
            if self.tls_resumptions_served < 0xffff_ffff_ffff_ffff {
                self.tls_resumptions_served += 1;
            }
        }
        if planned {
            self.last_https_status = status;
            if self.https_requests_served < 0xffff_ffff_ffff_ffff {
                self.https_requests_served += 1;
            }
        }
        self.sync_conn_meta(idx);
        // Only seed `active_tx_slot` when the current RR quantum is exhausted so an active
        // low-index slot cannot starve high-index slots under sustained load.
        if self.tx_rr_quantum == 0 && self.is_tx_pending_mask(idx) {
            self.active_tx_slot = idx;
            self.tx_rr_quantum = if meta.is_gso() {
                0
            } else {
                TX_RR_QUANTUM_MAX - 1
            };
        }
    }

    fn tls_handle_slot<'a>(
        &mut self,
        idx: usize,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        assert((self.tls@[idx as int]).wf());
        let ip_id = self.next_ip_id();
        let ticket_epoch_secs: u32 = (self.syn_cookie_epoch & 0x03ff_ffff) << 6;
        let hw_offloads = self.tx_offload_flags;
        let mut meta = TxMeta::plain();
        let (r, planned, hs_started, hs_resumed) = self.tls[idx].handle_segment_ex(
            content,
            tls_cfg,
            ticket_epoch_secs,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            seg,
            tx,
            hw_offloads,
            &mut meta,
        );
        let status = self.tls[idx].resp_status;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        match r {
            Some(n) => {
                self.tls_post_handle_slot(idx, status, planned, hs_started, hs_resumed, meta);
                Some(n)
            }
            None => {
                self.tls_post_handle_slot(idx, status, planned, hs_started, hs_resumed, meta);
                None
            }
        }
    }

    fn tls_poll_tx_slot<'a>(
        &mut self,
        idx: usize,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(self).tx_rr_quantum == old(self).tx_rr_quantum,
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let hw_offloads = self.tx_offload_flags;
        let mut meta = TxMeta::plain();
        let r = self.tls[idx].poll_tx_ex(content, my_mac, my_ip, ip_id, tx, hw_offloads, &mut meta);
        self.last_tx_meta = meta;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        r
    }

    #[inline(always)]
    fn tls_emit_retransmit_slot<'a>(
        &mut self,
        idx: usize,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let hw_offloads = self.tx_offload_flags;
        let mut meta = TxMeta::plain();
        if let Some(n) = self.tls[idx].emit_retransmit_ex(
            content,
            my_mac,
            my_ip,
            ip_id,
            tx,
            hw_offloads,
            &mut meta,
        ) {
            self.last_tx_meta = meta;
            proof {
                assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                    if j != idx as int {
                        assert((old(self).tls@[j]).wf());
                    }
                }
            }
            self.sync_conn_meta(idx);
            if self.tx_rr_quantum == 0 && self.is_tx_pending_mask(idx) {
                self.active_tx_slot = idx;
                self.tx_rr_quantum = if meta.is_gso() {
                    0
                } else {
                    TX_RR_QUANTUM_MAX - 1
                };
            }
            return Some(n);
        }
        self.last_tx_meta = TxMeta::plain();
        let fin_r = self.tls[idx].emit_last_ack_fin(my_mac, my_ip, ip_id, tx);
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        fin_r
    }

    #[inline(never)]
    fn tls_tick_idle_slot(&mut self, idx: usize)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        if idx >= TLS_POOL_SIZE {
            return;
        }
        assert((self.tls@[idx as int]).wf());
        self.tls[idx].tick_idle();
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
    }

    /// Close and zeroize all 128 TLS connection slots and the SYN-cookie secret in this `NetState`.
    pub fn zeroize_secrets(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        zeroize_32(&mut self.isn_secret);
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - i,
        {
            self.tls_close_slot(i);
            i += 1;
        }
    }

    #[inline]
    fn next_ip_id(&mut self) -> (id: u16)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.ip_id = if self.ip_id == 0xffff { 1 } else { self.ip_id + 1 };
        self.ip_id
    }

    /// Write a DHCP DISCOVER frame into `tx`.
    pub fn write_discover(&self, tx: &mut [u8]) -> (n: usize)
        requires
            old(tx)@.len() >= DHCP_TX_FRAME_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n == DHCP_TX_FRAME_LEN,
            n <= final(tx)@.len(),
    {
        let zero = [0u8, 0, 0, 0];
        write_dhcp_client_frame(tx, &self.mac, self.xid, DHCP_DISCOVER, &zero, &zero)
    }

    /// Resend DHCP_REQUEST when in PHASE_REQUESTING or DHCP_DISCOVER when in PHASE_DISCOVERING.
    pub fn write_dhcp_retry(&self, tx: &mut [u8]) -> (r: Option<usize>)
        requires
            old(tx)@.len() >= DHCP_TX_FRAME_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n == DHCP_TX_FRAME_LEN && n <= final(tx)@.len(),
    {
        if self.phase == PHASE_DISCOVERING {
            Some(self.write_discover(tx))
        } else if self.phase == PHASE_REQUESTING {
            let n = write_dhcp_client_frame(
                tx,
                &self.mac,
                self.xid,
                DHCP_REQUEST,
                &self.ip,
                &self.server_id,
            );
            Some(n)
        } else {
            None
        }
    }

    /// Write an RFC 2131 `RENEWING` (unicast to `server_id` via `router_mac`) or `REBINDING`
    /// (broadcast) `DHCPREQUEST` frame while in `PHASE_BOUND`.
    pub fn write_dhcp_renew(&mut self, tx: &mut [u8], rebind: bool) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= DHCP_TX_FRAME_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n == DHCP_TX_FRAME_LEN && n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        let zero_ip = [0u8, 0, 0, 0];
        if self.phase != PHASE_BOUND || ipv4_eq(&self.ip, &zero_ip) {
            return None;
        }
        let ip_id = self.next_ip_id();
        let use_bcast = rebind || !self.router_mac_known || ipv4_eq(&self.server_id, &zero_ip);
        let (dst_mac, dst_ip) = if use_bcast {
            ([0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff], [255u8, 255, 255, 255])
        } else {
            (self.router_mac, self.server_id)
        };
        let n = write_dhcp_renew_frame(
            tx,
            &dst_mac,
            &self.mac,
            &self.ip,
            &dst_ip,
            self.xid,
            ip_id,
            use_bcast,
        );
        Some(n)
    }

    /// Write an ARP Request for `self.router` into `tx`.
    pub fn write_router_arp_request(&self, tx: &mut [u8]) -> (n: usize)
        requires
            old(tx)@.len() >= ARP_FRAME_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n == ARP_FRAME_LEN,
            n <= final(tx)@.len(),
    {
        let bcast = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
        let zero_mac = [0u8, 0, 0, 0, 0, 0];
        write_arp_frame(
            tx,
            &bcast,
            &self.mac,
            ARP_OP_REQUEST,
            &self.mac,
            &self.ip,
            &zero_mac,
            &self.router,
        )
    }

    /// Write an ICMP Echo Request to `self.router` (requires `router_mac_known`).
    pub fn write_router_ping(&mut self, tx: &mut [u8], ident: u16, seq: u16, payload: &[u8]) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        if !self.router_mac_known {
            return None;
        }
        self.ip_id = if self.ip_id == 0xffff { 1 } else { self.ip_id + 1 };
        write_icmp_echo_request_frame(
            tx,
            &self.router_mac,
            &self.mac,
            &self.ip,
            &self.router,
            self.ip_id,
            ident,
            seq,
            payload,
        )
    }

    #[inline(never)]
    fn handle_dhcp_bound_ack(
        &mut self,
        ip_src: &[u8; 4],
        lease: &DhcpLease,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let zero_ip = [0u8, 0, 0, 0];
        if !is_valid_unicast_ipv4(ip_src)
            || !ipv4_eq(&lease.yiaddr, &self.ip)
            || ipv4_eq(&lease.router, &zero_ip)
        {
            return None;
        }
        if !ipv4_eq(&self.server_id, &zero_ip)
            && !ipv4_eq(ip_src, &self.server_id)
            && !ipv4_eq(&lease.server_id, &self.server_id)
            && !(ipv4_eq(&lease.router, &self.router) && ipv4_eq(&lease.dns, &self.dns))
        {
            return None;
        }
        if !ipv4_eq(&lease.server_id, &zero_ip) {
            self.server_id = lease.server_id;
        }
        self.subnet_mask = lease.subnet_mask;
        self.dns = lease.dns;
        self.mtu = lease.mtu;
        self.dhcp_lease_secs = lease.lease_secs;
        self.dhcp_lease_gen = if self.dhcp_lease_gen == 0xff {
            0
        } else {
            self.dhcp_lease_gen + 1
        };
        if !ipv4_eq(&lease.router, &self.router) {
            self.router = lease.router;
            self.router_mac_known = false;
            let n = self.write_router_arp_request(tx);
            return Some(n);
        }
        None
    }

    /// Handle an incoming IPv6 Ethernet frame (NDP NS/RA, ICMPv6 Echo Request, DHCPv6).
    #[inline(never)]
    fn handle_ipv6_frame(&mut self, rx: &[u8], tx: &mut [u8]) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let n = self.handle_ipv6_frame_len(rx, tx);
        if n > 0 && n <= MIN_TX_BUF_LEN {
            Some(n)
        } else {
            None
        }
    }

    #[inline(never)]
    fn handle_ipv6_frame_len(&mut self, rx: &[u8], tx: &mut [u8]) -> (r: usize)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r <= final(tx)@.len(),
    {
        if rx.len() < ETH_HDR_LEN + IPV6_HDR_LEN {
            return 0;
        }
        let Some(eth) = EthFrame::parse(rx) else {
            return 0;
        };
        if eth.ethertype != ETHERTYPE_IPV6 {
            return 0;
        }
        let Some(ip) = Ipv6Packet::parse(eth.payload) else {
            return 0;
        };
        let is_unicast_dst = mac_eq(&eth.dst_mac, &self.mac);
        let is_mcast_v6_dst = eth.dst_mac[0] == 0x33 && eth.dst_mac[1] == 0x33;
        if !is_unicast_dst && !is_mcast_v6_dst {
            return 0;
        }

        if ip.next_header == IPV6_PROTO_ICMPV6 && ip.payload.len() >= 1 {
            let itype = ip.payload[0];
            if itype == ICMPV6_TYPE_NS {
                let my_mac = self.mac;
                let r = handle_icmpv6_ns(&self.ipv6, &eth.src_mac, &my_mac, &ip, tx);
                if let Some(n) = r {
                    if self.ipv6.ndp_na_sent < 0xffff_ffff_ffff_ffff {
                        self.ipv6.ndp_na_sent += 1;
                    }
                    return n;
                }
                return 0;
            }
            if itype == ICMPV6_TYPE_RA {
                apply_icmpv6_ra(&mut self.ipv6, &ip);
                return 0;
            }
            if itype == ICMPV6_TYPE_ECHO_REQUEST {
                // Strictly require unicast L2 dst/src and scope parity for Echo.
                if !is_unicast_dst
                    || !mac_is_valid_unicast(&eth.src_mac)
                    || !is_valid_unicast_ipv6(&ip.src)
                    || !self.ipv6.owns_local_ip(&ip.dst)
                    || is_link_local_ipv6(&ip.src) != is_link_local_ipv6(&ip.dst)
                {
                    return 0;
                }
                let Some(echo) = Icmpv6Echo::parse_request(&ip) else {
                    return 0;
                };
                let r = write_icmpv6_echo_reply_frame(
                    tx,
                    &eth.src_mac,
                    &self.mac,
                    &ip.dst,
                    &ip.src,
                    &echo,
                );
                if let Some(n) = r {
                    if self.ipv6.icmpv6_echo_replies_sent < 0xffff_ffff_ffff_ffff {
                        self.ipv6.icmpv6_echo_replies_sent += 1;
                    }
                    return n;
                }
                return 0;
            }
            return 0;
        }

        if ip.next_header == IPV4_PROTO_UDP {
            // Strictly require unicast L2 dst/src and link-local destination for DHCPv6.
            if !is_unicast_dst
                || !mac_is_valid_unicast(&eth.src_mac)
                || !is_link_local_ipv6(&ip.src)
                || !ipv6_eq(&ip.dst, &self.ipv6.ll)
            {
                return 0;
            }
            return self.handle_dhcpv6_udp(&ip, tx).unwrap_or(0);
        }
        0
    }

    #[inline(never)]
    fn handle_dhcpv6_udp(
        &mut self,
        ip: &Ipv6Packet<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            ip.payload@.len() <= 0xffff,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if ip.payload.len() < UDP_HDR_LEN {
            return None;
        }
        let Some(udp) = UdpPacket::parse(ip.payload) else {
            return None;
        };
        if udp.src_port != DHCPV6_SERVER_PORT || udp.dst_port != DHCPV6_CLIENT_PORT {
            return None;
        }
        if !udp_ipv6_checksum_valid(&ip.src, &ip.dst, ip.payload) {
            return None;
        }
        let mut lease = Dhcpv6Lease::zeroed();
        if !parse_dhcpv6_reply_into(udp.payload, &self.ipv6.xid, &self.mac, &mut lease) {
            return None;
        }
        if lease.server_duid_len == 0 || lease.server_duid_len > 64 {
            return None;
        }
        if lease.msg_type == DHCPV6_ADVERTISE && self.ipv6.phase == IPV6_PHASE_DISCOVERING {
            self.ipv6.addr = lease.addr;
            self.ipv6.server_duid = lease.server_duid;
            self.ipv6.server_duid_len = lease.server_duid_len;
            self.ipv6.phase = IPV6_PHASE_REQUESTING;
            let sid_len = lease.server_duid_len;
            return write_dhcpv6_client_frame(
                tx,
                &self.mac,
                &self.ipv6.ll,
                &self.ipv6.xid,
                DHCPV6_REQUEST,
                &self.ipv6.server_duid[..sid_len],
                Some(&self.ipv6.addr),
            );
        }
        if lease.msg_type == DHCPV6_REPLY
            && (self.ipv6.phase == IPV6_PHASE_REQUESTING
                || self.ipv6.phase == IPV6_PHASE_BOUND)
        {
            if self.ipv6.phase == IPV6_PHASE_BOUND
                && self.ipv6.addr_valid
                && !ipv6_eq(&lease.addr, &self.ipv6.addr)
            {
                return None;
            }
            self.ipv6.addr = lease.addr;
            self.ipv6.addr_valid = true;
            self.ipv6.server_duid = lease.server_duid;
            self.ipv6.server_duid_len = lease.server_duid_len;
            self.ipv6.t1_secs = lease.t1_secs;
            self.ipv6.t2_secs = lease.t2_secs;
            self.ipv6.valid_secs = lease.valid_secs;
            self.ipv6.lease_gen = if self.ipv6.lease_gen == 0xff {
                0
            } else {
                self.ipv6.lease_gen + 1
            };
            self.ipv6.phase = IPV6_PHASE_BOUND;
        }
        None
    }

    #[inline(never)]
    fn handle_https_v6_frame<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        eth: &EthFrame<'_>,
        ip: &Ipv6Packet<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            ip.payload@.len() <= 0xffff,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if !mac_eq(&eth.dst_mac, &self.mac)
            || !mac_is_valid_unicast(&eth.src_mac)
            || !is_valid_unicast_ipv6(&ip.src)
            || !self.ipv6.owns_local_ip(&ip.dst)
            || is_link_local_ipv6(&ip.src) != is_link_local_ipv6(&ip.dst)
        {
            return None;
        }
        if !tcp_ipv6_checksum_valid(&ip.src, &ip.dst, ip.payload) {
            return None;
        }
        let Some(seg) = TcpSegment::parse(ip.payload) else {
            return None;
        };
        if seg.dst_port != HTTPS_PORT || (seg.flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST) {
            return None;
        }
        let Some(reply_mac) = self.resolve_reply_mac_v6(&eth.src_mac, &ip.src) else {
            return None;
        };
        let my_mac = self.mac;
        let my_ip = self.ip;
        let local_ip6 = ip.dst;

        if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
            if let Some(idx) = self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port) {
                if !self.tls_slot(idx).is_reclaimable() {
                    return self.tls_handle_slot(
                        idx,
                        content,
                        tls_cfg,
                        &reply_mac,
                        &my_mac,
                        &my_ip,
                        &seg,
                        tx,
                    );
                }
                self.tls_close_slot(idx);
            }
            let (syn_mss, syn_wscale_opt) = TcpSegment::parse_syn_options(ip.payload, true);
            let data6 = encode_syn_cookie_data6(syn_mss, syn_wscale_opt, true);
            let cookie = compute_syn_cookie_v6(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &local_ip6,
                seg.dst_port,
                seg.seq,
                self.syn_cookie_epoch,
                data6,
            );
            let n = if syn_wscale_opt.is_some() {
                TlsTcpConn::write_syn_ack_frame_wscale(
                    tx,
                    &reply_mac,
                    &my_mac,
                    &my_ip,
                    &self.router,
                    true,
                    &local_ip6,
                    &ip.src,
                    0,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            } else {
                TlsTcpConn::write_syn_ack_frame_no_wscale(
                    tx,
                    &reply_mac,
                    &my_mac,
                    &my_ip,
                    &self.router,
                    true,
                    &local_ip6,
                    &ip.src,
                    0,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            };
            return Some(n);
        }

        if let Some(idx) = self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port) {
            return self.tls_handle_slot(
                idx,
                content,
                tls_cfg,
                &reply_mac,
                &my_mac,
                &my_ip,
                &seg,
                tx,
            );
        }

        if (seg.flags & TCP_ACK) != 0 && (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) == 0 {
            let client_isn = seq_sub(seg.seq, 1);
            let cookie = seq_sub(seg.ack, 1);
            if verify_syn_cookie_v6(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &local_ip6,
                seg.dst_port,
                client_isn,
                cookie,
                self.syn_cookie_epoch,
            ) {
                if let Some(raw_idx) = self.find_allocatable_tls_slot_for_ip6(&ip.src) {
                    let idx = raw_idx % TLS_POOL_SIZE;
                    self.tls_accept_cookie_slot_v6(
                        idx,
                        &reply_mac,
                        &ip.src,
                        &local_ip6,
                        seg.src_port,
                        seg.dst_port,
                        cookie,
                        seg.seq,
                        seg.window,
                    );
                    return self.tls_handle_slot(
                        idx,
                        content,
                        tls_cfg,
                        &reply_mac,
                        &my_mac,
                        &my_ip,
                        &seg,
                        tx,
                    );
                }
                return None;
            }
        }
        write_closed_rst_reply_v6(
            tx,
            &eth.dst_mac,
            &reply_mac,
            &my_mac,
            &local_ip6,
            &ip.src,
            &seg,
        )
    }

    /// Process one incoming Ethernet frame `rx` (DHCP + ARP + ICMP + IPv6 NDP/Echo/DHCPv6)
    /// and optionally write a response frame into `tx`.
    pub fn handle_frame(&mut self, rx: &[u8], tx: &mut [u8]) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype == ETHERTYPE_IPV6 {
            return self.handle_ipv6_frame(rx, tx);
        }
        self.handle_frame_v4(rx, tx)
    }

    #[inline(never)]
    fn handle_frame_v4(&mut self, rx: &[u8], tx: &mut [u8]) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
        if !mac_eq(&eth.dst_mac, &self.mac) && !mac_eq(&eth.dst_mac, &bcast_mac) {
            return None;
        }

        let zero_ip = [0u8, 0, 0, 0];
        let zero_mac = [0u8, 0, 0, 0, 0, 0];
        if eth.ethertype == ETHERTYPE_ARP {
            let Some(arp) = ArpPacket::parse(eth.payload) else {
                return None;
            };
            if self.phase == PHASE_BOUND
                && !ipv4_eq(&self.router, &zero_ip)
                && ipv4_eq(&arp.spa, &self.router)
                && (arp.sha[0] & 1u8) == 0
                && !mac_eq(&arp.sha, &zero_mac)
            {
                self.router_mac = arp.sha;
                self.router_mac_known = true;
            }
            if arp.oper == ARP_OP_REQUEST && self.phase == PHASE_BOUND && ipv4_eq(&arp.tpa, &self.ip) {
                if self.arp_replies_sent < 0xffff_ffff_ffff_ffff {
                    self.arp_replies_sent += 1;
                }
                if rx.len() < ARP_FRAME_LEN {
                    return None;
                }
                let my_mac = self.mac;
                let my_ip = self.ip;
                write_arp_reply_into(tx, rx, &my_mac, &my_ip);
                return Some(ARP_FRAME_LEN);
            }
            return None;
        }

        if eth.ethertype != ETHERTYPE_IPV4 {
            return None;
        }
        let Some(ip) = Ipv4Packet::parse(eth.payload) else {
            return None;
        };
        if self.phase == PHASE_BOUND
            && !self.router_mac_known
            && !ipv4_eq(&self.router, &zero_ip)
            && ipv4_eq(&ip.src, &self.router)
            && (eth.src_mac[0] & 1u8) == 0
            && !mac_eq(&eth.src_mac, &zero_mac)
        {
            self.router_mac = eth.src_mac;
            self.router_mac_known = true;
        }

        if ip.proto == IPV4_PROTO_UDP {
            if !udp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload) {
                return None;
            }
            let Some(udp) = UdpPacket::parse(ip.payload) else {
                return None;
            };
            if udp.src_port == DHCP_SERVER_PORT && udp.dst_port == DHCP_CLIENT_PORT {
                let Some(lease) = parse_dhcp_reply(udp.payload, self.xid, &self.mac) else {
                    return None;
                };
                if lease.msg_type == DHCP_OFFER && self.phase == PHASE_DISCOVERING {
                    self.ip = lease.yiaddr;
                    self.server_id = lease.server_id;
                    self.subnet_mask = lease.subnet_mask;
                    self.router = lease.router;
                    self.dns = lease.dns;
                    self.mtu = lease.mtu;
                    self.phase = PHASE_REQUESTING;
                    let n = write_dhcp_client_frame(
                        tx,
                        &self.mac,
                        self.xid,
                        DHCP_REQUEST,
                        &lease.yiaddr,
                        &lease.server_id,
                    );
                    return Some(n);
                }
                if lease.msg_type == DHCP_ACK
                    && self.phase == PHASE_REQUESTING
                    && !ipv4_eq(&lease.router, &zero_ip)
                {
                    self.ip = lease.yiaddr;
                    self.server_id = lease.server_id;
                    self.subnet_mask = lease.subnet_mask;
                    self.router = lease.router;
                    self.router_mac_known = false;
                    self.dns = lease.dns;
                    self.mtu = lease.mtu;
                    self.dhcp_lease_secs = lease.lease_secs;
                    self.dhcp_lease_gen = if self.dhcp_lease_gen == 0xff {
                        0
                    } else {
                        self.dhcp_lease_gen + 1
                    };
                    self.phase = PHASE_BOUND;
                    if ipv4_eq(&ip.src, &self.router)
                        && (eth.src_mac[0] & 1u8) == 0
                        && !mac_eq(&eth.src_mac, &zero_mac)
                    {
                        self.router_mac = eth.src_mac;
                        self.router_mac_known = true;
                    } else if !ipv4_eq(&self.router, &zero_ip) && !self.router_mac_known {
                        let n = self.write_router_arp_request(tx);
                        return Some(n);
                    }
                    return None;
                }
                if lease.msg_type == DHCP_ACK && self.phase == PHASE_BOUND {
                    return self.handle_dhcp_bound_ack(&ip.src, &lease, tx);
                }
            }
            return None;
        }

        if ip.proto == IPV4_PROTO_ICMP && self.phase == PHASE_BOUND && ipv4_eq(&ip.dst, &self.ip) {
            if ip.payload.len() >= ICMP_HDR_LEN
                && ip.payload.len() <= 0xffff
                && ip.payload[0] == ICMP_TYPE_ECHO_REPLY
                && ip.payload[1] == 0
                && internet_checksum(ip.payload) == 0
            {
                if self.icmp_echo_replies_rcvd < 0xffff_ffff_ffff_ffff {
                    self.icmp_echo_replies_rcvd += 1;
                }
                return None;
            }
            if let Some(echo) = IcmpEcho::parse_request(ip.payload) {
                if !mac_eq(&eth.dst_mac, &self.mac)
                    || (eth.src_mac[0] & 1u8) != 0
                    || !is_valid_unicast_ipv4(&ip.src)
                {
                    return None;
                }
                self.ip_id = if self.ip_id == 0xffff { 1 } else { self.ip_id + 1 };
                let r = write_icmp_echo_reply_frame(
                    tx,
                    &eth.src_mac,
                    &self.mac,
                    &self.ip,
                    &ip.src,
                    self.ip_id,
                    &echo,
                );
                if r.is_some() && self.icmp_echo_replies_sent < 0xffff_ffff_ffff_ffff {
                    self.icmp_echo_replies_sent += 1;
                }
                return r;
            }
        }
        None
    }

    #[inline(never)]
    fn handle_http_tcp_segment<'a>(
        &mut self,
        content: &Content<'a>,
        eth_dst_mac: &[u8; 6],
        eth_src_mac: &[u8; 6],
        peer_ip: &[u8; 4],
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
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
            if self.tcp0.matches_peer(peer_ip, seg.src_port, seg.dst_port)
                && !self.tcp0.is_reclaimable()
            {
                return self.tcp0.handle_segment(
                    content,
                    eth_src_mac,
                    &my_mac,
                    &my_ip,
                    ip_id,
                    seg,
                    tx,
                );
            }
            if self.tcp1.matches_peer(peer_ip, seg.src_port, seg.dst_port)
                && !self.tcp1.is_reclaimable()
            {
                return self.tcp1.handle_segment(
                    content,
                    eth_src_mac,
                    &my_mac,
                    &my_ip,
                    ip_id,
                    seg,
                    tx,
                );
            }
            let http_data6 = encode_syn_cookie_data6(TCP_MSS_V4 as u16, None, false);
            let iss = compute_syn_cookie(
                &self.isn_secret,
                peer_ip,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                seg.seq,
                seq_add(self.syn_cookie_epoch, ip_id as u32),
                http_data6,
            );
            if self.tcp0.matches_peer(peer_ip, seg.src_port, seg.dst_port)
                || self.tcp0.is_reclaimable()
            {
                let n = self.tcp0.accept_syn(
                    eth_src_mac,
                    peer_ip,
                    seg.src_port,
                    seg.dst_port,
                    seg.seq,
                    iss,
                    &my_mac,
                    &my_ip,
                    ip_id,
                    tx,
                );
                self.tcp0.peer_wnd = seg.window;
                return Some(n);
            } else if self.tcp1.is_reclaimable() {
                let n = self.tcp1.accept_syn(
                    eth_src_mac,
                    peer_ip,
                    seg.src_port,
                    seg.dst_port,
                    seg.seq,
                    iss,
                    &my_mac,
                    &my_ip,
                    ip_id,
                    tx,
                );
                self.tcp1.peer_wnd = seg.window;
                return Some(n);
            }
            return None;
        }

        if self.tcp0.matches_peer(peer_ip, seg.src_port, seg.dst_port) {
            let r = self.tcp0.handle_segment(
                content,
                eth_src_mac,
                &my_mac,
                &my_ip,
                ip_id,
                seg,
                tx,
            );
            if (self.tcp0.last_seg_flags & 1) != 0 {
                self.last_http_status = self.tcp0.resp_status;
                if self.http_requests_served < 0xffff_ffff_ffff_ffff {
                    self.http_requests_served += 1;
                }
            }
            return r;
        }

        if self.tcp1.matches_peer(peer_ip, seg.src_port, seg.dst_port) {
            let r = self.tcp1.handle_segment(
                content,
                eth_src_mac,
                &my_mac,
                &my_ip,
                ip_id,
                seg,
                tx,
            );
            if (self.tcp1.last_seg_flags & 1) != 0 {
                self.last_http_status = self.tcp1.resp_status;
                if self.http_requests_served < 0xffff_ffff_ffff_ffff {
                    self.http_requests_served += 1;
                }
            }
            return r;
        }
        write_closed_rst_reply(
            tx,
            eth_dst_mac,
            eth_src_mac,
            &my_mac,
            &my_ip,
            peer_ip,
            ip_id,
            seg,
        )
    }

    /// Process one incoming Ethernet frame `rx` including TCP + HTTP/1.1 serving on port 80.
    pub fn handle_frame_http<'a>(
        &mut self,
        content: &Content<'a>,
        rx: &[u8],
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
        self.last_tx_meta = TxMeta::plain();
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
        if !mac_eq(&eth.dst_mac, &self.mac) && !mac_eq(&eth.dst_mac, &bcast_mac) {
            return None;
        }
        if eth.ethertype == ETHERTYPE_IPV4 {
            if let Some(ip) = Ipv4Packet::parse(eth.payload) {
                if self.phase == PHASE_BOUND
                    && !self.router_mac_known
                    && ipv4_eq(&ip.src, &self.router)
                    && !mac_eq(&eth.src_mac, &bcast_mac)
                {
                    self.router_mac = eth.src_mac;
                    self.router_mac_known = true;
                }
                if ip.proto == IPV4_PROTO_TCP
                    && self.phase == PHASE_BOUND
                    && ipv4_eq(&ip.dst, &self.ip)
                {
                    if !self.allow_plaintext_http {
                        return None;
                    }
                    if !tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload) {
                        return None;
                    }
                    let Some(seg) = TcpSegment::parse(ip.payload) else {
                        return None;
                    };
                    if seg.dst_port != HTTP_PORT {
                        return None;
                    }
                    return self.handle_http_tcp_segment(
                        content,
                        &eth.dst_mac,
                        &eth.src_mac,
                        &ip.src,
                        &seg,
                        tx,
                    );
                }
            }
        }
        self.handle_frame_v4(rx, tx)
    }

    #[inline(never)]
    /// @ct_contract(id = ServerHandleDhcpv6, dae(self), globals(LIVE_NET), len(rx = 54..=2048, tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_dhcpv6_frame(
        &mut self,
        rx: &[u8],
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            rx@.len() >= ETH_HDR_LEN + IPV6_HDR_LEN,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV6 {
            return None;
        }
        let Some(ip) = Ipv6Packet::parse(eth.payload) else {
            return None;
        };
        if ip.next_header != IPV4_PROTO_UDP
            || !mac_eq(&eth.dst_mac, &self.mac)
            || !mac_is_valid_unicast(&eth.src_mac)
            || !is_link_local_ipv6(&ip.src)
            || !ipv6_eq(&ip.dst, &self.ipv6.ll)
        {
            return None;
        }
        self.handle_dhcpv6_udp(&ip, tx)
    }

    #[inline(never)]
    /// @ct_contract(id = ServerHandleV6Control, dae(self), globals(LIVE_NET), len(rx = 54..=2048), tx_modes(tx, sink_pub_secret), dae_len(tx = 16352), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_ipv6_control_frame(
        &mut self,
        rx: &[u8],
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            rx@.len() >= ETH_HDR_LEN + IPV6_HDR_LEN,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV6 {
            return None;
        }
        let Some(ip) = Ipv6Packet::parse(eth.payload) else {
            return None;
        };
        let is_unicast_dst = mac_eq(&eth.dst_mac, &self.mac);
        let is_mcast_v6_dst = eth.dst_mac[0] == 0x33 && eth.dst_mac[1] == 0x33;
        if !is_unicast_dst && !is_mcast_v6_dst {
            return None;
        }
        if ip.next_header == IPV6_PROTO_ICMPV6 && ip.payload.len() >= 1 {
            let itype = ip.payload[0];
            if itype == ICMPV6_TYPE_NS {
                let my_mac = self.mac;
                if let Some(n) = handle_icmpv6_ns(&self.ipv6, &eth.src_mac, &my_mac, &ip, tx) {
                    self.ipv6.ndp_na_sent = self.ipv6.ndp_na_sent.wrapping_add(1);
                    return Some(n);
                }
                return None;
            }
            if itype == ICMPV6_TYPE_RA {
                apply_icmpv6_ra(&mut self.ipv6, &ip);
                return None;
            }
            if itype == ICMPV6_TYPE_ECHO_REQUEST {
                if !is_unicast_dst
                    || !mac_is_valid_unicast(&eth.src_mac)
                    || !is_valid_unicast_ipv6(&ip.src)
                    || !self.ipv6.owns_local_ip(&ip.dst)
                    || is_link_local_ipv6(&ip.src) != is_link_local_ipv6(&ip.dst)
                {
                    return None;
                }
                if let Some(echo) = Icmpv6Echo::parse_request(&ip) {
                    if let Some(n) = write_icmpv6_echo_reply_frame(
                        tx,
                        &eth.src_mac,
                        &self.mac,
                        &ip.dst,
                        &ip.src,
                        &echo,
                    ) {
                        self.ipv6.icmpv6_echo_replies_sent =
                            self.ipv6.icmpv6_echo_replies_sent.wrapping_add(1);
                        return Some(n);
                    }
                }
                return None;
            }
            return None;
        }
        None
    }

    #[inline(never)]
    /// @ct_contract(id = ServerHandleFrameV6, dae(self), content, globals(LIVE_NET, LIVE_TLS_CFG), static_arg(tls_cfg = tls_cfg), len(rx = 14..=2048, tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_frame_v6_https<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        rx: &[u8],
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            rx@.len() >= ETH_HDR_LEN,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        if rx.len() < ETH_HDR_LEN + IPV6_HDR_LEN {
            return None;
        }
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV6 {
            return None;
        }
        let Some(ip) = Ipv6Packet::parse(eth.payload) else {
            return None;
        };
        if ip.next_header == IPV4_PROTO_TCP {
            return self.handle_https_v6_frame(content, tls_cfg, &eth, &ip, tx);
        }
        if ip.next_header == IPV4_PROTO_UDP {
            return self.handle_dhcpv6_frame(rx, tx);
        }
        self.handle_ipv6_control_frame(rx, tx)
    }

    #[inline(never)]
    /// @ct_contract(id = ServerHandleFrameV4, dae(self), content, globals(LIVE_NET, LIVE_TLS_CFG), static_arg(tls_cfg = tls_cfg), len(rx = 54..=2048, tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    fn handle_https_v4_frame<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        rx: &[u8],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV4 {
            return None;
        }
        let Some(ip) = Ipv4Packet::parse(eth.payload) else {
            return None;
        };
        if ip.proto != IPV4_PROTO_TCP
            || self.phase != PHASE_BOUND
            || !ipv4_eq(&ip.dst, &self.ip)
            || !tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
        {
            return None;
        }
        let Some(seg) = TcpSegment::parse(ip.payload) else {
            return None;
        };
        if seg.dst_port != HTTPS_PORT {
            return None;
        }
        let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
        if !self.router_mac_known
            && ipv4_eq(&ip.src, &self.router)
            && !mac_eq(&eth.src_mac, &bcast_mac)
        {
            self.router_mac = eth.src_mac;
            self.router_mac_known = true;
        }
        let my_mac = self.mac;
        let my_ip = self.ip;

        if (seg.flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST)
            || !mac_eq(&eth.dst_mac, &self.mac)
            || (eth.src_mac[0] & 1u8) != 0
            || !is_valid_unicast_ipv4(&ip.src)
        {
            return None;
        }

        if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
            if let Some(idx) = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port) {
                if !self.tls_slot(idx).is_reclaimable() {
                    return self.tls_handle_slot(
                        idx,
                        content,
                        tls_cfg,
                        &eth.src_mac,
                        &my_mac,
                        &my_ip,
                        &seg,
                        tx,
                    );
                }
                self.tls_close_slot(idx);
            }
            let (syn_mss, syn_wscale_opt) = TcpSegment::parse_syn_options(ip.payload, false);
            let data6 = encode_syn_cookie_data6(syn_mss, syn_wscale_opt, false);
            let cookie = compute_syn_cookie(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                seg.seq,
                self.syn_cookie_epoch,
                data6,
            );
            let n = if syn_wscale_opt.is_some() {
                TlsTcpConn::write_syn_ack_frame_wscale(
                    tx,
                    &eth.src_mac,
                    &my_mac,
                    &my_ip,
                    &ip.src,
                    false,
                    &self.ipv6.ll,
                    &self.ipv6.addr,
                    ip_id,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            } else {
                TlsTcpConn::write_syn_ack_frame_no_wscale(
                    tx,
                    &eth.src_mac,
                    &my_mac,
                    &my_ip,
                    &ip.src,
                    false,
                    &self.ipv6.ll,
                    &self.ipv6.addr,
                    ip_id,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            };
            return Some(n);
        }

        if let Some(idx) = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port) {
            return self.tls_handle_slot(
                idx,
                content,
                tls_cfg,
                &eth.src_mac,
                &my_mac,
                &my_ip,
                &seg,
                tx,
            );
        }

        if (seg.flags & TCP_ACK) != 0 && (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) == 0 {
            let client_isn = seq_sub(seg.seq, 1);
            let cookie = seq_sub(seg.ack, 1);
            if verify_syn_cookie(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                client_isn,
                cookie,
                self.syn_cookie_epoch,
            ) {
                if let Some(raw_idx) = self.find_allocatable_tls_slot_for_ip(&ip.src) {
                    let idx = raw_idx % TLS_POOL_SIZE;
                    self.tls_accept_cookie_slot(
                        idx,
                        &eth.src_mac,
                        &ip.src,
                        seg.src_port,
                        seg.dst_port,
                        cookie,
                        seg.seq,
                        seg.window,
                    );
                    return self.tls_handle_slot(
                        idx,
                        content,
                        tls_cfg,
                        &eth.src_mac,
                        &my_mac,
                        &my_ip,
                        &seg,
                        tx,
                    );
                }
                return None;
            }
        }
        write_closed_rst_reply(
            tx,
            &eth.dst_mac,
            &eth.src_mac,
            &my_mac,
            &my_ip,
            &ip.src,
            ip_id,
            &seg,
        )
    }

    /// Process one incoming Ethernet frame `rx` including TLS 1.3 + HTTPS on port 443
    /// (stateless SHA-256 SYN cookies + 128-slot HTTP/1.1 keep-alive pool) and port 80.
    #[inline(never)]
    /// @ct_contract(id = ServerHandleFrame, dae(self), content, globals(LIVE_NET, LIVE_TLS_CFG), static_arg(tls_cfg = tls_cfg), len(rx = 0..=2048, tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_frame_https<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        rx: &[u8],
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        if rx.len() >= ETH_HDR_LEN && read_u16_be(rx, 12) == ETHERTYPE_IPV6 {
            return self.handle_frame_v6_https(content, tls_cfg, rx, tx);
        }
        if rx.len() >= ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN {
            if let Some(eth) = EthFrame::parse(rx) {
                let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
                if mac_eq(&eth.dst_mac, &self.mac) || mac_eq(&eth.dst_mac, &bcast_mac) {
                    if eth.ethertype == ETHERTYPE_IPV4 {
                        if let Some(ip) = Ipv4Packet::parse(eth.payload) {
                            if ip.proto == IPV4_PROTO_TCP
                                && self.phase == PHASE_BOUND
                                && ipv4_eq(&ip.dst, &self.ip)
                                && ip.payload.len() >= TCP_MIN_HDR_LEN
                                && read_u16_be(ip.payload, 2) == HTTPS_PORT
                            {
                                let ip_id = self.next_ip_id();
                                return self.handle_https_v4_frame(
                                    content, tls_cfg, rx, ip_id, tx,
                                );
                            }
                        }
                    }
                }
            }
        }
        self.handle_frame_http(content, rx, tx)
    }

    /// Emit the next in-flight TCP segment across the 128-slot TLS pool using
    /// `tx_pending_{lo,hi}` bitmasks with fair per-slot RR quantum (`TX_RR_QUANTUM_MAX = 4`
    /// for single-MSS frames, `1` for GSO super-frames) and plaintext HTTP fallback.
    #[inline(never)]
    /// @ct_contract(id = ServerPollTx, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_pub_secret), len(tx = 16352), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn poll_tcp_tx<'a>(&mut self, content: &Content<'a>, tx: &mut [u8]) -> (r: Option<usize>)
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
        self.last_tx_meta = TxMeta::plain();
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        if self.tx_pending_lo != 0 || self.tx_pending_hi != 0 {
            let hint = self.active_tx_slot % TLS_POOL_SIZE;
            if self.tx_rr_quantum > 0 && self.is_tx_pending_mask(hint) {
                if let Some(n) = self.tls_poll_tx_slot(hint, content, &my_mac, &my_ip, ip_id, tx) {
                    if self.last_tx_meta.is_gso() || !self.is_tx_pending_mask(hint) {
                        self.tx_rr_quantum = 0;
                    } else {
                        self.tx_rr_quantum = self.tx_rr_quantum - 1;
                    }
                    return Some(n);
                }
                self.tx_rr_quantum = 0;
            }

            let rr = self.tls_rr % TLS_POOL_SIZE;
            let start_half = rr / 64;
            let start_bit = rr % 64;
            // Strictly circular 3-slice scan from `rr` without wrapping inside `start_half`
            // before visiting the opposite 64-slot half:
            //   slice 0: `(start_half, start_bit..64)`
            //   slice 1: `(1 - start_half, 0..64)`
            //   slice 2: `(start_half, 0..start_bit)`
            let mut slice: usize = 0;
            while slice < 3
                invariant
                    0 <= slice <= 3,
                    start_half < 2,
                    start_bit < 64,
                    rr < TLS_POOL_SIZE,
                    self.wf(),
                    content.wf(),
                    content.bytes().len() <= 0x0800_0000,
                    tx@.len() == old(tx)@.len(),
                    tx@.len() >= MIN_TX_BUF_LEN,
                decreases 3 - slice,
            {
                let half = if slice == 1 {
                    1 - start_half
                } else {
                    start_half
                };
                let mask = if half == 0 {
                    self.tx_pending_lo
                } else {
                    self.tx_pending_hi
                };
                if mask != 0 {
                    let base = half * 64;
                    let lo_bit = if slice == 0 { start_bit } else { 0 };
                    let hi_bit = if slice == 2 { start_bit } else { 64 };
                    let mut bit = lo_bit;
                    while bit < hi_bit
                        invariant
                            lo_bit <= bit <= hi_bit,
                            hi_bit <= 64,
                            half < 2,
                            base == half * 64,
                            self.wf(),
                            content.wf(),
                            content.bytes().len() <= 0x0800_0000,
                            tx@.len() == old(tx)@.len(),
                            tx@.len() >= MIN_TX_BUF_LEN,
                        decreases hi_bit - bit,
                    {
                        if test_bit_u64(mask, bit) {
                            let idx = base + bit;
                            self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
                            if let Some(n) =
                                self.tls_poll_tx_slot(idx, content, &my_mac, &my_ip, ip_id, tx)
                            {
                                self.active_tx_slot = idx;
                                self.tx_rr_quantum =
                                    if self.last_tx_meta.is_gso() || !self.is_tx_pending_mask(idx) {
                                        0
                                    } else {
                                        TX_RR_QUANTUM_MAX - 1
                                    };
                                return Some(n);
                            }
                        }
                        bit += 1;
                    }
                }
                slice += 1;
            }
            self.tls_rr = (rr + 1) % TLS_POOL_SIZE;
        }
        self.tx_rr_quantum = 0;

        if self.allow_plaintext_http {
            self.last_tx_meta = TxMeta::plain();
            if let Some(n) = self.tcp0.poll_tx(content, &my_mac, &my_ip, ip_id, tx) {
                return Some(n);
            }
            return self.tcp1.poll_tx(content, &my_mac, &my_ip, ip_id, tx);
        }
        None
    }

    /// Periodic TCP retransmission & idle-timeout check (call every ~500 ms).
    #[inline(never)]
    /// @ct_contract(id = ServerPollRetransmit, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_secret), len(tx = 16352), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn poll_tcp_retransmit<'a>(
        &mut self,
        content: &Content<'a>,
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
        self.last_tx_meta = TxMeta::plain();
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        let snap_lo = self.active_lo;
        let snap_hi = self.active_hi;
        if snap_lo != 0 || snap_hi != 0 {
            let mut half: usize = 0;
            while half < 2
                invariant
                    0 <= half <= 2,
                    self.wf(),
                decreases 2 - half,
            {
                let mask = if half == 0 { snap_lo } else { snap_hi };
                if mask != 0 {
                    let base = half * 64;
                    let mut bit: usize = 0;
                    while bit < 64
                        invariant
                            0 <= bit <= 64,
                            half < 2,
                            base == half * 64,
                            self.wf(),
                        decreases 64 - bit,
                    {
                        if test_bit_u64(mask, bit) {
                            self.tls_tick_idle_slot(base + bit);
                        }
                        bit += 1;
                    }
                }
                half += 1;
            }
        }

        let rr = self.tls_rr % TLS_POOL_SIZE;
        self.tls_rr = (rr + 1) % TLS_POOL_SIZE;

        if self.active_lo != 0 || self.active_hi != 0 {
            let mut k: usize = 0;
            while k < TLS_POOL_SIZE
                invariant
                    0 <= k <= TLS_POOL_SIZE,
                    rr < TLS_POOL_SIZE,
                    self.wf(),
                    content.wf(),
                    content.bytes().len() <= 0x0800_0000,
                    tx@.len() == old(tx)@.len(),
                    tx@.len() >= MIN_TX_BUF_LEN,
                decreases TLS_POOL_SIZE - k,
            {
                let idx = (rr + k) % TLS_POOL_SIZE;
                if self.is_active_mask(idx) {
                    if let Some(n) =
                        self.tls_emit_retransmit_slot(idx, content, &my_mac, &my_ip, ip_id, tx)
                    {
                        let n_ok = ct_barrier_u64(n as u64) as usize;
                        let n_clamped = if n_ok <= MAX_TX_FRAME_LEN {
                            n_ok
                        } else {
                            MAX_TX_FRAME_LEN
                        };
                        self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
                        return Some(n_clamped);
                    }
                }
                k += 1;
            }
        }

        if self.allow_plaintext_http {
            self.last_tx_meta = TxMeta::plain();
            if let Some(n) = self.tcp0.poll_retransmit(content, &my_mac, &my_ip, ip_id, tx) {
                return Some(n);
            }
            return self.tcp1.poll_retransmit(content, &my_mac, &my_ip, ip_id, tx);
        }
        None
    }

    /// Emit a single pending TCP retransmit without advancing idle-timeout ticks.
    /// Scans at most `*remaining` slots starting from `self.tls_rr`, updating
    /// `*remaining` to `*remaining - k - 1` on hit (returning `Some(n)`) or `0` on `None`.
    #[inline(never)]
    /// @ct_contract(id = ServerPollRetransmitOnly, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_secret), dae_len(tx = 16352), entry_pub(remaining), exit_pub(remaining), alt_exit_pub(remaining), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn poll_tcp_retransmit_only<'a>(
        &mut self,
        remaining: &mut usize,
        content: &Content<'a>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            *old(remaining) <= TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
            *final(remaining) <= *old(remaining),
    {
        self.last_tx_meta = TxMeta::plain();
        let rem_init = if *remaining <= TLS_POOL_SIZE {
            *remaining
        } else {
            TLS_POOL_SIZE
        };
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        if self.active_lo == 0 && self.active_hi == 0 {
            *remaining = 0;
            return None;
        }

        let rr = self.tls_rr % TLS_POOL_SIZE;
        self.tls_rr = (rr + 1) % TLS_POOL_SIZE;

        let mut k: usize = 0;
        while k < rem_init
            invariant
                0 <= k <= rem_init,
                rem_init <= TLS_POOL_SIZE,
                rem_init <= *old(remaining),
                rr < TLS_POOL_SIZE,
                self.wf(),
                content.wf(),
                content.bytes().len() <= 0x0800_0000,
                tx@.len() == old(tx)@.len(),
                tx@.len() >= MIN_TX_BUF_LEN,
            decreases rem_init - k,
        {
            let idx = (rr + k) % TLS_POOL_SIZE;
            if self.is_active_mask(idx) {
                if let Some(n) =
                    self.tls_emit_retransmit_slot(idx, content, &my_mac, &my_ip, ip_id, tx)
                {
                    let n_ok = ct_barrier_u64(n as u64) as usize;
                    let n_clamped = if n_ok <= MAX_TX_FRAME_LEN {
                        n_ok
                    } else {
                        MAX_TX_FRAME_LEN
                    };
                    self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
                    *remaining = rem_init - k - 1;
                    return Some(n_clamped);
                }
            }
            k += 1;
        }
        *remaining = 0;
        None
    }

    /// Peek the next TLS connection slot index that `poll_tcp_tx` would select, without mutating state.
    pub fn peek_next_tx_slot(&self) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res matches Some(idx) ==> idx < TLS_POOL_SIZE,
    {
        if self.tx_pending_lo == 0 && self.tx_pending_hi == 0 {
            return None;
        }
        let hint = self.active_tx_slot % TLS_POOL_SIZE;
        if self.tx_rr_quantum > 0 && self.is_tx_pending_mask(hint) {
            return Some(hint);
        }
        let rr = self.tls_rr % TLS_POOL_SIZE;
        let start_half = rr / 64;
        let start_bit = rr % 64;
        let mut slice: usize = 0;
        while slice < 3
            invariant
                0 <= slice <= 3,
                start_half < 2,
                start_bit < 64,
                rr < TLS_POOL_SIZE,
                self.wf(),
            decreases 3 - slice,
        {
            let half = if slice == 1 {
                1 - start_half
            } else {
                start_half
            };
            let mask = if half == 0 {
                self.tx_pending_lo
            } else {
                self.tx_pending_hi
            };
            if mask != 0 {
                let base = half * 64;
                let lo_bit = if slice == 0 { start_bit } else { 0 };
                let hi_bit = if slice == 2 { start_bit } else { 64 };
                let mut bit = lo_bit;
                while bit < hi_bit
                    invariant
                        lo_bit <= bit <= hi_bit,
                        hi_bit <= 64,
                        half < 2,
                        base == half * 64,
                        self.wf(),
                    decreases hi_bit - bit,
                {
                    if test_bit_u64(mask, bit) {
                        return Some((base + bit) % TLS_POOL_SIZE);
                    }
                    bit += 1;
                }
            }
            slice += 1;
        }
        None
    }

    /// Count TLS connection slots currently pending TX (strictly public popcount).
    pub fn count_tx_pending_conns(&self) -> (cnt: u32) {
        let mut c: u32 = 0;
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
                c <= (2 * b) as u32,
            decreases 64 - b,
        {
            if test_bit_u64(self.tx_pending_lo, b) {
                c = c + 1;
            }
            if test_bit_u64(self.tx_pending_hi, b) {
                c = c + 1;
            }
            b += 1;
        }
        c
    }

    /// Inspect strictly public `(state, tx_sent_u32, s_ap_seq_base)` for slot `idx` so the
    /// buddy requester can detect close, reuse, keep-alive transitions, and Go-Back-N rewinds.
    pub fn slot_conn_snapshot(&self, idx: usize) -> (snap: (u8, u32, u64))
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        let c = &self.tls[idx];
        (c.state, c.tx_sent as u32, c.s_ap_seq_base)
    }

    /// Inspect strictly public app-record TX metadata for slot `idx`.
    pub fn peek_app_tx_meta(&self, idx: usize) -> (res: Option<AppTxMeta>)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        self.tls[idx].peek_app_tx_meta()
    }

    /// Fill strictly public [`BuddyReqPub`] for `(idx, rec_idx)`.
    pub fn fill_buddy_app_req(
        &self,
        idx: usize,
        rec_idx: usize,
        conn_gen: u16,
        req_seq: u64,
        out_req: &mut BuddyReqPub,
    ) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        self.tls[idx].fill_buddy_app_req(rec_idx, idx as u16, conn_gen, req_seq, out_req)
    }

    /// Copy strictly secret `s_ap_keys.{key, iv}` for slot `idx` into `out_key_iv`.
    pub fn copy_slot_s_ap_key_iv(&self, idx: usize, out_key_iv: &mut BuddyAeadKeyIv) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        if self.tls[idx].state == TCP_CLOSED || !self.tls[idx].resp_ready {
            return false;
        }
        self.tls[idx].copy_s_ap_key_iv(out_key_iv);
        true
    }

    /// Build ONLY the L2+L3+L4 header (`54 B` / `74 B`) for zero-copy `SG-2` emission of
    /// pre-sealed record `(idx, rec_idx, rec_n)` and advance `tx_sent` + `conn_meta` + RR cursor.
    pub fn commit_presealed_app_record_hdr(
        &mut self,
        idx: usize,
        rec_idx: usize,
        rec_n: usize,
        hw_offloads: u8,
        hdr_buf: &mut [u8; 128],
        meta_out: &mut TxMeta,
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();
        assert((self.tls@[idx as int]).wf());
        let r = self.tls[idx].commit_presealed_app_record_hdr(
            rec_idx,
            rec_n,
            &my_mac,
            &my_ip,
            ip_id,
            hw_offloads,
            hdr_buf,
            meta_out,
        );
        self.last_tx_meta = *meta_out;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        if r.is_some() {
            self.active_tx_slot = idx;
            self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
            self.tx_rr_quantum = 0;
        }
        r
    }

    /// Write header for a pre-sealed record `(idx, rec_idx)` into `tx` (SW-GSO / non-SG2 fallback)
    /// and advance `tx_sent` + `conn_meta` + RR cursor, returning `Some((hdr_n, in_rec, send_len))`.
    pub fn commit_presealed_app_record_copy(
        &mut self,
        idx: usize,
        rec_idx: usize,
        rec_n: usize,
        hdr_buf: &mut [u8; 128],
        tx_cap: usize,
        meta_out: &mut TxMeta,
    ) -> (r: Option<(usize, usize, usize)>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
            r matches Some((hdr_n, in_rec, send_len)) ==> (
                hdr_n <= 128
                    && send_len <= MAX_TX_FRAME_LEN
                    && hdr_n + send_len <= tx_cap
                    && in_rec + send_len <= rec_n
            ),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();
        let hw_offloads = self.tx_offload_flags;
        assert((self.tls@[idx as int]).wf());
        let r = self.tls[idx].commit_presealed_app_record_copy(
            rec_idx,
            rec_n,
            &my_mac,
            &my_ip,
            ip_id,
            hw_offloads,
            hdr_buf,
            tx_cap,
            meta_out,
        );
        self.last_tx_meta = *meta_out;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        if r.is_some() {
            self.active_tx_slot = idx;
            self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
            self.tx_rr_quantum = if meta_out.is_gso() || !self.is_tx_pending_mask(idx) {
                0
            } else {
                TX_RR_QUANTUM_MAX - 1
            };
        }
        r
    }

    /// Peek whether an inbound Ethernet frame targets an active `:443` TLS slot, returning
    /// `Some((conn_idx, tcp_flags))` without mutating state or reading secret fields.
    pub fn peek_tls_frame_conn_slot(&self, rx: &[u8]) -> (res: Option<(usize, u8)>)
        requires
            self.wf(),
        ensures
            res matches Some((idx, _)) ==> idx < TLS_POOL_SIZE,
    {
        if rx.len() < ETH_HDR_LEN {
            return None;
        }
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype == ETHERTYPE_IPV4 {
            if rx.len() < ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN
                || self.phase != PHASE_BOUND
                || !mac_eq(&eth.dst_mac, &self.mac)
            {
                return None;
            }
            let Some(ip) = Ipv4Packet::parse(eth.payload) else {
                return None;
            };
            if ip.proto != IPV4_PROTO_TCP
                || !ipv4_eq(&ip.dst, &self.ip)
                || !is_valid_unicast_ipv4(&ip.src)
                || ip.payload.len() < TCP_MIN_HDR_LEN
            {
                return None;
            }
            let Some(seg) = TcpSegment::parse(ip.payload) else {
                return None;
            };
            if seg.dst_port != HTTPS_PORT {
                return None;
            }
            let idx = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port)?;
            return Some((idx, seg.flags));
        }
        if eth.ethertype == ETHERTYPE_IPV6 {
            if rx.len() < ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN
                || !mac_eq(&eth.dst_mac, &self.mac)
            {
                return None;
            }
            let Some(ip) = Ipv6Packet::parse(eth.payload) else {
                return None;
            };
            if ip.next_header != IPV4_PROTO_TCP
                || !self.ipv6.owns_local_ip(&ip.dst)
                || !is_valid_unicast_ipv6(&ip.src)
                || ip.payload.len() < TCP_MIN_HDR_LEN
            {
                return None;
            }
            let Some(seg) = TcpSegment::parse(ip.payload) else {
                return None;
            };
            if seg.dst_port != HTTPS_PORT {
                return None;
            }
            let local_ip6 = ip.dst;
            let idx =
                self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port)?;
            return Some((idx, seg.flags));
        }
        None
    }

    /// Attempt to extract a complete `<= BUDDY_CH_WIRE_CAP` TLS 1.3 `ClientHello` record
    /// from an inbound TCP frame (combining with any previously buffered prefix in `conn.rx_buf`)
    /// into `out_ch_wire`, buffer the segment without running a local handshake, and emit an ACK.
    ///
    /// Returns `Some((conn_idx, ch_rec_len, ack_len_opt))` on success, or `None` (without mutating
    /// `self`) so the caller falls back seamlessly to `handle_frame_https`.
    pub fn try_stage_buddy_ch_from_rx(
        &mut self,
        rx: &[u8],
        out_ch_wire: &mut [u8; BUDDY_CH_WIRE_CAP],
        tx: &mut [u8],
    ) -> (res: Option<(usize, usize, Option<usize>)>)
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            res matches Some((idx, ch_len, ack_opt)) ==> (
                idx < TLS_POOL_SIZE
                    && 5 <= ch_len <= BUDDY_CH_WIRE_CAP
                    && (ack_opt matches Some(n) ==> n <= final(tx)@.len())
            ),
    {
        if rx.len() < ETH_HDR_LEN {
            return None;
        }
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if !mac_eq(&eth.dst_mac, &self.mac) || (eth.src_mac[0] & 1u8) != 0 {
            return None;
        }
        let (idx, seg, is_v6, payload_off) = if eth.ethertype == ETHERTYPE_IPV4 {
            if rx.len() < ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN
                || self.phase != PHASE_BOUND
            {
                return None;
            }
            let ip_hl = ((rx[ETH_HDR_LEN] & 0x0fu8) as usize) * 4;
            if ip_hl < IPV4_HDR_LEN || ip_hl > rx.len() - ETH_HDR_LEN - TCP_MIN_HDR_LEN {
                return None;
            }
            let tcp_off = ETH_HDR_LEN + ip_hl;
            let tcp_off_12 = ct_barrier_u64((tcp_off + 12) as u64) as usize;
            if tcp_off_12 >= rx.len() {
                return None;
            }
            let tcp_hl = ((rx[tcp_off_12] >> 4u8) as usize) * 4;
            if tcp_hl < TCP_MIN_HDR_LEN || tcp_hl > rx.len() - tcp_off {
                return None;
            }
            let Some(ip) = Ipv4Packet::parse(eth.payload) else {
                return None;
            };
            if ip.proto != IPV4_PROTO_TCP
                || !ipv4_eq(&ip.dst, &self.ip)
                || !is_valid_unicast_ipv4(&ip.src)
                || !tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
            {
                return None;
            }
            let Some(seg) = TcpSegment::parse(ip.payload) else {
                return None;
            };
            if seg.dst_port != HTTPS_PORT {
                return None;
            }
            let Some(idx) = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port) else {
                return None;
            };
            (idx, seg, false, tcp_off + tcp_hl)
        } else if eth.ethertype == ETHERTYPE_IPV6 {
            if rx.len() < ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN {
                return None;
            }
            let tcp_off = ETH_HDR_LEN + IPV6_HDR_LEN;
            let tcp_hl = ((rx[tcp_off + 12] >> 4u8) as usize) * 4;
            if tcp_hl < TCP_MIN_HDR_LEN || tcp_hl > rx.len() - tcp_off {
                return None;
            }
            let Some(ip) = Ipv6Packet::parse(eth.payload) else {
                return None;
            };
            if ip.next_header != IPV4_PROTO_TCP
                || !self.ipv6.owns_local_ip(&ip.dst)
                || !is_valid_unicast_ipv6(&ip.src)
                || !tcp_ipv6_checksum_valid(&ip.src, &ip.dst, ip.payload)
            {
                return None;
            }
            let Some(seg) = TcpSegment::parse(ip.payload) else {
                return None;
            };
            if seg.dst_port != HTTPS_PORT {
                return None;
            }
            let local_ip6 = ip.dst;
            let Some(idx) =
                self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port)
            else {
                return None;
            };
            (idx, seg, true, tcp_off + tcp_hl)
        } else {
            return None;
        };

        if (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) != 0 || seg.payload.len() == 0 {
            return None;
        }
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        let rx_prefix = self.tls[idx].rx_len;
        let plen = seg.payload.len();
        if payload_off >= rx.len() || plen > rx.len() - payload_off {
            return None;
        }
        if self.tls[idx].state != TCP_ESTABLISHED
            || self.tls[idx].tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO
            || self.tls[idx].resp_ready
            || seg.seq != self.tls[idx].rcv_nxt
            || rx_prefix > BUDDY_CH_WIRE_CAP
            || plen > BUDDY_CH_WIRE_CAP - rx_prefix
        {
            return None;
        }
        let total = rx_prefix + plen;
        if total < 5 {
            return None;
        }
        // Check TLS record header (0x16 = Handshake) and complete length across `rx_buf || payload`.
        // Note: if a client splits the initial 5-byte TLS record header across two TCP segments
        // (`1 <= rx_prefix < 5`), fall back seamlessly to local `handle_frame_https`.
        let (b0, b3, b4) = if rx_prefix >= 5 {
            (
                uws_tls::aead::ct_barrier_u8(self.tls[idx].rx_buf[0]),
                uws_tls::aead::ct_barrier_u8(self.tls[idx].rx_buf[3]),
                uws_tls::aead::ct_barrier_u8(self.tls[idx].rx_buf[4]),
            )
        } else if rx_prefix == 0 && rx.len() - payload_off >= 5 {
            let o0 = ct_barrier_u64(payload_off as u64) as usize;
            let o3 = ct_barrier_u64((payload_off + 3) as u64) as usize;
            let o4 = ct_barrier_u64((payload_off + 4) as u64) as usize;
            if o0 >= rx.len() || o3 >= rx.len() || o4 >= rx.len() {
                return None;
            }
            (
                uws_tls::aead::ct_barrier_u8(rx[o0]),
                uws_tls::aead::ct_barrier_u8(rx[o3]),
                uws_tls::aead::ct_barrier_u8(rx[o4]),
            )
        } else {
            return None;
        };
        if b0 != uws_tls::TLS_CONTENT_HANDSHAKE {
            return None;
        }
        let body_len = ((b3 as usize) << 8) | (b4 as usize);
        if body_len == 0 || body_len > BUDDY_CH_WIRE_CAP - 5 {
            return None;
        }
        let ch_rec_len = 5 + body_len;
        if ch_rec_len > total {
            return None;
        }
        let copy_prefix = if rx_prefix < ch_rec_len {
            rx_prefix
        } else {
            ch_rec_len
        };
        if copy_prefix > 0 {
            self.tls[idx].copy_rx_prefix(copy_prefix, out_ch_wire);
        }
        let copy_payload = ch_rec_len - copy_prefix;
        let mut pj: usize = 0;
        while pj < copy_payload
            invariant
                0 <= pj <= copy_payload,
                plen == seg.payload@.len(),
                copy_prefix + copy_payload == ch_rec_len,
                ch_rec_len <= total,
                total == rx_prefix + plen,
                copy_prefix == (if rx_prefix < ch_rec_len { rx_prefix } else { ch_rec_len }),
                ch_rec_len <= BUDDY_CH_WIRE_CAP,
                payload_off < rx@.len(),
                plen <= rx@.len() - payload_off,
            decreases copy_payload - pj,
        {
            let k = ct_barrier_u64(pj as u64) as usize;
            if k >= copy_payload
                || k >= plen
                || k >= BUDDY_CH_WIRE_CAP - copy_prefix
                || k >= rx.len() - payload_off
            {
                break;
            }
            let src_off = ct_barrier_u64((payload_off + k) as u64) as usize;
            if src_off >= rx.len() {
                break;
            }
            out_ch_wire[copy_prefix + k] = uws_tls::aead::ct_barrier_u8(rx[src_off]);
            pj += 1;
        }

        let reply_mac = if is_v6 && self.ipv6.router_known {
            self.ipv6.router_mac
        } else {
            [rx[6], rx[7], rx[8], rx[9], rx[10], rx[11]]
        };
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();
        assert((self.tls@[idx as int]).wf());
        let (ack_opt, ok) = self.tls[idx].ingest_deferred_ch_segment(
            seg.seq,
            seg.payload,
            seg.window,
            &reply_mac,
            &my_mac,
            &my_ip,
            ip_id,
            tx,
        );
        self.last_tx_meta = TxMeta::plain();
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        if !ok {
            return None;
        }
        Some((idx, ch_rec_len, ack_opt))
    }

    /// Install a completed idle-buddy TLS 1.3 handshake result into slot `idx`, updating
    /// handshake counters, `conn_meta`, and `TX_PENDING` bitmask.
    #[inline(always)]
    pub fn install_buddy_hs_result(
        &mut self,
        idx: usize,
        tls_cfg: &TlsServerConfig,
        ch_rec_len: usize,
        flight_len: usize,
        flight_bytes: &[u8],
        cipher_suite: u16,
        transcript_buf_len: usize,
        transcript_total_bytes: u64,
        resumed: bool,
        sec: &BuddyHsSecrets,
    ) -> (ok: bool)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            tls_cfg.wf(),
        ensures
            final(self).wf(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let ok = self.tls[idx].install_buddy_hs_result(
            tls_cfg,
            ch_rec_len,
            flight_len,
            flight_bytes,
            cipher_suite,
            transcript_buf_len,
            transcript_total_bytes,
            resumed,
            sec,
        );
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        if ok {
            let is_alert = flight_len == 7 && flight_bytes.len() >= 1 && flight_bytes[0] == uws_tls::TLS_CONTENT_ALERT;
            if self.tls_handshakes_started < 0xffff_ffff_ffff_ffff {
                self.tls_handshakes_started += 1;
            } else {
                self.tls_handshakes_started = 0;
            }
            if resumed && !is_alert && self.tls_resumptions_served < 0xffff_ffff_ffff_ffff {
                self.tls_resumptions_served += 1;
            }
            if self.tx_rr_quantum == 0 && self.is_tx_pending_mask(idx) {
                self.active_tx_slot = idx;
                self.tx_rr_quantum = TX_RR_QUANTUM_MAX - 1;
            }
        }
        ok
    }

    // ========================================================================
    // Stage 2.5 Pod-Vault Frontend Entrypoints (ZERO `TlsServerConfig` Access)
    // ========================================================================

    fn tls_handle_slot_no_vault<'a>(
        &mut self,
        idx: usize,
        content: &Content<'a>,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        assert((self.tls@[idx as int]).wf());
        let ip_id = self.next_ip_id();
        let hw_offloads = self.tx_offload_flags;
        let mut meta = TxMeta::plain();
        let (r, planned) = self.tls[idx].handle_segment_ex_no_vault(
            content,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            seg,
            tx,
            hw_offloads,
            &mut meta,
        );
        let status = self.tls[idx].resp_status;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        match r {
            Some(n) => {
                self.tls_post_handle_slot(idx, status, planned, false, false, meta);
                Some(n)
            }
            None => {
                self.tls_post_handle_slot(idx, status, planned, false, false, meta);
                None
            }
        }
    }

    #[inline(never)]
    fn handle_https_v6_frame_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        eth: &EthFrame<'_>,
        ip: &Ipv6Packet<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            ip.payload@.len() <= 0xffff,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if !mac_eq(&eth.dst_mac, &self.mac)
            || !mac_is_valid_unicast(&eth.src_mac)
            || !is_valid_unicast_ipv6(&ip.src)
            || !self.ipv6.owns_local_ip(&ip.dst)
            || is_link_local_ipv6(&ip.src) != is_link_local_ipv6(&ip.dst)
        {
            return None;
        }
        if !tcp_ipv6_checksum_valid(&ip.src, &ip.dst, ip.payload) {
            return None;
        }
        let Some(seg) = TcpSegment::parse(ip.payload) else {
            return None;
        };
        if seg.dst_port != HTTPS_PORT || (seg.flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST) {
            return None;
        }
        let Some(reply_mac) = self.resolve_reply_mac_v6(&eth.src_mac, &ip.src) else {
            return None;
        };
        let my_mac = self.mac;
        let my_ip = self.ip;
        let local_ip6 = ip.dst;

        if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
            if let Some(idx) =
                self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port)
            {
                if !self.tls_slot(idx).is_reclaimable() {
                    return self.tls_handle_slot_no_vault(
                        idx, content, &reply_mac, &my_mac, &my_ip, &seg, tx,
                    );
                }
                self.tls_close_slot(idx);
            }
            let (syn_mss, syn_wscale_opt) = TcpSegment::parse_syn_options(ip.payload, true);
            let data6 = encode_syn_cookie_data6(syn_mss, syn_wscale_opt, true);
            let cookie = compute_syn_cookie_v6(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &local_ip6,
                seg.dst_port,
                seg.seq,
                self.syn_cookie_epoch,
                data6,
            );
            let n = if syn_wscale_opt.is_some() {
                TlsTcpConn::write_syn_ack_frame_wscale(
                    tx,
                    &reply_mac,
                    &my_mac,
                    &my_ip,
                    &self.router,
                    true,
                    &local_ip6,
                    &ip.src,
                    0,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            } else {
                TlsTcpConn::write_syn_ack_frame_no_wscale(
                    tx,
                    &reply_mac,
                    &my_mac,
                    &my_ip,
                    &self.router,
                    true,
                    &local_ip6,
                    &ip.src,
                    0,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            };
            return Some(n);
        }

        if let Some(idx) =
            self.find_matching_tls_slot_v6(&ip.src, &local_ip6, seg.src_port, seg.dst_port)
        {
            return self.tls_handle_slot_no_vault(
                idx, content, &reply_mac, &my_mac, &my_ip, &seg, tx,
            );
        }

        if (seg.flags & TCP_ACK) != 0 && (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) == 0 {
            let client_isn = seq_sub(seg.seq, 1);
            let cookie = seq_sub(seg.ack, 1);
            if verify_syn_cookie_v6(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &local_ip6,
                seg.dst_port,
                client_isn,
                cookie,
                self.syn_cookie_epoch,
            ) {
                if let Some(raw_idx) = self.find_allocatable_tls_slot_for_ip6(&ip.src) {
                    let idx = raw_idx % TLS_POOL_SIZE;
                    self.tls_accept_cookie_slot_v6(
                        idx,
                        &reply_mac,
                        &ip.src,
                        &local_ip6,
                        seg.src_port,
                        seg.dst_port,
                        cookie,
                        seg.seq,
                        seg.window,
                    );
                    return self.tls_handle_slot_no_vault(
                        idx, content, &reply_mac, &my_mac, &my_ip, &seg, tx,
                    );
                }
                return None;
            }
        }
        write_closed_rst_reply_v6(
            tx,
            &eth.dst_mac,
            &reply_mac,
            &my_mac,
            &local_ip6,
            &ip.src,
            &seg,
        )
    }

    #[inline(never)]
    /// @ct_contract(m3, dae(self), content, globals(LIVE_NET), len(rx = 14..=2048), dae_len(tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_frame_v6_https_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        rx: &[u8],
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            rx@.len() >= ETH_HDR_LEN,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        self.last_tx_meta = TxMeta::plain();
        if rx.len() < ETH_HDR_LEN + IPV6_HDR_LEN {
            return None;
        }
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV6 {
            return None;
        }
        let Some(ip) = Ipv6Packet::parse(eth.payload) else {
            return None;
        };
        if ip.next_header == IPV4_PROTO_TCP {
            return self.handle_https_v6_frame_no_vault(content, &eth, &ip, tx);
        }
        if ip.next_header == IPV4_PROTO_UDP {
            return self.handle_dhcpv6_frame(rx, tx);
        }
        self.handle_ipv6_control_frame(rx, tx)
    }

    #[inline(never)]
    /// @ct_contract(m3, dae(self), content, globals(LIVE_NET), m3_raw_reg(ip_id), len(rx = 54..=2048), dae_len(tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    fn handle_https_v4_frame_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        rx: &[u8],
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
        let Some(eth) = EthFrame::parse(rx) else {
            return None;
        };
        if eth.ethertype != ETHERTYPE_IPV4 {
            return None;
        }
        let Some(ip) = Ipv4Packet::parse(eth.payload) else {
            return None;
        };
        if ip.proto != IPV4_PROTO_TCP
            || self.phase != PHASE_BOUND
            || !ipv4_eq(&ip.dst, &self.ip)
            || !tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload)
        {
            return None;
        }
        let Some(seg) = TcpSegment::parse(ip.payload) else {
            return None;
        };
        if seg.dst_port != HTTPS_PORT {
            return None;
        }
        let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
        if !self.router_mac_known
            && ipv4_eq(&ip.src, &self.router)
            && !mac_eq(&eth.src_mac, &bcast_mac)
        {
            self.router_mac = eth.src_mac;
            self.router_mac_known = true;
        }
        let my_mac = self.mac;
        let my_ip = self.ip;

        if (seg.flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST)
            || !mac_eq(&eth.dst_mac, &self.mac)
            || (eth.src_mac[0] & 1u8) != 0
            || !is_valid_unicast_ipv4(&ip.src)
        {
            return None;
        }

        if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
            if let Some(idx) = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port) {
                if !self.tls_slot(idx).is_reclaimable() {
                    return self.tls_handle_slot_no_vault(
                        idx, content, &eth.src_mac, &my_mac, &my_ip, &seg, tx,
                    );
                }
                self.tls_close_slot(idx);
            }
            let (syn_mss, syn_wscale_opt) = TcpSegment::parse_syn_options(ip.payload, false);
            let data6 = encode_syn_cookie_data6(syn_mss, syn_wscale_opt, false);
            let cookie = compute_syn_cookie(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                seg.seq,
                self.syn_cookie_epoch,
                data6,
            );
            let n = if syn_wscale_opt.is_some() {
                TlsTcpConn::write_syn_ack_frame_wscale(
                    tx,
                    &eth.src_mac,
                    &my_mac,
                    &my_ip,
                    &ip.src,
                    false,
                    &self.ipv6.ll,
                    &self.ipv6.addr,
                    ip_id,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            } else {
                TlsTcpConn::write_syn_ack_frame_no_wscale(
                    tx,
                    &eth.src_mac,
                    &my_mac,
                    &my_ip,
                    &ip.src,
                    false,
                    &self.ipv6.ll,
                    &self.ipv6.addr,
                    ip_id,
                    seg.dst_port,
                    seg.src_port,
                    cookie,
                    seq_add(seg.seq, 1),
                    TCP_ADV_WND,
                )
            };
            return Some(n);
        }

        if let Some(idx) = self.find_matching_tls_slot(&ip.src, seg.src_port, seg.dst_port) {
            return self.tls_handle_slot_no_vault(
                idx, content, &eth.src_mac, &my_mac, &my_ip, &seg, tx,
            );
        }

        if (seg.flags & TCP_ACK) != 0 && (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) == 0 {
            let client_isn = seq_sub(seg.seq, 1);
            let cookie = seq_sub(seg.ack, 1);
            if verify_syn_cookie(
                &self.isn_secret,
                &ip.src,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                client_isn,
                cookie,
                self.syn_cookie_epoch,
            ) {
                if let Some(raw_idx) = self.find_allocatable_tls_slot_for_ip(&ip.src) {
                    let idx = raw_idx % TLS_POOL_SIZE;
                    self.tls_accept_cookie_slot(
                        idx,
                        &eth.src_mac,
                        &ip.src,
                        seg.src_port,
                        seg.dst_port,
                        cookie,
                        seg.seq,
                        seg.window,
                    );
                    return self.tls_handle_slot_no_vault(
                        idx, content, &eth.src_mac, &my_mac, &my_ip, &seg, tx,
                    );
                }
                return None;
            }
        }
        write_closed_rst_reply(
            tx,
            &eth.dst_mac,
            &eth.src_mac,
            &my_mac,
            &my_ip,
            &ip.src,
            ip_id,
            &seg,
        )
    }

    /// Vault-free variant of [`handle_frame_https`] for Frontend Core `2p` under `--features pod-vault`:
    /// processes ARP/ICMP/DHCP/NDP/SYN cookies/TCP/`TLS_STAGE_APP_DATA` locally while leaving
    /// `ClientHello` and `ClientFinished` buffered in `rx_buf` for Vault Core `2p + 1` dispatch.
    #[inline(never)]
    /// @ct_contract(m3, dae(self), content, globals(LIVE_NET), len(rx = 0..=2048), dae_len(tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_frame_https_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        rx: &[u8],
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
        self.last_tx_meta = TxMeta::plain();
        if rx.len() >= ETH_HDR_LEN && read_u16_be(rx, 12) == ETHERTYPE_IPV6 {
            return self.handle_frame_v6_https_no_vault(content, rx, tx);
        }
        if rx.len() >= ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN {
            if let Some(eth) = EthFrame::parse(rx) {
                let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
                if mac_eq(&eth.dst_mac, &self.mac) || mac_eq(&eth.dst_mac, &bcast_mac) {
                    if eth.ethertype == ETHERTYPE_IPV4 {
                        if let Some(ip) = Ipv4Packet::parse(eth.payload) {
                            if ip.proto == IPV4_PROTO_TCP
                                && self.phase == PHASE_BOUND
                                && ipv4_eq(&ip.dst, &self.ip)
                                && ip.payload.len() >= TCP_MIN_HDR_LEN
                                && read_u16_be(ip.payload, 2) == HTTPS_PORT
                            {
                                let ip_id = self.next_ip_id();
                                return self.handle_https_v4_frame_no_vault(content, rx, ip_id, tx);
                            }
                        }
                    }
                }
            }
        }
        self.handle_frame_http(content, rx, tx)
    }

    /// Peek whether slot `idx` has a complete `ClientHello` (`REQ_KIND_TLS13_HS`) or
    /// `ClientFinished` (`REQ_KIND_SEAL_NST`) record ready for Vault Core `2p + 1`.
    pub fn peek_slot_pending_vault_req(&self, idx: usize) -> (res: (u32, usize))
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
        ensures
            res.0 == REQ_KIND_NONE
                || ((res.0 == REQ_KIND_TLS13_HS || res.0 == REQ_KIND_SEAL_NST)
                    && 5 <= res.1
                    && res.1 <= BUDDY_CH_WIRE_CAP),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        self.tls[idx].peek_pending_vault_req()
    }

    /// Stage a `REQ_KIND_TLS13_HS` ClientHello wire record from slot `idx` into `out_wire`.
    pub fn stage_slot_vault_ch_req(
        &self,
        idx: usize,
        ch_len: usize,
        out_wire: &mut [u8; BUDDY_CH_WIRE_CAP],
    ) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        if self.tls[idx].state != TCP_ESTABLISHED
            || self.tls[idx].tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO
            || self.tls[idx].resp_ready
            || ch_len < 5
            || ch_len > BUDDY_CH_WIRE_CAP
            || ch_len > self.tls[idx].rx_len
        {
            return false;
        }
        self.tls[idx].copy_rx_prefix(ch_len, out_wire);
        true
    }

    /// Stage a `REQ_KIND_SEAL_NST` request from slot `idx` into `(out_req, out_wire, out_sec)`.
    pub fn stage_slot_vault_nst_req(
        &self,
        idx: usize,
        fin_len: usize,
        conn_gen: u16,
        hs_slot: u8,
        out_req: &mut BuddyReqPub,
        out_wire: &mut [u8; BUDDY_CH_WIRE_CAP],
        out_sec: &mut BuddyNstReqSecrets,
    ) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let ticket_epoch_secs: u32 = (self.syn_cookie_epoch & 0x03ff_ffff) << 6;
        self.tls[idx].stage_buddy_nst_req(
            fin_len,
            idx as u16,
            conn_gen,
            hs_slot,
            ticket_epoch_secs,
            out_req,
            out_wire,
            out_sec,
        )
    }

    /// Install a completed Vault Core `REQ_KIND_TLS13_HS` result into slot `idx` without
    /// touching `LIVE_TLS_CFG`, updating counters, `conn_meta`, and `TX_PENDING`.
    #[inline(always)]
    pub fn install_buddy_hs_result_no_vault(
        &mut self,
        idx: usize,
        ch_rec_len: usize,
        flight_len: usize,
        flight_bytes: &[u8],
        cipher_suite: u16,
        transcript_buf_len: usize,
        transcript_total_bytes: u64,
        resumed: bool,
        has_origin_verify: bool,
        sec: &BuddyHsSecrets,
    ) -> (ok: bool)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let ok = self.tls[idx].install_buddy_hs_result_no_vault(
            ch_rec_len,
            flight_len,
            flight_bytes,
            cipher_suite,
            transcript_buf_len,
            transcript_total_bytes,
            resumed,
            has_origin_verify,
            sec,
        );
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        if ok {
            let is_alert = flight_len == 7
                && flight_bytes.len() >= 1
                && flight_bytes[0] == uws_tls::TLS_CONTENT_ALERT;
            if self.tls_handshakes_started < 0xffff_ffff_ffff_ffff {
                self.tls_handshakes_started += 1;
            } else {
                self.tls_handshakes_started = 0;
            }
            if resumed && !is_alert && self.tls_resumptions_served < 0xffff_ffff_ffff_ffff {
                self.tls_resumptions_served += 1;
            }
            if self.tx_rr_quantum == 0 && self.is_tx_pending_mask(idx) {
                self.active_tx_slot = idx;
                self.tx_rr_quantum = TX_RR_QUANTUM_MAX - 1;
            }
        }
        ok
    }

    /// Install a completed Vault Core `REQ_KIND_SEAL_NST` result into slot `idx`,
    /// immediately processing any pipelined encrypted HTTP request and updating
    /// `https_requests_served`, `conn_meta`, and `TX_PENDING`.
    #[inline(always)]
    pub fn install_buddy_nst_result<'a>(
        &mut self,
        idx: usize,
        content: &Content<'a>,
        fin_rec_len: usize,
        nst_ok: bool,
        has_nst: bool,
        nst_bytes: &[u8; 117],
    ) -> (ok: bool)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            final(self).wf(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        assert((self.tls@[idx as int]).wf());
        let (ok, planned) = self.tls[idx].install_buddy_nst_result(
            content,
            fin_rec_len,
            nst_ok,
            has_nst,
            nst_bytes,
        );
        let status = self.tls[idx].resp_status;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        if planned {
            self.last_https_status = status;
            if self.https_requests_served < 0xffff_ffff_ffff_ffff {
                self.https_requests_served += 1;
            }
        }
        self.sync_conn_meta(idx);
        if ok && self.tx_rr_quantum == 0 && self.is_tx_pending_mask(idx) {
            self.active_tx_slot = idx;
            self.tx_rr_quantum = TX_RR_QUANTUM_MAX - 1;
        }
        ok
    }

    /// Close slot `idx`, zeroize its secrets, sync `conn_meta`, and write a TCP `RST|ACK` frame.
    #[inline(never)]
    /// @ct_contract(m3, dae(self), globals(LIVE_NET), range(idx = 0..=127), dae_len(tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn close_slot_with_rst(&mut self, idx: usize, tx: &mut [u8]) -> (r: Option<usize>)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let idx = (ct_barrier_u64(idx as u64) as usize) % TLS_POOL_SIZE;
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();
        assert((self.tls@[idx as int]).wf());
        let r = self.tls[idx].close_and_write_rst(&my_mac, &my_ip, ip_id, tx);
        self.last_tx_meta = TxMeta::plain();
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        self.sync_conn_meta(idx);
        r
    }
}

} // verus!
