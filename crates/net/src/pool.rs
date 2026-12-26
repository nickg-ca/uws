use uws_content_format::Content;
use uws_tls::aead::zeroize_32;
use uws_tls::sha256::sha256;
use vstd::prelude::*;

use crate::l2_l3::*;
use crate::tcp::*;
use crate::tls_conn::*;
use crate::udp::*;
use crate::wire::*;

verus! {

pub const PHASE_DISCOVERING: u8 = 0;
pub const PHASE_REQUESTING: u8 = 1;
pub const PHASE_BOUND: u8 = 2;

pub const MIN_TX_BUF_LEN: usize = 1514;

/// Maximum active incomplete-handshake (non-`app_established`) TLS slots a single `/32`
/// source IP may occupy before new SYN-cookie completions recycle that IP's own oldest slot.
/// Established `app_established` keep-alive connections remain uncapped per IP so shared
/// CDN edge POP IPs can use up to all 128 slots.
pub const MAX_HANDSHAKE_SLOTS_PER_IP: usize = 16;

/// Soft per-`/32` active-slot fair-share threshold when all 128 TLS slots are actively busy
/// under multi-IP load. A single CDN edge POP IP can still occupy all 128 slots when uncontested.
pub const MAX_FAIR_SHARE_SLOTS_PER_IP: usize = 32;

pub struct NetState {
    pub mac: [u8; 6],
    pub xid: u32,
    pub phase: u8,
    pub ip: [u8; 4],
    pub subnet_mask: [u8; 4],
    pub router: [u8; 4],
    pub dns: [u8; 4],
    pub server_id: [u8; 4],
    pub mtu: u16,
    pub router_mac: [u8; 6],
    pub router_mac_known: bool,
    pub ip_id: u16,
    pub arp_replies_sent: u64,
    pub icmp_echo_replies_sent: u64,
    pub icmp_echo_replies_rcvd: u64,
    pub allow_plaintext_http: bool,
    pub isn_secret: [u8; 32],
    pub syn_cookie_epoch: u32,
    pub tcp0: TcpConn,
    pub tcp1: TcpConn,
    pub tls: [TlsTcpConn; TLS_POOL_SIZE],
    pub active_tx_slot: usize,
    pub tls_rr: usize,
    pub tls_handshakes_started: u64,
    pub tls_resumptions_served: u64,
    pub http_requests_served: u64,
    pub last_http_status: u16,
    pub https_requests_served: u64,
    pub last_https_status: u16,
    pub dhcp_lease_secs: u32,
    pub dhcp_lease_gen: u8,
}

impl NetState {
    pub open spec fn wf(&self) -> bool {
        &&& self.tcp0.wf()
        &&& self.tcp1.wf()
        &&& self.active_tx_slot < TLS_POOL_SIZE
        &&& forall|i: int| 0 <= i < TLS_POOL_SIZE ==> (#[trigger] self.tls@[i]).wf()
    }

    /// All-zero compile-time initializer suitable for static `.bss` placement (`0` stack bytes).
    pub const fn zeroed() -> (s: NetState)
        ensures
            s.wf(),
            s.phase == PHASE_DISCOVERING,
    {
        NetState {
            mac: [0, 0, 0, 0, 0, 0],
            xid: 0,
            phase: PHASE_DISCOVERING,
            ip: [0, 0, 0, 0],
            subnet_mask: [0, 0, 0, 0],
            router: [0, 0, 0, 0],
            dns: [0, 0, 0, 0],
            server_id: [0, 0, 0, 0],
            mtu: 0,
            router_mac: [0, 0, 0, 0, 0, 0],
            router_mac_known: false,
            ip_id: 0,
            arp_replies_sent: 0,
            icmp_echo_replies_sent: 0,
            icmp_echo_replies_rcvd: 0,
            allow_plaintext_http: false,
            isn_secret: [0u8; 32],
            syn_cookie_epoch: 0,
            tcp0: TcpConn::zeroed(),
            tcp1: TcpConn::zeroed(),
            tls: [TlsTcpConn::zeroed(); TLS_POOL_SIZE],
            active_tx_slot: 0,
            tls_rr: 0,
            tls_handshakes_started: 0,
            tls_resumptions_served: 0,
            http_requests_served: 0,
            last_http_status: 0,
            https_requests_served: 0,
            last_https_status: 0,
            dhcp_lease_secs: 0,
            dhcp_lease_gen: 0,
        }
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

        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                self.tcp0.wf(),
                self.tcp1.wf(),
                self.active_tx_slot < TLS_POOL_SIZE,
                self.phase == PHASE_DISCOVERING,
                self.mac@ =~= mac@,
                self.xid == xid,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.tls@[j]).wf(),
            decreases TLS_POOL_SIZE - i,
        {
            let ghost prev_tls = self.tls@;
            self.tls[i].close_and_zeroize();
            self.tls[i].local_port = HTTPS_PORT;
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] self.tls@[j]).wf() by {
                    if j < i as int {
                        assert((prev_tls[j]).wf());
                    }
                }
            }
            i += 1;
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
        NetState {
            mac,
            xid,
            phase: PHASE_DISCOVERING,
            ip: [0, 0, 0, 0],
            subnet_mask: [255, 255, 255, 255],
            router: [0, 0, 0, 0],
            dns: [169, 254, 169, 254],
            server_id: [0, 0, 0, 0],
            mtu: 1460,
            router_mac: [0, 0, 0, 0, 0, 0],
            router_mac_known: false,
            ip_id: 1,
            arp_replies_sent: 0,
            icmp_echo_replies_sent: 0,
            icmp_echo_replies_rcvd: 0,
            allow_plaintext_http: true,
            isn_secret: default_secret,
            syn_cookie_epoch: 0,
            tcp0: TcpConn::new(),
            tcp1: TcpConn::new(),
            tls: [TlsTcpConn::new(); TLS_POOL_SIZE],
            active_tx_slot: 0,
            tls_rr: 0,
            tls_handshakes_started: 0,
            tls_resumptions_served: 0,
            http_requests_served: 0,
            last_http_status: 0,
            https_requests_served: 0,
            last_https_status: 0,
            dhcp_lease_secs: 0,
            dhcp_lease_gen: 0,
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
        let mut i: usize = 0;
        while i < TLS_POOL_SIZE
            invariant
                0 <= i <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - i,
        {
            if self.tls[i].matches_peer(peer_ip, peer_port, local_port) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    #[inline(never)]
    fn tls_slot_matches_pass(&self, idx: usize, pass: u8) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        if pass == 0 {
            self.tls[idx].is_reclaimable()
        } else if pass == 1 {
            self.tls[idx].is_idle_keepalive()
        } else if pass == 2 {
            self.tls[idx].is_stale_handshake()
        } else {
            self.tls[idx].is_stalled_conn()
        }
    }

    #[inline]
    fn tls_slot_is_incomplete_handshake(&self, idx: usize) -> (ok: bool)
        requires
            self.wf(),
            idx < TLS_POOL_SIZE,
    {
        let c = &self.tls[idx];
        !c.is_reclaimable() && !(c.state == TCP_ESTABLISHED && c.tls_stage == TLS_STAGE_APP_DATA)
    }

    #[inline(never)]
    fn find_fair_share_eviction_slot(&self, peer_ip: &[u8; 4]) -> (res: Option<usize>)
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
            if !self.tls[i].is_reclaimable() && ipv4_eq(&self.tls[i].peer_ip, peer_ip) {
                let cyc = self.tls[i].cycle_age_ticks;
                let idl = self.tls[i].idle_ticks;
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
        if peer_count >= MAX_HANDSHAKE_SLOTS_PER_IP && peer_oldest_idx < TLS_POOL_SIZE {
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
            if !self.tls[outer].is_reclaimable() {
                let cand_ip = self.tls[outer].peer_ip;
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
                    if !self.tls[inner].is_reclaimable()
                        && ipv4_eq(&self.tls[inner].peer_ip, &cand_ip)
                    {
                        ip_count += 1;
                    }
                    inner += 1;
                }
                if ip_count > MAX_FAIR_SHARE_SLOTS_PER_IP {
                    let cyc = self.tls[outer].cycle_age_ticks;
                    let idl = self.tls[outer].idle_ticks;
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
            if self.tls_slot_is_incomplete_handshake(i) && ipv4_eq(&self.tls[i].peer_ip, peer_ip) {
                let cyc = self.tls[i].cycle_age_ticks;
                let ticks = self.tls[i].idle_ticks;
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
        self.find_fair_share_eviction_slot(peer_ip)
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

    fn tls_close_slot(&mut self, idx: usize)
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
    }

    fn tls_accept_cookie_slot(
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
        self.tls[idx].accept_syn_cookie(
            peer_mac,
            peer_ip,
            peer_port,
            local_port,
            cookie_iss,
            client_next_seq,
        );
        self.tls[idx].peer_wnd = peer_wnd;
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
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
        let (r, planned, hs_started, hs_resumed) = self.tls[idx].handle_segment(
            content,
            tls_cfg,
            ticket_epoch_secs,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            seg,
            tx,
        );
        let status = self.tls[idx].resp_status;
        let has_more_tx = !self.tls[idx].fin_sent && self.tls[idx].tx_sent < self.tls[idx].tx_len;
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
        if has_more_tx {
            self.active_tx_slot = idx;
        }
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        r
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
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        assert((self.tls@[idx as int]).wf());
        let r = self.tls[idx].poll_tx(content, my_mac, my_ip, ip_id, tx);
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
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
        assert((self.tls@[idx as int]).wf());
        let r = if let Some(n) =
            self.tls[idx].emit_retransmit(content, my_mac, my_ip, ip_id, tx)
        {
            if !self.tls[idx].fin_sent && self.tls[idx].tx_sent < self.tls[idx].tx_len {
                self.active_tx_slot = idx;
            }
            Some(n)
        } else {
            self.tls[idx].emit_last_ack_fin(my_mac, my_ip, ip_id, tx)
        };
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
        r
    }

    fn tls_tick_idle_slot(&mut self, idx: usize)
        requires
            old(self).wf(),
            idx < TLS_POOL_SIZE,
        ensures
            final(self).wf(),
    {
        assert((self.tls@[idx as int]).wf());
        self.tls[idx].tick_idle();
        proof {
            assert forall|j: int| 0 <= j < TLS_POOL_SIZE implies (#[trigger] self.tls@[j]).wf() by {
                if j != idx as int {
                    assert((old(self).tls@[j]).wf());
                }
            }
        }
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

    /// Process one incoming Ethernet frame `rx` (DHCP + ARP + ICMP) and optionally write a response frame into `tx`.
    pub fn handle_frame(&mut self, rx: &[u8], tx: &mut [u8]) -> (r: Option<usize>)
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
            let iss = compute_syn_cookie(
                &self.isn_secret,
                peer_ip,
                seg.src_port,
                &my_ip,
                seg.dst_port,
                seg.seq,
                seq_add(self.syn_cookie_epoch, ip_id as u32),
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
        self.handle_frame(rx, tx)
    }

    /// Process one incoming Ethernet frame `rx` including TLS 1.3 + HTTPS on port 443
    /// (stateless SHA-256 SYN cookies + 128-slot HTTP/1.1 keep-alive pool) and port 80.
    /// @ct_contract(id = ServerHandleFrame, dae(self), content, globals(LIVE_NET, LIVE_TLS_CFG), static_arg(tls_cfg = tls_cfg), len(rx = 0..=2048), tx_modes(tx, sink_pub_secret), dae_len(tx = 1514), alt_untouched(tx), ret = opt_usize(0..=1514))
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
        if let Some(eth) = EthFrame::parse(rx) {
            let bcast_mac = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff];
            if mac_eq(&eth.dst_mac, &self.mac) || mac_eq(&eth.dst_mac, &bcast_mac) {
                if eth.ethertype == ETHERTYPE_IPV4 {
                    if let Some(ip) = Ipv4Packet::parse(eth.payload) {
                        if ip.proto == IPV4_PROTO_TCP
                            && self.phase == PHASE_BOUND
                            && ipv4_eq(&ip.dst, &self.ip)
                        {
                            if tcp_ipv4_checksum_valid(&ip.src, &ip.dst, ip.payload) {
                                if let Some(seg) = TcpSegment::parse(ip.payload) {
                                    if seg.dst_port == HTTPS_PORT {
                                        if !self.router_mac_known
                                            && ipv4_eq(&ip.src, &self.router)
                                            && !mac_eq(&eth.src_mac, &bcast_mac)
                                        {
                                            self.router_mac = eth.src_mac;
                                            self.router_mac_known = true;
                                        }
                                    let my_mac = self.mac;
                                    let my_ip = self.ip;
                                    let ip_id = self.next_ip_id();

                                    if (seg.flags & (TCP_SYN | TCP_RST)) == (TCP_SYN | TCP_RST)
                                        || !mac_eq(&eth.dst_mac, &self.mac)
                                        || (eth.src_mac[0] & 1u8) != 0
                                        || !is_valid_unicast_ipv4(&ip.src)
                                    {
                                        return None;
                                    }

                                    if (seg.flags & TCP_SYN) != 0 && (seg.flags & TCP_ACK) == 0 {
                                        if let Some(idx) = self.find_matching_tls_slot(
                                            &ip.src,
                                            seg.src_port,
                                            seg.dst_port,
                                        ) {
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
                                        let cookie = compute_syn_cookie(
                                            &self.isn_secret,
                                            &ip.src,
                                            seg.src_port,
                                            &my_ip,
                                            seg.dst_port,
                                            seg.seq,
                                            self.syn_cookie_epoch,
                                        );
                                        let empty: [u8; 0] = [];
                                        let n = write_tcp_ipv4_frame(
                                            tx,
                                            &eth.src_mac,
                                            &my_mac,
                                            &my_ip,
                                            &ip.src,
                                            ip_id,
                                            seg.dst_port,
                                            seg.src_port,
                                            cookie,
                                            seq_add(seg.seq, 1),
                                            TCP_SYN | TCP_ACK,
                                            TCP_ADV_WND,
                                            true,
                                            &empty,
                                        );
                                        return Some(n);
                                    }

                                    if let Some(idx) = self.find_matching_tls_slot(
                                        &ip.src,
                                        seg.src_port,
                                        seg.dst_port,
                                    ) {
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

                                    if (seg.flags & TCP_ACK) != 0
                                        && (seg.flags & (TCP_SYN | TCP_RST | TCP_FIN)) == 0
                                    {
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
                                            if let Some(raw_idx) =
                                                self.find_allocatable_tls_slot_for_ip(&ip.src)
                                            {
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
                                    return write_closed_rst_reply(
                                        tx,
                                        &eth.dst_mac,
                                        &eth.src_mac,
                                        &my_mac,
                                        &my_ip,
                                        &ip.src,
                                        ip_id,
                                        &seg,
                                    );
                                }
                                }
                            }
                        }
                    }
                }
            }
        }
        self.handle_frame_http(content, rx, tx)
    }

    /// Emit the next in-flight TCP segment across the 128-slot TLS pool
    /// (`active_tx_slot` O(1) fast path + round-robin fallback) and HTTP connections.
    /// @ct_contract(id = ServerPollTx, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_pub_secret), dae_len(tx = 1514), alt_untouched(tx), ret = opt_usize(0..=1514))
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
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        let hint = self.active_tx_slot % TLS_POOL_SIZE;
        if let Some(n) = self.tls_poll_tx_slot(hint, content, &my_mac, &my_ip, ip_id, tx) {
            return Some(n);
        }

        let rr = self.tls_rr % TLS_POOL_SIZE;
        self.tls_rr = (rr + 1) % TLS_POOL_SIZE;

        let mut k: usize = 0;
        while k < TLS_POOL_SIZE
            invariant
                0 <= k <= TLS_POOL_SIZE,
                rr < TLS_POOL_SIZE,
                hint < TLS_POOL_SIZE,
                self.wf(),
                content.wf(),
                content.bytes().len() <= 0x0800_0000,
                tx@.len() == old(tx)@.len(),
                tx@.len() >= MIN_TX_BUF_LEN,
            decreases TLS_POOL_SIZE - k,
        {
            let idx = (rr + k) % TLS_POOL_SIZE;
            if idx != hint {
                if let Some(n) = self.tls_poll_tx_slot(idx, content, &my_mac, &my_ip, ip_id, tx) {
                    self.active_tx_slot = idx;
                    return Some(n);
                }
            }
            k += 1;
        }

        if self.allow_plaintext_http {
            if let Some(n) = self.tcp0.poll_tx(content, &my_mac, &my_ip, ip_id, tx) {
                return Some(n);
            }
            return self.tcp1.poll_tx(content, &my_mac, &my_ip, ip_id, tx);
        }
        None
    }

    /// Periodic TCP retransmission & idle-timeout check (call every ~500 ms).
    /// @ct_contract(id = ServerPollRetransmit, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_secret), dae_len(tx = 1514), alt_untouched(tx), ret = opt_usize(0..=1514))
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
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

        let mut t: usize = 0;
        while t < TLS_POOL_SIZE
            invariant
                0 <= t <= TLS_POOL_SIZE,
                self.wf(),
            decreases TLS_POOL_SIZE - t,
        {
            self.tls_tick_idle_slot(t);
            t += 1;
        }

        let rr = self.tls_rr % TLS_POOL_SIZE;
        self.tls_rr = (rr + 1) % TLS_POOL_SIZE;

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
            if let Some(n) =
                self.tls_emit_retransmit_slot(idx, content, &my_mac, &my_ip, ip_id, tx)
            {
                self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
                return Some(n);
            }
            k += 1;
        }

        if self.allow_plaintext_http {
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
    /// @ct_contract(id = ServerPollRetransmitOnly, dae(self), content, globals(LIVE_NET), tx_modes(tx, sink_secret), dae_len(tx = 1514), entry_pub(remaining), exit_pub(remaining), alt_exit_pub(remaining), alt_untouched(tx), ret = opt_usize(0..=1514))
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
        let rem_init = if *remaining <= TLS_POOL_SIZE {
            *remaining
        } else {
            TLS_POOL_SIZE
        };
        let my_mac = self.mac;
        let my_ip = self.ip;
        let ip_id = self.next_ip_id();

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
            if let Some(n) =
                self.tls_emit_retransmit_slot(idx, content, &my_mac, &my_ip, ip_id, tx)
            {
                self.tls_rr = (idx + 1) % TLS_POOL_SIZE;
                *remaining = rem_init - k - 1;
                return Some(n);
            }
            k += 1;
        }
        *remaining = 0;
        None
    }
}

} // verus!
