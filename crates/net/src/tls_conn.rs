use uws_content_format::Content;
use uws_http::{
    CachedResponse, PARSE_INCOMPLETE, authenticate_and_redact_origin_verify_ct,
    parse_request_ranges, plan_cached_response_from_ranges_preauth_into,
};
use uws_tls::aead::{
    ct_barrier_u8, ct_release_bool, ct_release_slice, ct_release_usize, zeroize_32, zeroize_64,
    zeroize_slice,
};
use uws_tls::p384::build_self_signed_p384_cert_der;
use uws_tls::{
    TLS_CERT_KEY_P384, TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA,
    TLS_CONTENT_CHANGE_CIPHER_SPEC, TLS_CONTENT_HANDSHAKE, Tls13ResumableSessionKeys,
    check_record_complete, parse_client_hello_record_into,
};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::MIN_TX_BUF_LEN;
use crate::buddy::{
    BUDDY_CH_WIRE_CAP, BuddyAeadKeyIv, BuddyHsSecrets, BuddyNstReqSecrets, BuddyReqPub,
    REQ_KIND_NONE, REQ_KIND_SEAL_APP_RECORD, REQ_KIND_SEAL_NST, REQ_KIND_TLS13_HS,
};
use crate::tcp::*;
use crate::virtio::{TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4, TX_OFFLOAD_TSO6, TxMeta};
use crate::wire::*;

verus! {

pub const TLS_STAGE_WAIT_CLIENT_HELLO: u8 = 0;
pub const TLS_STAGE_WAIT_CLIENT_FINISHED: u8 = 1;
pub const TLS_STAGE_APP_DATA: u8 = 2;
pub const TLS_STAGE_FATAL_ALERT: u8 = 3;

pub const TLS_CH_MAX_RECORD: usize = 4096;
pub const TLS_RX_CAP: usize = 16648;
pub const TLS_HS_CAP: usize = 7680;
pub const TLS_APP_RECORD_MAX_PT: usize = 16_238;
pub const TLS_APP_RECORD_MAX_ENC: usize = 16_260;
/// Minimum in-flight slack (`2 * TCP_MSS_V4 = 2,840 B`) required before record-aligned
/// window pacing defers a partial TLS record, guaranteeing `> 2` full MSS segments remain
/// un-ACKed on the wire (preventing RFC 5681 delayed-ACK stalls and keeping small-window
/// peers un-paced).
pub const RECORD_PACE_SLACK: usize = 2 * TCP_MSS_V4;
pub const MAX_CYCLE_AGE_TICKS: u16 = 60;

/// Padding length aligning `TlsServerConfig::vault` to page 2 (`0x2000`).
pub const TLS_CFG_PUB_PAD_LEN: usize = 0x2000 - 0x1849;
/// Padding length rounding `TlsServerConfig` page 2 (`vault` = 288 B) to `0x3000`.
pub const TLS_CFG_SEC_PAD_LEN: usize = 0x1000 - 288;

/// 4 KiB-aligned server TLS configuration (`0x3000 B` = 3 pages):
/// - Pages `0..2` (`[0x0000..0x2000)`): strictly PUBLIC fields (cert, `server_random`,
///   `cached_x25519_pub`, `cert_key_alg`).
/// - Page `2` (`[0x2000..0x3000)`): all secret-bearing fields (`LongTermKeyVault`).
#[repr(C, align(4096))]
#[derive(Clone, Copy)]
pub struct TlsServerConfig {
    pub cert_der: [u8; 6144],
    pub cert_len: usize,
    pub server_random: [u8; 32],
    pub cached_x25519_pub: [u8; 32],
    pub cert_key_alg: u8,
    pub _pub_pad: [u8; TLS_CFG_PUB_PAD_LEN],
    pub vault: uws_tls::LongTermKeyVault,
    pub _sec_pad: [u8; TLS_CFG_SEC_PAD_LEN],
}

impl TlsServerConfig {
    pub open spec fn wf(&self) -> bool {
        1 <= self.cert_len <= 6144 && self.cert_key_alg == TLS_CERT_KEY_P384
    }

    /// Configure an optional 64-byte `X-Origin-Verify` shared-secret token required
    /// on all inbound HTTPS requests (`403 Forbidden` when missing or mismatched).
    #[allow(clippy::manual_map)]
    pub fn with_origin_verify_token(mut self, token: Option<[u8; 64]>) -> (out: TlsServerConfig)
        ensures
            out.wf() == self.wf(),
    {
        let secret_tok = match token {
            Some(t) => Some(uws_tls::Secret::new(t)),
            None => None,
        };
        self.vault.set_origin_verify_token(secret_tok);
        self
    }

    /// Configure an optional 32-byte ChaCha20-Poly1305 STEK (`ticket_key`) enabling
    /// stateless RFC 8446 `psk_dhe_ke` session resumption (`NewSessionTicket` + PSK binder).
    #[allow(clippy::manual_map)]
    #[inline(always)]
    pub fn with_mlkem_encaps_m(mut self, m: [u8; 32]) -> (out: TlsServerConfig)
        ensures
            out.wf() == self.wf(),
    {
        self.vault.set_mlkem_encaps_m(uws_tls::Secret::new(m));
        self
    }

    /// Compute `x25519_basepoint` once for `priv_key`, cache the 32-byte public key in
    /// `self.cached_x25519_pub` (public pages `[0x0000..0x2000)`), and install `priv_key`
    /// into `self.vault`.
    #[inline(never)]
    pub fn set_x25519_priv_and_cache_pub(&mut self, priv_key: uws_tls::Secret<[u8; 32]>)
        ensures
            final(self).wf() == old(self).wf(),
            final(self).cert_der == old(self).cert_der,
            final(self).cert_len == old(self).cert_len,
            final(self).server_random == old(self).server_random,
            final(self).cert_key_alg == old(self).cert_key_alg,
    {
        let mut priv_local = priv_key.into_inner();
        let pub_key = uws_tls::x25519::x25519_basepoint(&priv_local);
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                self.cert_der == old(self).cert_der,
                self.cert_len == old(self).cert_len,
                self.server_random == old(self).server_random,
                self.cert_key_alg == old(self).cert_key_alg,
            decreases 32 - i,
        {
            self.cached_x25519_pub[i] = pub_key[i];
            i += 1;
        }
        self.vault.set_x25519_priv(uws_tls::Secret::new(priv_local));
        zeroize_32(&mut priv_local);
    }

    #[inline(always)]
    pub fn set_mlkem_encaps_m(&mut self, m: [u8; 32]) {
        self.vault.set_mlkem_encaps_m(uws_tls::Secret::new(m));
    }

    pub fn with_ticket_key(mut self, key: Option<[u8; 32]>) -> (out: TlsServerConfig)
        ensures
            out.wf() == self.wf(),
    {
        let secret_key = key.map(uws_tls::Secret::new);
        self.vault.set_ticket_key(secret_key);
        self
    }

    /// Rotate the stateless TLS 1.3 session-ticket encryption key (`STEK`), moving the
    /// current `ticket_key` into `prev_ticket_key` so recently issued tickets continue to
    /// resume across rotation while scrubbing any evicted `prev_ticket_key` in place.
    pub fn rotate_ticket_key(&mut self, new_key: [u8; 32])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.vault.rotate_ticket_key(uws_tls::Secret::new(new_key));
    }

    /// Install the 32-byte master seed used to deterministically derive 6-hour epoch STEKs.
    #[inline(always)]
    pub fn set_stek_master_seed(&mut self, seed: uws_tls::Secret<[u8; 32]>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).vault.spec_stek_master_seed() == Some(seed.view()@),
            final(self).vault.spec_stek_epoch() == 0,
    {
        self.vault.set_stek_master_seed(seed);
    }

    /// Synchronize `ticket_key` and `prev_ticket_key` to 6-hour epoch `epoch` from
    /// `vault.stek_master_seed` (no-op when unset).
    #[inline(always)]
    pub fn sync_epoch_stek(&mut self, epoch: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).vault.spec_stek_master_seed().is_some() ==> (
                final(self).vault.spec_stek_epoch() == epoch
                && final(self).vault.spec_stek_master_seed()
                    == old(self).vault.spec_stek_master_seed()
            ),
    {
        self.vault.sync_epoch_stek(epoch);
    }

    /// Scrub private keys, stateless ticket keys, and origin secret inside this `TlsServerConfig`.
    pub fn zeroize_secrets(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        zeroize_32(&mut self.server_random);
        self.vault.zeroize();
    }

    /// Initialize `self` in-place with a deterministic self-signed P-384 X.509v3
    /// certificate for `CN=uws.test` without materializing a 12 KiB, 4 KiB-aligned
    /// `TlsServerConfig` temporary on the caller's stack.
    pub fn init_self_signed_p384_in_place(
        &mut self,
        cert_p384_priv: [u8; 48],
        x25519_priv: [u8; 32],
        server_random: [u8; 32],
    )
        ensures
            final(self).wf(),
    {
        let mut cert_512 = [0u8; 512];
        let raw_len = build_self_signed_p384_cert_der(&cert_p384_priv, &mut cert_512);
        let clen = if raw_len == 0 {
            1
        } else if raw_len > 512 {
            512
        } else {
            raw_len
        };
        let mut z: usize = 0;
        while z < 6144
            invariant
                0 <= z <= 6144,
            decreases 6144 - z,
        {
            self.cert_der[z] = 0u8;
            z += 1;
        }
        let mut i: usize = 0;
        while i < clen
            invariant
                0 <= i <= clen,
                1 <= clen <= 512,
            decreases clen - i,
        {
            self.cert_der[i] = cert_512[i];
            i += 1;
        }
        self.cert_len = clen;
        self.server_random = server_random;
        self.cached_x25519_pub = [0u8; 32];
        self.cert_key_alg = TLS_CERT_KEY_P384;
        self.vault.zeroize();
        self.vault.replace_cert_priv(&uws_tls::Secret::new(cert_p384_priv));
        self.set_x25519_priv_and_cache_pub(uws_tls::Secret::new(x25519_priv));
    }

    /// Construct a `TlsServerConfig` with a deterministic self-signed P-384 X.509v3
    /// certificate for `CN=uws.test` (used when no external ACME cert is loaded yet).
    pub fn new_self_signed_p384(
        cert_p384_priv: [u8; 48],
        x25519_priv: [u8; 32],
        server_random: [u8; 32],
    ) -> (cfg: TlsServerConfig)
        ensures
            cfg.wf(),
    {
        let mut cert_512 = [0u8; 512];
        let raw_len = build_self_signed_p384_cert_der(&cert_p384_priv, &mut cert_512);
        let clen = if raw_len == 0 {
            1
        } else if raw_len > 512 {
            512
        } else {
            raw_len
        };
        let mut cert_der = [0u8; 6144];
        let mut i: usize = 0;
        while i < clen
            invariant
                0 <= i <= clen,
                1 <= clen <= 512,
            decreases clen - i,
        {
            cert_der[i] = cert_512[i];
            i += 1;
        }
        let cached_x25519_pub = uws_tls::x25519::x25519_basepoint(&x25519_priv);
        TlsServerConfig {
            cert_der,
            cert_len: clen,
            server_random,
            cached_x25519_pub,
            cert_key_alg: TLS_CERT_KEY_P384,
            _pub_pad: [0u8; TLS_CFG_PUB_PAD_LEN],
            vault: uws_tls::LongTermKeyVault::new(
                uws_tls::Secret::new(cert_p384_priv),
                uws_tls::Secret::new(x25519_priv),
            ),
            _sec_pad: [0u8; TLS_CFG_SEC_PAD_LEN],
        }
    }

    /// Construct a `TlsServerConfig` from an existing P-384 DER certificate or multi-cert
    /// TLS 1.3 `CertificateEntry` list (`1 <= chain_entries.len() <= 6144`).
    pub fn from_cert_chain_p384(
        chain_entries: &[u8],
        cert_p384_priv: [u8; 48],
        x25519_priv: [u8; 32],
        server_random: [u8; 32],
    ) -> (res: Option<TlsServerConfig>)
        ensures
            res matches Some(cfg) ==> cfg.wf(),
    {
        let clen = chain_entries.len();
        if clen == 0 || clen > 6144 {
            return None;
        }
        let mut cert_der = [0u8; 6144];
        let mut i: usize = 0;
        while i < clen
            invariant
                0 <= i <= clen,
                clen == chain_entries@.len(),
                1 <= clen <= 6144,
            decreases clen - i,
        {
            cert_der[i] = chain_entries[i];
            i += 1;
        }
        let cached_x25519_pub = uws_tls::x25519::x25519_basepoint(&x25519_priv);
        Some(TlsServerConfig {
            cert_der,
            cert_len: clen,
            server_random,
            cached_x25519_pub,
            cert_key_alg: TLS_CERT_KEY_P384,
            _pub_pad: [0u8; TLS_CFG_PUB_PAD_LEN],
            vault: uws_tls::LongTermKeyVault::new(
                uws_tls::Secret::new(cert_p384_priv),
                uws_tls::Secret::new(x25519_priv),
            ),
            _sec_pad: [0u8; TLS_CFG_SEC_PAD_LEN],
        })
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TlsTcpConn {
    // Public packet & handshake staging prefix (`[0x0000..0x5f08)`): placed before all
    // `M3_SECRET_FIELDS` ranges so `(off % stride) < 0x5f08` is immediately public in M3.
    pub rx_buf: [u8; 16648],
    pub hs_buf: [u8; 7680],
    // Secret fields (`[0x5f08..0xa088)`): pinned by `crates/kernel/src/main.rs` layout asserts.
    pub http_req_buf: [u8; 16384],
    pub origin_verify_token_buf: [u8; 64],
    pub keys: uws_tls::SessionKeyVault,
    // Public connection metadata (`[0xa088..0xa2b0)`), ordered by alignment (`8 -> 4 -> 2 -> 1`).
    pub rx_len: usize,
    pub http_req_consumed: usize,
    pub http_req_len: usize,
    pub hs_len: usize,
    pub http_enc_len: usize,
    pub num_http_recs: usize,
    pub tx_len: usize,
    pub tx_sent: usize,
    pub tx_acked: usize,
    pub c_ap_seq: u64,
    pub s_ap_seq_base: u64,
    pub s_ap_seq: u64,
    /// Packed into the 8-byte slot at `0xa0e8..0xa0f0` so `size_of::<TlsTcpConn>() == 0xa2b0`
    /// and every other field offset remains unchanged.
    pub idle_ticks: u16,
    pub cycle_age_ticks: u16,
    /// Highest relative TX byte offset ever transmitted (`SND.MAX`, preserved across Go-Back-N rewind).
    pub tx_max_sent: u32,
    pub cached_resp: CachedResponse,
    pub iss: u32,
    pub tx_base_seq: u32,
    pub rcv_nxt: u32,
    pub peer_port: u16,
    pub local_port: u16,
    pub resp_status: u16,
    pub peer_wnd: u16,
    pub state: u8,
    pub tls_stage: u8,
    pub peer_mac: [u8; 6],
    pub peer_ip: [u8; 4],
    pub has_origin_verify_token: bool,
    pub resp_ready: bool,
    pub resp_keep_alive: bool,
    pub fin_sent: bool,
    pub fin_acked: bool,
    pub last_seg_flags: u8,
    pub peer_fin_rcvd: bool,
    /// Low nibble (`& 0x0f`): received ChangeCipherSpec count (`<= 2`);
    /// High nibble (`>> 4`): ignored `user_canceled` alert count (`<= 2`).
    pub ccs_rcvd: u8,
    pub peer_ip6: [u8; 16],
    pub local_ip6: [u8; 16],
    pub peer_is_ipv6: bool,
    // Packed into the 7-byte trailing padding (`0xa2d1..0xa2d8`) so existing field offsets remain unchanged.
    pub dup_ack_count: u8,
    pub peer_mss: u16,
    pub fast_retx_recovery: u32,
    // RFC 7323 Window Scaling & RFC 5681 Congestion Control (`0xa2d8..0xa2e8`, 8-byte aligned).
    pub peer_wscale: u8,
    pub _pad_wscale: [u8; 3],
    pub cwnd: u32,
    pub ssthresh: u32,
    pub cwnd_cnt: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct AppTxMeta {
    pub rec_idx: usize,
    pub in_rec: usize,
    pub max_send: usize,
    pub eff_mss: usize,
    pub tx_sent: usize,
    pub tx_len: usize,
    pub http_enc_len: usize,
    pub num_http_recs: usize,
    pub is_ipv6: bool,
    pub has_next_rec: bool,
}

#[repr(C)]
pub struct TcpSegHdr {
    pub src_port: u16,
    pub dst_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub window: u16,
    pub flags: u8,
    pub _pad: u8,
}

impl TlsTcpConn {
    pub open spec fn wf(&self) -> bool {
        &&& self.rx_len <= TLS_RX_CAP
        &&& self.http_req_consumed <= self.http_req_len
        &&& self.http_req_len <= 16384
        &&& forall|k: int| self.http_req_len as int <= k < 16384 ==> self.http_req_buf@[k] == 0u8
        &&& self.hs_len <= TLS_HS_CAP
        &&& self.http_enc_len <= 0x0b00_0000
        &&& self.num_http_recs <= 0x0010_0000
        &&& self.s_ap_seq_base <= 0x1000_0000_0000_0000u64
        &&& self.tx_acked <= self.tx_sent
        &&& self.tx_sent <= (self.tx_max_sent as usize)
        &&& (self.tx_max_sent as usize) <= self.tx_len
        &&& self.tx_len <= 0x0b00_1000
        &&& self.keys.wf()
        &&& self.cached_resp.wf()
        &&& self.peer_wscale <= TCP_MAX_WSCALE
        &&& (self.state == TCP_CLOSED || (2 * TCP_MIN_MSS) as u32 <= self.cwnd)
        &&& (self.cwnd as usize) <= TCP_SEND_WND
        &&& (self.state == TCP_CLOSED || (2 * TCP_MIN_MSS) as u32 <= self.ssthresh)
        &&& (self.ssthresh as usize) <= TCP_SEND_WND
        &&& (!self.resp_ready ==> !self.resp_keep_alive && self.tx_len == self.hs_len)
        &&& (self.resp_ready && self.resp_keep_alive ==> self.tx_len == self.hs_len + self.http_enc_len)
        &&& (self.resp_ready && !self.resp_keep_alive ==> self.tx_len == self.hs_len + self.http_enc_len + 24)
    }

    /// All-zero compile-time initializer suitable for static `.bss` placement.
    pub const fn zeroed() -> (c: TlsTcpConn)
        ensures
            c.wf(),
            c.state == TCP_CLOSED,
            c.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO,
            forall|k: int| 0 <= k < 4 ==> c.peer_ip@[k] == 0u8,
            forall|k: int| 0 <= k < 16 ==> c.peer_ip6@[k] == 0u8,
            forall|k: int| 0 <= k < 16 ==> c.local_ip6@[k] == 0u8,
            c.peer_port == 0,
            c.local_port == 0,
            c.idle_ticks == 0,
            c.cycle_age_ticks == 0,
            !c.peer_is_ipv6,
            !c.resp_ready,
            !c.fin_sent,
            !c.fin_acked,
            c.tx_len == 0,
            c.rx_len == 0,
            c.http_req_len == 0,
    {
        TlsTcpConn {
            state: TCP_CLOSED,
            tls_stage: TLS_STAGE_WAIT_CLIENT_HELLO,
            peer_mac: [0, 0, 0, 0, 0, 0],
            peer_ip: [0, 0, 0, 0],
            peer_port: 0,
            local_port: 0,
            peer_wnd: 0,
            iss: 0,
            tx_base_seq: 0,
            rcv_nxt: 0,
            rx_buf: [0u8; 16648],
            rx_len: 0,
            http_req_buf: [0u8; 16384],
            http_req_consumed: 0,
            http_req_len: 0,
            hs_buf: [0u8; 7680],
            hs_len: 0,
            http_enc_len: 0,
            num_http_recs: 0,
            tx_len: 0,
            tx_sent: 0,
            tx_acked: 0,
            tx_max_sent: 0,
            keys: uws_tls::SessionKeyVault::zeroed(),
            has_origin_verify_token: false,
            origin_verify_token_buf: [0u8; 64],
            c_ap_seq: 0,
            s_ap_seq_base: 0,
            s_ap_seq: 0,
            cached_resp: CachedResponse::zeroed(),
            resp_ready: false,
            resp_keep_alive: false,
            resp_status: 0,
            fin_sent: false,
            fin_acked: false,
            idle_ticks: 0,
            cycle_age_ticks: 0,
            last_seg_flags: 0,
            peer_fin_rcvd: false,
            ccs_rcvd: 0,
            peer_ip6: [0u8; 16],
            local_ip6: [0u8; 16],
            peer_is_ipv6: false,
            dup_ack_count: 0,
            peer_mss: 0,
            fast_retx_recovery: 0,
            peer_wscale: 0,
            _pad_wscale: [0u8; 3],
            cwnd: 0,
            ssthresh: 0,
            cwnd_cnt: 0,
        }
    }

    pub const fn new() -> (c: TlsTcpConn)
        ensures
            c.wf(),
            c.state == TCP_CLOSED,
            c.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO,
            forall|k: int| 0 <= k < 4 ==> c.peer_ip@[k] == 0u8,
            forall|k: int| 0 <= k < 16 ==> c.peer_ip6@[k] == 0u8,
            forall|k: int| 0 <= k < 16 ==> c.local_ip6@[k] == 0u8,
            c.peer_port == 0,
            c.local_port == HTTPS_PORT,
            c.idle_ticks == 0,
            c.cycle_age_ticks == 0,
            !c.peer_is_ipv6,
            !c.resp_ready,
            !c.fin_sent,
            !c.fin_acked,
            c.tx_len == 0,
            c.rx_len == 0,
            c.http_req_len == 0,
    {
        TlsTcpConn {
            state: TCP_CLOSED,
            tls_stage: TLS_STAGE_WAIT_CLIENT_HELLO,
            peer_mac: [0, 0, 0, 0, 0, 0],
            peer_ip: [0, 0, 0, 0],
            peer_port: 0,
            local_port: HTTPS_PORT,
            peer_wnd: TCP_ADV_WND,
            iss: 0,
            tx_base_seq: 1,
            rcv_nxt: 0,
            rx_buf: [0u8; 16648],
            rx_len: 0,
            http_req_buf: [0u8; 16384],
            http_req_consumed: 0,
            http_req_len: 0,
            hs_buf: [0u8; 7680],
            hs_len: 0,
            http_enc_len: 0,
            num_http_recs: 0,
            tx_len: 0,
            tx_sent: 0,
            tx_acked: 0,
            tx_max_sent: 0,
            keys: uws_tls::SessionKeyVault::zeroed(),
            has_origin_verify_token: false,
            origin_verify_token_buf: [0u8; 64],
            c_ap_seq: 0,
            s_ap_seq_base: 0,
            s_ap_seq: 0,
            cached_resp: CachedResponse::zeroed(),
            resp_ready: false,
            resp_keep_alive: false,
            resp_status: 0,
            fin_sent: false,
            fin_acked: false,
            idle_ticks: 0,
            cycle_age_ticks: 0,
            last_seg_flags: 0,
            peer_fin_rcvd: false,
            ccs_rcvd: 0,
            peer_ip6: [0u8; 16],
            local_ip6: [0u8; 16],
            peer_is_ipv6: false,
            dup_ack_count: 0,
            peer_mss: 0,
            fast_retx_recovery: 0,
            peer_wscale: 0,
            _pad_wscale: [0u8; 3],
            cwnd: TCP_INIT_CWND,
            ssthresh: TCP_SEND_WND as u32,
            cwnd_cnt: 0,
        }
    }

    /// Reset and scrub this TLS connection unconditionally without requiring `old(self).wf()`.
    ///
    /// Used during `NetState::reset_in_place` so an arbitrary slot is scrubbed to a known
    /// `wf()` closed state. Drops volatile scrubbing of public wire `rx_buf`.
    #[inline(never)]
    pub fn reset_and_zeroize(&mut self)
        ensures
            final(self).wf(),
            final(self).state == TCP_CLOSED,
    {
        self.state = TCP_CLOSED;
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        self.tx_base_seq = 1;
        self.rx_len = 0;
        self.http_req_consumed = 0;
        self.http_req_len = 0;
        self.hs_len = 0;
        self.http_enc_len = 0;
        self.num_http_recs = 0;
        self.tx_len = 0;
        self.tx_sent = 0;
        self.tx_acked = 0;
        self.tx_max_sent = 0;
        self.c_ap_seq = 0;
        self.s_ap_seq_base = 0;
        self.s_ap_seq = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_keep_alive = false;
        self.resp_status = 0;
        self.peer_wnd = 0;
        self.fin_sent = false;
        self.fin_acked = false;
        self.idle_ticks = 0;
        self.cycle_age_ticks = 0;
        self.has_origin_verify_token = false;
        self.peer_fin_rcvd = false;
        self.ccs_rcvd = 0;
        self.peer_ip6 = [0u8; 16];
        self.local_ip6 = [0u8; 16];
        self.peer_is_ipv6 = false;
        self.dup_ack_count = 0;
        self.peer_mss = 0;
        self.fast_retx_recovery = 0;
        self.peer_wscale = 0;
        self._pad_wscale = [0u8; 3];
        self.cwnd = 0;
        self.ssthresh = 0;
        self.cwnd_cnt = 0;
        self.keys.zeroize_all();
        zeroize_64(&mut self.origin_verify_token_buf);
        zeroize_slice(&mut self.http_req_buf);
    }

    /// Zero `self.http_req_buf[0..self.http_req_len]` using an opaque barrier.
    /// Combined with `old(self).wf()` (which guarantees `[self.http_req_len..16384]` is already
    /// zero), all 16,384 bytes of `http_req_buf` are zero on exit.
    #[inline]
    fn zeroize_http_req_used(&mut self)
        requires
            old(self).http_req_len <= 16384,
            forall|k: int|
                old(self).http_req_len as int <= k < 16384 ==> old(self).http_req_buf@[k] == 0u8,
        ensures
            final(self).http_req_buf@.len() == 16384,
            forall|k: int| 0 <= k < 16384 ==> final(self).http_req_buf@[k] == 0u8,
            final(self).state == old(self).state,
            final(self).tls_stage == old(self).tls_stage,
            final(self).rx_len == old(self).rx_len,
            final(self).http_req_consumed == old(self).http_req_consumed,
            final(self).http_req_len == old(self).http_req_len,
            final(self).hs_len == old(self).hs_len,
            final(self).http_enc_len == old(self).http_enc_len,
            final(self).num_http_recs == old(self).num_http_recs,
            final(self).s_ap_seq_base == old(self).s_ap_seq_base,
            final(self).tx_acked == old(self).tx_acked,
            final(self).tx_sent == old(self).tx_sent,
            final(self).tx_max_sent == old(self).tx_max_sent,
            final(self).tx_len == old(self).tx_len,
            final(self).keys == old(self).keys,
            final(self).cached_resp == old(self).cached_resp,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
            final(self).fin_sent == old(self).fin_sent,
            final(self).fin_acked == old(self).fin_acked,
            final(self).peer_fin_rcvd == old(self).peer_fin_rcvd,
            final(self).has_origin_verify_token == old(self).has_origin_verify_token,
            final(self).origin_verify_token_buf == old(self).origin_verify_token_buf,
            final(self).rx_buf == old(self).rx_buf,
            final(self).hs_buf == old(self).hs_buf,
            final(self).peer_mac == old(self).peer_mac,
            final(self).peer_ip == old(self).peer_ip,
            final(self).peer_ip6 == old(self).peer_ip6,
            final(self).local_ip6 == old(self).local_ip6,
            final(self).peer_is_ipv6 == old(self).peer_is_ipv6,
            final(self).peer_port == old(self).peer_port,
            final(self).local_port == old(self).local_port,
            final(self).iss == old(self).iss,
            final(self).tx_base_seq == old(self).tx_base_seq,
            final(self).rcv_nxt == old(self).rcv_nxt,
            final(self).peer_wnd == old(self).peer_wnd,
            final(self).c_ap_seq == old(self).c_ap_seq,
            final(self).s_ap_seq == old(self).s_ap_seq,
            final(self).idle_ticks == old(self).idle_ticks,
            final(self).cycle_age_ticks == old(self).cycle_age_ticks,
            final(self).resp_status == old(self).resp_status,
            final(self).last_seg_flags == old(self).last_seg_flags,
            final(self).ccs_rcvd == old(self).ccs_rcvd,
            final(self).dup_ack_count == old(self).dup_ack_count,
            final(self).peer_mss == old(self).peer_mss,
            final(self).fast_retx_recovery == old(self).fast_retx_recovery,
            final(self).peer_wscale == old(self).peer_wscale,
            final(self).cwnd == old(self).cwnd,
            final(self).ssthresh == old(self).ssthresh,
            final(self).cwnd_cnt == old(self).cwnd_cnt,
    {
        // Explicit clamp keeps machine-code M2 proofs (e.g. `ServerPollRetransmit`) free of
        // unreachable `panic_bounds_check` edges even without tracking `http_req_len <= 16384`
        // as a per-slot `RegionValInv` across all 128 `.bss` pool entries.
        let raw_len = self.http_req_len;
        let req_len = if raw_len <= 16384 { raw_len } else { 16384 };
        let mut z: usize = 0;
        while z < req_len
            invariant
                0 <= z <= req_len,
                req_len == self.http_req_len,
                req_len <= 16384,
                self.http_req_buf@.len() == 16384,
                forall|k: int| 0 <= k < z as int ==> self.http_req_buf@[k] == 0u8,
                forall|k: int|
                    req_len as int <= k < 16384 ==> self.http_req_buf@[k] == 0u8,
                self.state == old(self).state,
                self.tls_stage == old(self).tls_stage,
                self.rx_len == old(self).rx_len,
                self.http_req_consumed == old(self).http_req_consumed,
                self.http_req_len == old(self).http_req_len,
                self.hs_len == old(self).hs_len,
                self.http_enc_len == old(self).http_enc_len,
                self.num_http_recs == old(self).num_http_recs,
                self.s_ap_seq_base == old(self).s_ap_seq_base,
                self.tx_acked == old(self).tx_acked,
                self.tx_sent == old(self).tx_sent,
                self.tx_max_sent == old(self).tx_max_sent,
                self.tx_len == old(self).tx_len,
                self.keys == old(self).keys,
                self.cached_resp == old(self).cached_resp,
                self.resp_ready == old(self).resp_ready,
                self.resp_keep_alive == old(self).resp_keep_alive,
                self.fin_sent == old(self).fin_sent,
                self.fin_acked == old(self).fin_acked,
                self.peer_fin_rcvd == old(self).peer_fin_rcvd,
                self.has_origin_verify_token == old(self).has_origin_verify_token,
                self.origin_verify_token_buf == old(self).origin_verify_token_buf,
                self.rx_buf == old(self).rx_buf,
                self.hs_buf == old(self).hs_buf,
                self.peer_mac == old(self).peer_mac,
                self.peer_ip == old(self).peer_ip,
                self.peer_ip6 == old(self).peer_ip6,
                self.local_ip6 == old(self).local_ip6,
                self.peer_is_ipv6 == old(self).peer_is_ipv6,
                self.peer_port == old(self).peer_port,
                self.local_port == old(self).local_port,
                self.iss == old(self).iss,
                self.tx_base_seq == old(self).tx_base_seq,
                self.rcv_nxt == old(self).rcv_nxt,
                self.peer_wnd == old(self).peer_wnd,
                self.c_ap_seq == old(self).c_ap_seq,
                self.s_ap_seq == old(self).s_ap_seq,
                self.idle_ticks == old(self).idle_ticks,
                self.cycle_age_ticks == old(self).cycle_age_ticks,
                self.resp_status == old(self).resp_status,
                self.last_seg_flags == old(self).last_seg_flags,
                self.ccs_rcvd == old(self).ccs_rcvd,
                self.dup_ack_count == old(self).dup_ack_count,
                self.peer_mss == old(self).peer_mss,
                self.fast_retx_recovery == old(self).fast_retx_recovery,
                self.peer_wscale == old(self).peer_wscale,
                self.cwnd == old(self).cwnd,
                self.ssthresh == old(self).ssthresh,
                self.cwnd_cnt == old(self).cwnd_cnt,
            decreases req_len - z,
        {
            // CT: prevent compiler eliding or vectorizing secret HTTP request buffer zeroization.
            self.http_req_buf[z] = ct_barrier_u8(0u8);
            z += 1;
        }
    }

    /// Close this TLS connection and scrub all session traffic keys, active plaintext HTTP
    /// request bytes (`0..self.http_req_len`; the tail is already zero by `wf()`), cached HTTP
    /// plan, and cached origin-verify secret bytes. Public wire `rx_buf` is left untouched
    /// (`rx_len = 0`; `rx_buf` is not in `M3_SECRET_FIELDS`).
    #[inline(never)]
    /// @ct_contract(id = ServerTlsCloseAndZeroize)
    pub fn close_and_zeroize(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).state == TCP_CLOSED,
    {
        self.zeroize_http_req_used();
        self.state = TCP_CLOSED;
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        self.tx_base_seq = 1;
        self.rx_len = 0;
        self.http_req_consumed = 0;
        self.http_req_len = 0;
        self.hs_len = 0;
        self.http_enc_len = 0;
        self.num_http_recs = 0;
        self.tx_len = 0;
        self.tx_sent = 0;
        self.tx_acked = 0;
        self.tx_max_sent = 0;
        self.c_ap_seq = 0;
        self.s_ap_seq_base = 0;
        self.s_ap_seq = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_keep_alive = false;
        self.resp_status = 0;
        self.peer_wnd = 0;
        self.fin_sent = false;
        self.fin_acked = false;
        self.idle_ticks = 0;
        self.cycle_age_ticks = 0;
        self.has_origin_verify_token = false;
        self.peer_fin_rcvd = false;
        self.ccs_rcvd = 0;
        self.peer_ip6 = [0u8; 16];
        self.local_ip6 = [0u8; 16];
        self.peer_is_ipv6 = false;
        self.dup_ack_count = 0;
        self.peer_mss = 0;
        self.fast_retx_recovery = 0;
        self.peer_wscale = 0;
        self._pad_wscale = [0u8; 3];
        self.cwnd = 0;
        self.ssthresh = 0;
        self.cwnd_cnt = 0;
        self.keys.zeroize_all();
        zeroize_64(&mut self.origin_verify_token_buf);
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

    #[inline(never)]
    /// @ct_contract(id = NetWriteConnTcp, public_only, tx_modes(tx, sink_pub_secret), dae_len(tx = 1514), len(payload = 0..=1220), ret = usize(0..=1514))
    pub fn write_conn_tcp_frame(
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        peer_ip: &[u8; 4],
        peer_is_ipv6: bool,
        local_ip6: &[u8; 16],
        peer_ip6: &[u8; 16],
        ip_id: u16,
        local_port: u16,
        peer_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        payload: &[u8],
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            payload@.len() <= TCP_MSS,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
            n <= MIN_TX_BUF_LEN,
    {
        if peer_is_ipv6 {
            write_tcp_ipv6_frame(
                tx,
                dst_mac,
                my_mac,
                local_ip6,
                peer_ip6,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                TCP_ADV_WND,
                false,
                payload,
            )
        } else {
            write_tcp_ipv4_frame(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                TCP_ADV_WND,
                false,
                payload,
            )
        }
    }

    #[inline(never)]
    pub(crate) fn write_conn_tcp_frame_ex(
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        peer_ip: &[u8; 4],
        peer_is_ipv6: bool,
        local_ip6: &[u8; 16],
        peer_ip6: &[u8; 16],
        ip_id: u16,
        local_port: u16,
        peer_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        payload: &[u8],
        gso_size: u16,
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
            n <= MAX_TX_FRAME_LEN,
    {
        if peer_is_ipv6 {
            write_tcp_ipv6_frame_ex(
                tx,
                dst_mac,
                my_mac,
                local_ip6,
                peer_ip6,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                TCP_ADV_WND,
                false,
                payload,
                gso_size,
                hw_offloads,
                meta_out,
            )
        } else {
            write_tcp_ipv4_frame_ex(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                TCP_ADV_WND,
                false,
                payload,
                gso_size,
                hw_offloads,
                meta_out,
            )
        }
    }

    /// Empty-payload dual-stack TCP control-frame writer (54/58 B IPv4 or 74/78 B IPv6).
    #[inline(never)]
    /// @ct_contract(id = NetWriteConnTcpCtrl, public_only, tx_modes(tx, sink_pub_secret), dae_len(tx = 1514), ret = usize(0..=1514))
    pub fn write_conn_tcp_ctrl_frame(
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        peer_ip: &[u8; 4],
        peer_is_ipv6: bool,
        local_ip6: &[u8; 16],
        peer_ip6: &[u8; 16],
        ip_id: u16,
        local_port: u16,
        peer_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        with_mss_opt: bool,
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
            n <= MIN_TX_BUF_LEN,
    {
        let empty: [u8; 0] = [];
        if peer_is_ipv6 {
            if with_mss_opt {
                write_tcp_ipv6_frame(
                    tx,
                    dst_mac,
                    my_mac,
                    local_ip6,
                    peer_ip6,
                    local_port,
                    peer_port,
                    seq,
                    ack,
                    flags,
                    window,
                    true,
                    &empty,
                )
            } else {
                write_tcp_ipv6_frame(
                    tx,
                    dst_mac,
                    my_mac,
                    local_ip6,
                    peer_ip6,
                    local_port,
                    peer_port,
                    seq,
                    ack,
                    flags,
                    window,
                    false,
                    &empty,
                )
            }
        } else if with_mss_opt {
            write_tcp_ipv4_frame(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                window,
                true,
                &empty,
            )
        } else {
            write_tcp_ipv4_frame(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                flags,
                window,
                false,
                &empty,
            )
        }
    }

    /// Emit a stateless `SYN|ACK` frame, appending the RFC 7323 Window Scale (`0`) option
    /// (`8 B` aligned) iff the client `SYN` offered Window Scale (`with_wscale_opt == true`).
    #[inline(never)]
    pub(crate) fn write_syn_ack_frame_wscale(
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        peer_ip: &[u8; 4],
        peer_is_ipv6: bool,
        local_ip6: &[u8; 16],
        peer_ip6: &[u8; 16],
        ip_id: u16,
        local_port: u16,
        peer_port: u16,
        seq: u32,
        ack: u32,
        window: u16,
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
            n <= MIN_TX_BUF_LEN,
    {
        let empty: [u8; 0] = [];
        if peer_is_ipv6 {
            write_tcp_ipv6_frame_syn_opts(
                tx,
                dst_mac,
                my_mac,
                local_ip6,
                peer_ip6,
                local_port,
                peer_port,
                seq,
                ack,
                TCP_SYN | TCP_ACK,
                window,
                2,
                &empty,
            )
        } else {
            write_tcp_ipv4_frame_syn_opts(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                TCP_SYN | TCP_ACK,
                window,
                2,
                &empty,
            )
        }
    }

    #[inline(never)]
    pub(crate) fn write_syn_ack_frame_no_wscale(
        tx: &mut [u8],
        dst_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        peer_ip: &[u8; 4],
        peer_is_ipv6: bool,
        local_ip6: &[u8; 16],
        peer_ip6: &[u8; 16],
        ip_id: u16,
        local_port: u16,
        peer_port: u16,
        seq: u32,
        ack: u32,
        window: u16,
    ) -> (n: usize)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
            n <= MIN_TX_BUF_LEN,
    {
        let empty: [u8; 0] = [];
        if peer_is_ipv6 {
            write_tcp_ipv6_frame_syn_opts(
                tx,
                dst_mac,
                my_mac,
                local_ip6,
                peer_ip6,
                local_port,
                peer_port,
                seq,
                ack,
                TCP_SYN | TCP_ACK,
                window,
                1,
                &empty,
            )
        } else {
            write_tcp_ipv4_frame_syn_opts(
                tx,
                dst_mac,
                my_mac,
                my_ip,
                peer_ip,
                ip_id,
                local_port,
                peer_port,
                seq,
                ack,
                TCP_SYN | TCP_ACK,
                window,
                1,
                &empty,
            )
        }
    }

    #[inline]
    pub fn is_reclaimable(&self) -> bool {
        self.state == TCP_CLOSED || self.state == TCP_FIN_WAIT_2 || self.fin_acked
    }

    pub open spec fn spec_effective_send_wnd(&self) -> usize {
        let ws: u8 = if self.peer_wscale <= TCP_MAX_WSCALE {
            self.peer_wscale
        } else {
            TCP_MAX_WSCALE
        };
        let scaled: usize = (self.peer_wnd as usize) << (ws as usize);
        let cw: usize = self.cwnd as usize;
        let w1 = if scaled < cw { scaled } else { cw };
        if w1 < TCP_SEND_WND {
            w1
        } else {
            TCP_SEND_WND
        }
    }

    #[inline(never)]
    pub(crate) fn effective_send_wnd(&self) -> (w: usize)
        ensures
            w == self.spec_effective_send_wnd(),
            w <= TCP_SEND_WND,
    {
        let ws: u8 = if self.peer_wscale <= TCP_MAX_WSCALE {
            self.peer_wscale
        } else {
            TCP_MAX_WSCALE
        };
        let scaled: usize = (self.peer_wnd as usize) << (ws as usize);
        let cw: usize = self.cwnd as usize;
        let w1 = if scaled < cw { scaled } else { cw };
        if w1 < TCP_SEND_WND {
            w1
        } else {
            TCP_SEND_WND
        }
    }

    /// Advance RFC 5681 `cwnd` on a cumulative forward ACK (`newly_acked > 0`).
    /// Division-free: Congestion Avoidance uses a byte-counted `cwnd_cnt` accumulator.
    #[inline]
    fn cc_on_ack(&mut self, newly_acked: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).tx_acked == old(self).tx_acked,
            final(self).tx_sent == old(self).tx_sent,
            final(self).tx_max_sent == old(self).tx_max_sent,
            final(self).tx_len == old(self).tx_len,
            final(self).rx_len == old(self).rx_len,
            final(self).hs_len == old(self).hs_len,
            final(self).http_req_len == old(self).http_req_len,
            final(self).http_req_consumed == old(self).http_req_consumed,
            final(self).http_enc_len == old(self).http_enc_len,
            final(self).num_http_recs == old(self).num_http_recs,
            final(self).s_ap_seq_base == old(self).s_ap_seq_base,
            final(self).state == old(self).state,
            final(self).tls_stage == old(self).tls_stage,
            final(self).fin_sent == old(self).fin_sent,
            final(self).fin_acked == old(self).fin_acked,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
            final(self).fast_retx_recovery == old(self).fast_retx_recovery,
            final(self).dup_ack_count == old(self).dup_ack_count,
            final(self).tx_base_seq == old(self).tx_base_seq,
            final(self).peer_fin_rcvd == old(self).peer_fin_rcvd,
            final(self).keys == old(self).keys,
            final(self).cached_resp == old(self).cached_resp,
    {
        if newly_acked == 0 {
            return;
        }
        let max_wnd: u32 = TCP_SEND_WND as u32;
        let min_cwnd: u32 = (2 * TCP_MIN_MSS) as u32;
        let inc: u32 = if newly_acked <= TCP_SEND_WND {
            newly_acked as u32
        } else {
            max_wnd
        };
        let cur_cwnd = if self.cwnd < min_cwnd {
            min_cwnd
        } else if self.cwnd > max_wnd {
            max_wnd
        } else {
            self.cwnd
        };
        if cur_cwnd < self.ssthresh {
            let next = cur_cwnd + inc;
            self.cwnd = if next < max_wnd { next } else { max_wnd };
        } else {
            let eff_mss: u32 = self.effective_mss() as u32;
            let acc_in = if self.cwnd_cnt <= max_wnd {
                self.cwnd_cnt
            } else {
                max_wnd
            };
            let acc = acc_in + inc;
            if acc >= cur_cwnd {
                let rem = acc - cur_cwnd;
                self.cwnd_cnt = if rem <= max_wnd { rem } else { max_wnd };
                let next = cur_cwnd + eff_mss;
                self.cwnd = if next < max_wnd { next } else { max_wnd };
            } else {
                self.cwnd_cnt = acc;
                self.cwnd = cur_cwnd;
            }
        }
    }

    /// Update RFC 5681 `ssthresh` and `cwnd` on 3-dup-ACK fast retransmit (`is_rto == false`)
    /// or retransmission timeout (`is_rto == true`).
    #[inline(never)]
    #[allow(clippy::implicit_saturating_sub)]
    fn cc_on_loss(&mut self, is_rto: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).tx_acked == old(self).tx_acked,
            final(self).tx_sent == old(self).tx_sent,
            final(self).tx_max_sent == old(self).tx_max_sent,
            final(self).tx_len == old(self).tx_len,
            final(self).rx_len == old(self).rx_len,
            final(self).hs_len == old(self).hs_len,
            final(self).http_req_len == old(self).http_req_len,
            final(self).http_req_consumed == old(self).http_req_consumed,
            final(self).http_enc_len == old(self).http_enc_len,
            final(self).num_http_recs == old(self).num_http_recs,
            final(self).s_ap_seq_base == old(self).s_ap_seq_base,
            final(self).state == old(self).state,
            final(self).tls_stage == old(self).tls_stage,
            final(self).fin_sent == old(self).fin_sent,
            final(self).fin_acked == old(self).fin_acked,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
            final(self).fast_retx_recovery == old(self).fast_retx_recovery,
            final(self).dup_ack_count == old(self).dup_ack_count,
            final(self).tx_base_seq == old(self).tx_base_seq,
            final(self).peer_fin_rcvd == old(self).peer_fin_rcvd,
            final(self).keys == old(self).keys,
            final(self).cached_resp == old(self).cached_resp,
            final(self).peer_mac == old(self).peer_mac,
            final(self).peer_ip == old(self).peer_ip,
            final(self).peer_ip6 == old(self).peer_ip6,
            final(self).local_ip6 == old(self).local_ip6,
            final(self).peer_is_ipv6 == old(self).peer_is_ipv6,
            final(self).peer_port == old(self).peer_port,
            final(self).local_port == old(self).local_port,
            final(self).rcv_nxt == old(self).rcv_nxt,
    {
        let max_wnd: u32 = TCP_SEND_WND as u32;
        let eff_mss: u32 = self.effective_mss() as u32;
        let floor_wnd: u32 = 2 * eff_mss;
        let snd_max = self.tx_max_sent as usize;
        let in_flight = if snd_max > self.tx_acked {
            snd_max - self.tx_acked
        } else {
            0
        };
        let half_usize = in_flight >> 1usize;
        let half: u32 = if half_usize <= TCP_SEND_WND {
            half_usize as u32
        } else {
            max_wnd
        };
        let new_ssthresh = if half < floor_wnd {
            floor_wnd
        } else if half > max_wnd {
            max_wnd
        } else {
            half
        };
        self.ssthresh = new_ssthresh;
        if is_rto {
            self.cwnd = if TCP_INIT_CWND <= new_ssthresh {
                TCP_INIT_CWND
            } else {
                new_ssthresh
            };
        } else {
            self.cwnd = new_ssthresh;
        }
        self.cwnd_cnt = 0;
    }

    pub open spec fn spec_can_emit_tx(&self) -> bool {
        let eff_wnd = self.spec_effective_send_wnd();
        if self.state == TCP_CLOSED
            || self.fin_sent
            || self.tx_sent >= self.tx_len
            || self.tx_acked > self.tx_sent
        {
            false
        } else {
            let in_flight = (self.tx_sent - self.tx_acked) as usize;
            if in_flight >= eff_wnd {
                false
            } else {
                let avail_wnd = (eff_wnd - in_flight) as usize;
                let hs_len = if self.hs_len <= TLS_HS_CAP {
                    self.hs_len
                } else {
                    TLS_HS_CAP
                };
                if self.resp_ready && self.tx_sent >= hs_len {
                    let app_off = (self.tx_sent - hs_len) as usize;
                    if app_off < self.http_enc_len {
                        let in_rec = app_off % TLS_APP_RECORD_MAX_ENC;
                        let to_rec_end = (TLS_APP_RECORD_MAX_ENC - in_rec) as usize;
                        let rem_app = (self.http_enc_len - app_off) as usize;
                        let rec_rem = if rem_app < to_rec_end {
                            rem_app
                        } else {
                            to_rec_end
                        };
                        !(in_flight > 0
                            && eff_wnd >= rec_rem + RECORD_PACE_SLACK
                            && avail_wnd < rec_rem)
                    } else {
                        true
                    }
                } else {
                    true
                }
            }
        }
    }

    /// Returns `true` when this connection has unsent bytes that can be emitted now
    /// without splitting an outbound `16 KiB` TLS 1.3 application-data record across a
    /// narrow remaining send window while `> 2 MSS` are already in flight.
    #[inline(never)]
    pub(crate) fn can_emit_tx(&self) -> (ok: bool)
        ensures
            ok == self.spec_can_emit_tx(),
    {
        if self.state == TCP_CLOSED
            || self.fin_sent
            || self.tx_sent >= self.tx_len
            || self.tx_acked > self.tx_sent
        {
            return false;
        }
        let eff_wnd = self.effective_send_wnd();
        let in_flight = self.tx_sent - self.tx_acked;
        if in_flight >= eff_wnd {
            return false;
        }
        let avail_wnd = eff_wnd - in_flight;
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        if self.resp_ready && self.tx_sent >= hs_len {
            let app_off = self.tx_sent - hs_len;
            if app_off < self.http_enc_len {
                let in_rec = app_off % TLS_APP_RECORD_MAX_ENC;
                let to_rec_end = TLS_APP_RECORD_MAX_ENC - in_rec;
                let rem_app = self.http_enc_len - app_off;
                let rec_rem = if rem_app < to_rec_end {
                    rem_app
                } else {
                    to_rec_end
                };
                if in_flight > 0
                    && eff_wnd >= rec_rem + RECORD_PACE_SLACK
                    && avail_wnd < rec_rem
                {
                    return false;
                }
            }
        }
        true
    }

    #[inline]
    pub fn effective_mss(&self) -> (m: usize)
        ensures
            536 <= m,
            m <= (if self.peer_is_ipv6 { TCP_MSS } else { TCP_MSS_V4 }),
    {
        clamp_peer_mss(self.peer_mss, self.peer_is_ipv6) as usize
    }

    #[inline]
    pub fn set_peer_mss(&mut self, raw_mss: u16)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.peer_mss = clamp_peer_mss(raw_mss, self.peer_is_ipv6);
    }

    /// Returns `true` when an established HTTP/1.1 keep-alive session is cleanly idle
    /// between requests (`idle_ticks >= 1`), allowing new 3WHS-verified clients to
    /// reclaim a slot when all 128 slots are occupied.
    #[inline]
    pub fn is_idle_keepalive(&self) -> bool {
        self.state == TCP_ESTABLISHED
            && self.tls_stage == TLS_STAGE_APP_DATA
            && !self.resp_ready
            && self.tx_len == 0
            && self.rx_len == 0
            && self.http_req_len == 0
            && self.idle_ticks >= 1
    }

    /// Returns `true` when an uncompleted handshake has stalled for >= 3 ticks (~1.5s),
    /// allowing a new 3WHS-verified client to evict slowloris / stalled handshakes
    /// without disturbing active handshakes or streaming responses.
    #[inline]
    pub fn is_stale_handshake(&self) -> bool {
        !self.resp_ready && self.idle_ticks >= 3
    }

    /// Returns `true` when a connection has made no forward progress for >= 6 ticks (~3s),
    /// or has exceeded `MAX_CYCLE_AGE_TICKS` (~30s) in a single non-idle phase (Slowloris /
    /// zero-window probe defense).
    #[inline]
    pub fn is_stalled_conn(&self) -> bool {
        self.idle_ticks >= 6 || self.cycle_age_ticks >= MAX_CYCLE_AGE_TICKS
    }

    #[inline(never)]
    pub fn consume_rx(&mut self, count: usize)
        requires
            old(self).wf(),
            count <= old(self).rx_len,
        ensures
            final(self).wf(),
            final(self).rx_len == old(self).rx_len - count,
            final(self).hs_len == old(self).hs_len,
            final(self).http_enc_len == old(self).http_enc_len,
            final(self).num_http_recs == old(self).num_http_recs,
            final(self).s_ap_seq_base == old(self).s_ap_seq_base,
            final(self).tx_len == old(self).tx_len,
            final(self).tx_sent == old(self).tx_sent,
            final(self).tx_acked == old(self).tx_acked,
            final(self).http_req_consumed == old(self).http_req_consumed,
            final(self).http_req_len == old(self).http_req_len,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
    {
        let rx_len = if self.rx_len <= TLS_RX_CAP {
            self.rx_len
        } else {
            TLS_RX_CAP
        };
        let c = if count <= rx_len { count } else { rx_len };
        let mut src: usize = c;
        while src < rx_len
            invariant
                c <= src <= rx_len,
                c == count,
                rx_len == self.rx_len,
                self.rx_len <= TLS_RX_CAP,
                self.http_req_consumed == old(self).http_req_consumed,
                self.http_req_len == old(self).http_req_len,
                self.http_req_buf@ == old(self).http_req_buf@,
                self.hs_len == old(self).hs_len,
                self.http_enc_len == old(self).http_enc_len,
                self.num_http_recs == old(self).num_http_recs,
                self.s_ap_seq_base == old(self).s_ap_seq_base,
                self.tx_acked == old(self).tx_acked,
                self.tx_sent == old(self).tx_sent,
                self.tx_max_sent == old(self).tx_max_sent,
                self.tx_len == old(self).tx_len,
                self.peer_wscale == old(self).peer_wscale,
                self.cwnd == old(self).cwnd,
                self.ssthresh == old(self).ssthresh,
                self.cwnd_cnt == old(self).cwnd_cnt,
                self.keys.wf(),
                self.cached_resp.wf(),
                self.resp_ready == old(self).resp_ready,
                self.resp_keep_alive == old(self).resp_keep_alive,
            decreases rx_len - src,
        {
            self.rx_buf[src - c] = ct_barrier_u8(self.rx_buf[src]);
            src += 1;
        }
        self.rx_len = rx_len - c;
    }

    #[inline(never)]
    pub fn consume_http_req(&mut self, count: usize)
        requires
            old(self).wf(),
            count <= old(self).http_req_len,
        ensures
            final(self).wf(),
            final(self).http_req_len == old(self).http_req_len - count,
            final(self).http_req_consumed == 0,
            final(self).rx_len == old(self).rx_len,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
    {
        let req_len = if self.http_req_len <= 16384 {
            self.http_req_len
        } else {
            16384
        };
        let c = if count <= req_len { count } else { req_len };
        let rem = req_len - c;
        if c > 0 {
            // Single forward pass over `0..req_len` avoids LLVM lowering a separate
            // `rem..req_len` tail loop to a negative-offset pointer (`(%rax, %rdx, 1)`
            // with `rdx = -c`), which `x86-ct` rejects in `ServerTlsHandleSegment`.
            let mut z: usize = 0;
            while z < req_len
                invariant
                    0 <= z <= req_len,
                    0 < c <= req_len,
                    c == count,
                    rem == req_len - c,
                    req_len == self.http_req_len,
                    self.http_req_len <= 16384,
                    self.http_req_buf@.len() == 16384,
                    forall|k: int|
                        (rem as int <= k && k < z as int) ==> self.http_req_buf@[k] == 0u8,
                    forall|k: int|
                        req_len as int <= k < 16384 ==> self.http_req_buf@[k] == 0u8,
                    self.rx_len == old(self).rx_len,
                    self.hs_len == old(self).hs_len,
                    self.http_enc_len == old(self).http_enc_len,
                    self.num_http_recs == old(self).num_http_recs,
                    self.s_ap_seq_base == old(self).s_ap_seq_base,
                    self.tx_acked == old(self).tx_acked,
                    self.tx_sent == old(self).tx_sent,
                    self.tx_max_sent == old(self).tx_max_sent,
                    self.tx_len == old(self).tx_len,
                    self.keys.wf(),
                    self.cached_resp.wf(),
                    self.resp_ready == old(self).resp_ready,
                    self.resp_keep_alive == old(self).resp_keep_alive,
                decreases req_len - z,
            {
                let b = if z < rem {
                    self.http_req_buf[z + c]
                } else {
                    0u8
                };
                // CT: prevent compiler eliding or vectorizing secret HTTP request buffer zeroization.
                self.http_req_buf[z] = ct_barrier_u8(b);
                z += 1;
            }
        }
        self.http_req_len = rem;
        self.http_req_consumed = 0;
    }

    /// Initialize this slot in `TCP_ESTABLISHED` upon receiving a valid completing `ACK`
    /// for a stateless SHA-256 SYN cookie.
    pub fn accept_syn_cookie(
        &mut self,
        peer_mac: &[u8; 6],
        peer_ip: &[u8; 4],
        peer_port: u16,
        local_port: u16,
        cookie_iss: u32,
        client_next_seq: u32,
    )
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).state == TCP_ESTABLISHED,
    {
        self.close_and_zeroize();
        self.state = TCP_ESTABLISHED;
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        self.peer_mac = *peer_mac;
        self.peer_ip = *peer_ip;
        self.peer_port = peer_port;
        self.local_port = local_port;
        self.peer_wnd = TCP_ADV_WND;
        self.peer_mss = TCP_MSS_V4 as u16;
        self.peer_wscale = 0;
        self.cwnd = TCP_INIT_CWND;
        self.ssthresh = TCP_SEND_WND as u32;
        self.cwnd_cnt = 0;
        self.iss = cookie_iss;
        self.tx_base_seq = seq_add(cookie_iss, 1);
        self.rcv_nxt = client_next_seq;
    }

    /// Initialize this slot in `TCP_ESTABLISHED` upon receiving a valid completing IPv6 `ACK`
    /// for a stateless SHA-256 SYN cookie.
    pub fn accept_syn_cookie_v6(
        &mut self,
        reply_mac: &[u8; 6],
        peer_ip6: &[u8; 16],
        local_ip6: &[u8; 16],
        peer_port: u16,
        local_port: u16,
        cookie_iss: u32,
        client_next_seq: u32,
    )
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).state == TCP_ESTABLISHED,
    {
        self.close_and_zeroize();
        self.state = TCP_ESTABLISHED;
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        self.peer_mac = *reply_mac;
        self.peer_ip6 = *peer_ip6;
        self.local_ip6 = *local_ip6;
        self.peer_is_ipv6 = true;
        self.peer_port = peer_port;
        self.local_port = local_port;
        self.peer_wnd = TCP_ADV_WND;
        self.peer_mss = TCP_MSS as u16;
        self.peer_wscale = 0;
        self.cwnd = TCP_INIT_CWND;
        self.ssthresh = TCP_SEND_WND as u32;
        self.cwnd_cnt = 0;
        self.iss = cookie_iss;
        self.tx_base_seq = seq_add(cookie_iss, 1);
        self.rcv_nxt = client_next_seq;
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
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
    {
        self.close_and_zeroize();
        self.state = TCP_SYN_RCVD;
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_HELLO;
        self.peer_mac = *peer_mac;
        self.peer_ip = *peer_ip;
        self.peer_port = peer_port;
        self.local_port = local_port;
        self.peer_wnd = TCP_ADV_WND;
        self.peer_mss = TCP_MSS_V4 as u16;
        self.peer_wscale = 0;
        self.cwnd = TCP_INIT_CWND;
        self.ssthresh = TCP_SEND_WND as u32;
        self.cwnd_cnt = 0;
        self.iss = iss;
        self.tx_base_seq = seq_add(iss, 1);
        self.rcv_nxt = seq_add(peer_isn, 1);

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
    fn compute_wnd_cap(&self, allow_zwp: bool, max_frame_payload: usize) -> (cap: usize)
        requires
            self.wf(),
        ensures
            cap <= max_frame_payload,
    {
        let eff_wnd = self.effective_send_wnd();
        let in_flight = self.tx_sent - self.tx_acked;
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
        if eff_avail < max_frame_payload {
            eff_avail
        } else {
            max_frame_payload
        }
    }

    fn send_next_hs_chunk(
        &mut self,
        max_send: usize,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (n: usize)
        requires
            old(self).wf(),
            old(self).state != TCP_CLOSED,
            !old(self).fin_sent,
            old(self).tx_sent < old(self).hs_len,
            old(self).tx_sent < old(self).tx_len,
            1 <= max_send <= TCP_MSS_V4,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            n <= final(tx)@.len(),
    {
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        let start = if self.tx_sent < hs_len {
            self.tx_sent
        } else {
            0
        };
        let rem = hs_len - start;
        let chunk = if rem < max_send { rem } else { max_send };
        let chunk = uws_tls::primitives::ct_barrier_u64(chunk as u64) as usize;
        if chunk > TCP_MSS_V4 || chunk == 0 {
            return 0;
        }
        let seq = seq_add(self.tx_base_seq, start as u32);
        self.tx_sent = start + chunk;
        if self.tx_sent > self.tx_max_sent as usize {
            self.tx_max_sent = self.tx_sent as u32;
        }
        let is_last_close = ((self.resp_ready && !self.resp_keep_alive)
            || self.tls_stage == TLS_STAGE_FATAL_ALERT
            || self.peer_fin_rcvd)
            && self.tx_sent >= self.tx_len;
        let flags = if is_last_close {
            self.fin_sent = true;
            self.state = if self.peer_fin_rcvd {
                TCP_LAST_ACK
            } else {
                TCP_FIN_WAIT_1
            };
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let mut hs_chunk = [0u8; TCP_MSS_V4];
        let mut i: usize = 0;
        while i < chunk
            invariant
                i <= chunk,
                chunk <= TCP_MSS_V4,
                start + chunk <= TLS_HS_CAP,
                self.hs_buf@.len() == TLS_HS_CAP,
                hs_chunk@.len() == TCP_MSS_V4,
            decreases chunk - i,
        {
            hs_chunk[i] = self.hs_buf[start + i];
            i += 1;
        }
        Self::write_conn_tcp_frame_ex(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            seq,
            self.rcv_nxt,
            flags,
            &hs_chunk[..chunk],
            0,
            hw_offloads,
            meta_out,
        )
    }

    #[inline(never)]
    fn send_next_app_chunk<'a>(
        &mut self,
        content: &Content<'a>,
        app_off: usize,
        max_send: usize,
        eff_mss: usize,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(self).state != TCP_CLOSED,
            !old(self).fin_sent,
            old(self).resp_ready,
            old(self).tx_sent >= old(self).hs_len,
            old(self).tx_sent < old(self).tx_len,
            app_off == old(self).tx_sent - old(self).hs_len,
            app_off < old(self).http_enc_len,
            1 <= max_send <= TLS_APP_RECORD_MAX_ENC,
            536 <= eff_mss <= TCP_MSS_V4,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let rec_idx = app_off / TLS_APP_RECORD_MAX_ENC;
        let in_rec = app_off % TLS_APP_RECORD_MAX_ENC;
        if rec_idx > 0x0010_0000 {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            return None;
        }
        let pt_off = rec_idx * TLS_APP_RECORD_MAX_PT;
        let total_http = self.cached_resp.len();
        if pt_off >= total_http {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            return None;
        }
        let rem_http = total_http - pt_off;
        let max_pt = if rem_http < TLS_APP_RECORD_MAX_PT {
            rem_http
        } else {
            TLS_APP_RECORD_MAX_PT
        };
        let mut pt_chunk = [0u8; TLS_APP_RECORD_MAX_PT];
        let written =
            self.cached_resp
                .copy_range(content, pt_off, &mut pt_chunk[..max_pt]);
        if written == 0 || written > max_pt {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            return None;
        }
        // Keep `rec_out` stack-local so `BUFFERS.tx` is never passed into `seal_app_record` (RP-1).
        let mut rec_out = [0u8; TLS_APP_RECORD_MAX_ENC];
        let rec_n = self.keys.seal_app_record(
            self.s_ap_seq_base + (rec_idx as u64),
            TLS_CONTENT_APPLICATION_DATA,
            &pt_chunk[..written],
            &mut rec_out,
        );
        if rec_n > TLS_APP_RECORD_MAX_ENC || in_rec >= rec_n {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            return None;
        }
        let avail = rec_n - in_rec;
        let rem_tx = self.tx_len - self.tx_sent;
        let limit = if rem_tx < max_send { rem_tx } else { max_send };
        let send_len = if avail < limit { avail } else { limit };
        if send_len == 0 {
            return None;
        }
        let gso_size: u16 = if send_len > eff_mss {
            eff_mss as u16
        } else {
            0u16
        };
        let seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
        self.tx_sent = self.tx_sent + send_len;
        if self.tx_sent > self.tx_max_sent as usize {
            self.tx_max_sent = self.tx_sent as u32;
        }
        let is_last_close = !self.resp_keep_alive && self.tx_sent >= self.tx_len;
        let flags = if is_last_close {
            self.fin_sent = true;
            self.state = if self.peer_fin_rcvd {
                TCP_LAST_ACK
            } else {
                TCP_FIN_WAIT_1
            };
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let n = Self::write_conn_tcp_frame_ex(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            seq,
            self.rcv_nxt,
            flags,
            &rec_out[in_rec..in_rec + send_len],
            gso_size,
            hw_offloads,
            meta_out,
        );
        if n > 0 {
            Some(n)
        } else {
            None
        }
    }

    #[inline(never)]
    fn send_next_alert_chunk(
        &mut self,
        app_off: usize,
        max_send: usize,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(self).state != TCP_CLOSED,
            !old(self).fin_sent,
            old(self).resp_ready,
            old(self).tx_sent >= old(self).hs_len,
            old(self).tx_sent < old(self).tx_len,
            app_off == old(self).tx_sent - old(self).hs_len,
            app_off >= old(self).http_enc_len,
            1 <= max_send <= TCP_MSS_V4,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let in_alert = app_off - self.http_enc_len;
        let close_notify: [u8; 2] = [0x01, 0x00];
        let mut alert_rec = [0u8; 32];
        let alert_n = self.keys.seal_app_record(
            self.s_ap_seq_base + (self.num_http_recs as u64),
            TLS_CONTENT_ALERT,
            &close_notify,
            &mut alert_rec,
        );
        if alert_n > 32 || in_alert >= alert_n {
            self.fin_sent = true;
            self.state = TCP_FIN_WAIT_1;
            return None;
        }
        let avail = alert_n - in_alert;
        let rem_tx = self.tx_len - self.tx_sent;
        let limit = if rem_tx < max_send { rem_tx } else { max_send };
        let send_len = if avail < limit { avail } else { limit };
        if send_len == 0 {
            return None;
        }
        let seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
        self.tx_sent = self.tx_sent + send_len;
        if self.tx_sent > self.tx_max_sent as usize {
            self.tx_max_sent = self.tx_sent as u32;
        }
        let is_last = self.tx_sent >= self.tx_len;
        let flags = if is_last {
            self.fin_sent = true;
            self.state = if self.peer_fin_rcvd {
                TCP_LAST_ACK
            } else {
                TCP_FIN_WAIT_1
            };
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let n = Self::write_conn_tcp_frame_ex(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            seq,
            self.rcv_nxt,
            flags,
            &alert_rec[in_alert..in_alert + send_len],
            0,
            hw_offloads,
            meta_out,
        );
        if n > 0 {
            Some(n)
        } else {
            None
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
        let mut meta = TxMeta::plain();
        self.send_next_chunk_inner(content, my_mac, my_ip, ip_id, tx, false, 0, &mut meta)
    }

    #[inline(never)]
    /// @ct_contract(id = ServerTlsSendChunk, content, allow_out_buf(meta_out), exit_pub(meta_out), alt_exit_pub(meta_out, 0..8), tx_modes(tx, sink_pub_secret), len(tx = 16352), alt_untouched(tx), ret = opt_usize(0..=16352))
    fn send_next_chunk_inner<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        allow_zwp: bool,
        hw_offloads: u8,
        meta_out: &mut TxMeta,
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
        *meta_out = TxMeta::plain();
        if self.state == TCP_CLOSED || self.fin_sent || self.tx_sent >= self.tx_len {
            return None;
        }
        let eff_mss = self.effective_mss();
        let max_frame_payload = if tx.len() >= MAX_TX_FRAME_LEN {
            TLS_APP_RECORD_MAX_ENC
        } else {
            eff_mss
        };
        let max_send = uws_tls::primitives::ct_barrier_u64(
            self.compute_wnd_cap(allow_zwp, max_frame_payload) as u64,
        ) as usize;
        if max_send == 0 {
            return None;
        }
        let single_max = if max_send < eff_mss { max_send } else { eff_mss };

        // 1. Handshake flight region: `0 .. self.hs_len`
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        if self.tx_sent < hs_len {
            let n = self.send_next_hs_chunk(
                single_max,
                my_mac,
                my_ip,
                ip_id,
                tx,
                hw_offloads,
                meta_out,
            );
            return Some(n);
        }

        if !self.resp_ready {
            return None;
        }

        let app_off = self.tx_sent - hs_len;

        // 2. Encrypted HTTP response region: `0 .. self.http_enc_len`
        //    Each full TLS 1.3 record holds up to `16,238 B` PT (`16,260 B` encrypted).
        //    When `tx.len() >= MAX_TX_FRAME_LEN`, emits a single-seal GSO super-frame for
        //    HW TSO (GCE) or SW GSO segmentation (QEMU SLIRP); otherwise clamps to `eff_mss`.
        if app_off < self.http_enc_len {
            if !allow_zwp && !self.can_emit_tx() {
                return None;
            }
            return self.send_next_app_chunk(
                content,
                app_off,
                max_send,
                eff_mss,
                my_mac,
                my_ip,
                ip_id,
                tx,
                hw_offloads,
                meta_out,
            );
        }

        // 3. Final 24-byte encrypted `close_notify` alert record (`!self.resp_keep_alive`)
        self.send_next_alert_chunk(
            app_off,
            single_max,
            my_mac,
            my_ip,
            ip_id,
            tx,
            hw_offloads,
            meta_out,
        )
    }

    #[inline(never)]
    /// @ct_contract(id = ServerPlanHttp, content, ret = u64)
    fn try_plan_buffered_http<'a>(&mut self, content: &Content<'a>) -> (planned: usize)
        requires
            old(self).wf(),
            !old(self).resp_ready,
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            final(self).wf(),
    {
        if self.http_req_len == 0 || self.http_req_len > 16384 {
            return 0;
        }
        let req_len = self.http_req_len;
        let (raw_release_len, origin_ok) = authenticate_and_redact_origin_verify_ct(
            &mut self.http_req_buf,
            req_len,
            &self.origin_verify_token_buf,
        );
        let release_len_raw = ct_release_usize(raw_release_len);
        let release_len = if release_len_raw <= req_len {
            release_len_raw
        } else {
            req_len
        };
        if release_len == 0 {
            return 0;
        }
        ct_release_slice(&self.http_req_buf[..release_len]);
        let parsed = parse_request_ranges(&self.http_req_buf[..release_len]);
        if parsed.status == PARSE_INCOMPLETE {
            return 0;
        }
        self.http_req_consumed = parsed.header_bytes;
        plan_cached_response_from_ranges_preauth_into(
            content,
            &self.http_req_buf[..release_len],
            &parsed,
            self.has_origin_verify_token,
            origin_ok,
            &mut self.cached_resp,
        );
        let total_http = self.cached_resp.len();
        self.resp_status = self.cached_resp.status_code;

        let raw_full = total_http / TLS_APP_RECORD_MAX_PT;
        let full_recs = if raw_full > 0x2800 {
            0x2800
        } else {
            raw_full
        };
        let rem_pt = total_http % TLS_APP_RECORD_MAX_PT;
        let clamped_rem = if rem_pt >= TLS_APP_RECORD_MAX_PT {
            0
        } else {
            rem_pt
        };
        let last_enc = if clamped_rem > 0 { clamped_rem + 22 } else { 0 };
        let http_enc = full_recs * TLS_APP_RECORD_MAX_ENC + last_enc;
        let n_recs = if clamped_rem > 0 { full_recs + 1 } else { full_recs };
        let can_keep_alive = !self.peer_fin_rcvd
            && self.cached_resp.keep_alive
            && self.s_ap_seq_base <= 0x0fff_fffe_0000_0000u64;

        self.http_enc_len = http_enc;
        self.num_http_recs = n_recs;
        self.resp_keep_alive = can_keep_alive;
        if can_keep_alive {
            self.tx_len = self.hs_len + http_enc;
            self.s_ap_seq = self.s_ap_seq_base + (n_recs as u64);
        } else {
            self.tx_len = self.hs_len + http_enc + 24;
            self.s_ap_seq = self.s_ap_seq_base + ((n_recs + 1) as u64);
            self.keys.zeroize_client_app_keys();
        }
        self.resp_ready = true;
        self.cycle_age_ticks = 0;
        1
    }

    #[inline(never)]
    fn copy_server_keys_into(
        &mut self,
        keys: &Tls13ResumableSessionKeys,
        cipher_suite: u16,
        buf_len: usize,
        total_bytes: u64,
        resumed: bool,
    )
        requires
            old(self).wf(),
            buf_len < 64,
        ensures
            final(self).wf(),
            final(self).rx_len == old(self).rx_len,
            final(self).rx_buf@ == old(self).rx_buf@,
            final(self).tls_stage == old(self).tls_stage,
            final(self).tx_len == old(self).tx_len,
    {
        self.keys.install_handshake_keys(keys, cipher_suite, buf_len, total_bytes, resumed);
    }

    #[inline(never)]
    /// @ct_contract(id = ServerParseChPadded, cap(buf = 4352), range(ch_rec_len = 0..=4096), entry_pub(buf), exit_pub(out), ret = bool_split)
    pub(crate) fn parse_ch_from_padded_buf(
        buf: &[u8; 4352],
        ch_rec_len: usize,
        out: &mut uws_tls::ClientHelloParsed,
    ) -> (ok: bool)
        requires
            ch_rec_len <= 4096,
        ensures
            ok ==> final(out).session_id_len <= 32,
    {
        parse_client_hello_record_into(&buf[..ch_rec_len], out)
    }

    #[allow(clippy::match_as_ref)]
    /// @ct_contract(id = ServerProcessRx, content, ret = u32)
    pub fn process_rx_records<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
    ) -> (res: (bool, bool, bool, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
        ensures
            final(self).wf(),
    {
        let mut just_planned = false;
        let mut hs_started = false;
        let mut hs_resumed = false;

        if self.tls_stage == TLS_STAGE_FATAL_ALERT {
            return (true, false, false, false);
        }

        if self.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO {
            let rx_len0 = if self.rx_len <= TLS_RX_CAP {
                self.rx_len
            } else {
                TLS_RX_CAP
            };
            let Some(ch_rec_len) = check_record_complete(&self.rx_buf[..rx_len0]) else {
                if rx_len0 >= 5 && (uws_tls::read_u16_be(&self.rx_buf, 3) as usize) > 4091 {
                    return (false, false, false, false);
                }
                return (true, false, false, false);
            };
            if ch_rec_len < 5 || ch_rec_len > rx_len0 || ch_rec_len > TLS_CH_MAX_RECORD {
                return (false, false, false, false);
            }
            let mut ch_rx = [0u8; 4352];
            let mut ci: usize = 0;
            while ci < 4096
                invariant
                    ci <= 4096,
                    ch_rx@.len() == 4352,
                    self.wf(),
                decreases 4096 - ci,
            {
                ch_rx[ci] = self.rx_buf[ci];
                ci = ci + 1;
            }
            let mut ti: usize = 0;
            while ti < 256
                invariant
                    ti <= 256,
                    ch_rx@.len() == 4352,
                    self.wf(),
                decreases 256 - ti,
            {
                ch_rx[4096 + ti] = 0;
                ti = ti + 1;
            }
            let mut ch = uws_tls::ClientHelloParsed::empty();
            if !Self::parse_ch_from_padded_buf(&ch_rx, ch_rec_len, &mut ch) {
                return (false, false, false, false);
            }
            if tls_cfg.cert_len == 0 || tls_cfg.cert_len > 6144 {
                return (false, false, false, false);
            }
            let cert_len = tls_cfg.cert_len;
            let mut flight_keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
            let flight_res = tls_cfg.vault.build_server_handshake_flight(
                &self.rx_buf[5..ch_rec_len],
                &ch,
                &tls_cfg.server_random,
                &tls_cfg.cached_x25519_pub,
                &tls_cfg.cert_der[..cert_len],
                tls_cfg.cert_key_alg,
                ticket_epoch_secs,
                &mut flight_keys,
                &mut self.hs_buf,
            );
            let flight_len = flight_res.flight_len;
            hs_started = true;
            hs_resumed = flight_res.resumed;
            if flight_len == 0 {
                flight_keys.zeroize();
                return (false, false, hs_started, false);
            }
            if flight_len == 7 && self.hs_buf[0] == TLS_CONTENT_ALERT {
                flight_keys.zeroize();
                self.hs_len = 7;
                self.http_enc_len = 0;
                self.num_http_recs = 0;
                self.cached_resp = CachedResponse::zeroed();
                self.resp_ready = false;
                self.resp_keep_alive = false;
                self.tx_len = 7;
                self.tx_sent = 0;
                self.tx_acked = 0;
                self.tx_max_sent = 0;
                self.keys = uws_tls::SessionKeyVault::zeroed();
                self.tls_stage = TLS_STAGE_FATAL_ALERT;
                self.consume_rx(ch_rec_len);
                return (true, false, hs_started, false);
            }
            let flen = if flight_len <= TLS_HS_CAP {
                flight_len
            } else {
                TLS_HS_CAP
            };
            self.hs_len = flen;
            self.http_enc_len = 0;
            self.num_http_recs = 0;
            self.cached_resp = CachedResponse::zeroed();
            self.resp_ready = false;
            self.resp_keep_alive = false;
            self.tx_len = flen;
            self.tx_sent = 0;
            self.tx_acked = 0;
            self.tx_max_sent = 0;
            self.copy_server_keys_into(
                &flight_keys,
                ch.cipher_suite,
                flight_res.transcript_buf_len,
                flight_res.transcript_total_bytes,
                flight_res.resumed,
            );
            flight_keys.zeroize();
            if tls_cfg.vault.copy_origin_verify_token_into(&mut self.origin_verify_token_buf) {
                self.has_origin_verify_token = true;
            } else {
                zeroize_64(&mut self.origin_verify_token_buf);
                self.has_origin_verify_token = false;
            }
            self.tls_stage = TLS_STAGE_WAIT_CLIENT_FINISHED;
            self.consume_rx(ch_rec_len);
        }

        if self.tls_stage == TLS_STAGE_APP_DATA && !self.resp_ready && self.http_req_len > 0 {
            if self.try_plan_buffered_http(content) != 0 {
                just_planned = true;
            }
        }

        let mut iter: usize = 0;
        while iter < 33 && self.tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO && !self.resp_ready
            invariant
                0 <= iter <= 33,
                self.wf(),
                content.wf(),
                content.bytes().len() <= 0x0800_0000,
            decreases 33 - iter,
        {
            iter += 1;
            let cur_rx_len = if self.rx_len <= TLS_RX_CAP {
                self.rx_len
            } else {
                TLS_RX_CAP
            };
            let Some(rec_len) = check_record_complete(&self.rx_buf[..cur_rx_len]) else {
                if cur_rx_len >= 5 && (uws_tls::read_u16_be(&self.rx_buf, 3) as usize) > 16640 {
                    return (false, false, hs_started, hs_resumed);
                }
                break;
            };
            if iter > 32 {
                return (false, false, hs_started, hs_resumed);
            }
            if rec_len > cur_rx_len {
                return (false, false, hs_started, hs_resumed);
            }
            let rtype = self.rx_buf[0];
            if rtype == TLS_CONTENT_CHANGE_CIPHER_SPEC {
                let ccs_cnt = self.ccs_rcvd & 0x0fu8;
                if self.tls_stage == TLS_STAGE_WAIT_CLIENT_FINISHED
                    && rec_len == 6
                    && self.rx_buf[5] == 0x01
                    && ccs_cnt < 2
                {
                    self.ccs_rcvd = (self.ccs_rcvd & 0xf0u8) | (ccs_cnt + 1);
                    self.consume_rx(rec_len);
                } else {
                    return (false, false, hs_started, hs_resumed);
                }
            } else if rtype == TLS_CONTENT_APPLICATION_DATA {
                if self.tls_stage == TLS_STAGE_WAIT_CLIENT_FINISHED {
                    if rec_len > 2048
                        || !Self::process_rx_wait_client_finished(
                            rec_len,
                            ticket_epoch_secs,
                            self,
                            tls_cfg,
                        )
                    {
                        return (false, false, hs_started, hs_resumed);
                    }
                } else {
                    if self.c_ap_seq == 0xffff_ffff_ffff_ffff {
                        return (false, false, hs_started, hs_resumed);
                    }
                    let mut pt = [0u8; 16640];
                    let Some((inner_type, pt_len)) = self.keys.open_app_record(
                        self.c_ap_seq,
                        &self.rx_buf[..rec_len],
                        &mut pt,
                    ) else {
                        zeroize_slice(&mut pt);
                        return (false, false, hs_started, hs_resumed);
                    };
                    self.c_ap_seq += 1;
                    self.consume_rx(rec_len);

                    if inner_type == TLS_CONTENT_APPLICATION_DATA {
                        let req_len = if self.http_req_len <= 16384 {
                            self.http_req_len
                        } else {
                            16384
                        };
                        let avail = 16384 - req_len;
                        if pt_len > avail {
                            zeroize_slice(&mut pt);
                            return (false, false, hs_started, hs_resumed);
                        }
                        let copy_len = pt_len;
                        let mut k: usize = 0;
                        while k < copy_len
                            invariant
                                0 <= k <= copy_len,
                                copy_len == pt_len,
                                pt_len <= avail,
                                pt_len <= 16640,
                                pt.len() == 16640,
                                req_len == self.http_req_len,
                                self.http_req_consumed <= self.http_req_len,
                                req_len + copy_len <= 16384,
                                self.http_req_buf@.len() == 16384,
                                forall|j: int|
                                    (req_len + copy_len) as int <= j < 16384
                                        ==> self.http_req_buf@[j] == 0u8,
                                self.rx_len <= TLS_RX_CAP,
                                self.hs_len <= TLS_HS_CAP,
                                self.http_enc_len <= 0x0b00_0000,
                                self.num_http_recs <= 0x0010_0000,
                                self.s_ap_seq_base <= 0x1000_0000_0000_0000u64,
                                self.tx_acked <= self.tx_sent,
                                self.tx_sent <= (self.tx_max_sent as usize),
                                (self.tx_max_sent as usize) <= self.tx_len,
                                self.tx_len <= 0x0b00_1000,
                                self.peer_wscale <= TCP_MAX_WSCALE,
                                (self.state == TCP_CLOSED || (2 * TCP_MIN_MSS) as u32 <= self.cwnd),
                                (self.cwnd as usize) <= TCP_SEND_WND,
                                (self.state == TCP_CLOSED || (2 * TCP_MIN_MSS) as u32 <= self.ssthresh),
                                (self.ssthresh as usize) <= TCP_SEND_WND,
                                self.keys.wf(),
                                self.cached_resp.wf(),
                                !self.resp_ready,
                                !self.resp_keep_alive,
                                self.tx_len == self.hs_len,
                            decreases copy_len - k,
                        {
                            let dst_idx = req_len + k;
                            proof {
                                assert((dst_idx & 0x3fffusize) == dst_idx) by (bit_vector)
                                    requires
                                        dst_idx < 16384;
                            }
                            // CT: prevent compiler unrolling/vectorizing secret HTTP request copy.
                            self.http_req_buf[dst_idx & 0x3fffusize] = ct_barrier_u8(pt[k]);
                            k += 1;
                        }
                        zeroize_slice(&mut pt);
                        self.http_req_len = req_len + copy_len;

                        if self.try_plan_buffered_http(content) != 0 {
                            just_planned = true;
                        }
                    } else if inner_type == TLS_CONTENT_ALERT {
                        let (is_close_notify, is_user_canceled) = if pt_len == 2 {
                            // CT: prevent secret-dependent branch or compiler folding.
                            let level = ct_barrier_u8(pt[0]);
                            let desc = ct_barrier_u8(pt[1]);
                            let is_l1 = (level == 1u8) as u8;
                            let is_l2 = (level == 2u8) as u8;
                            let is_d0 = (desc == 0x00u8) as u8;
                            let is_d90 = (desc == 90u8) as u8;
                            let cn = ct_release_bool(((is_l1 | is_l2) & is_d0) != 0);
                            let uc = ct_release_bool((is_l1 & is_d90) != 0);
                            (cn, uc)
                        } else {
                            (false, false)
                        };
                        zeroize_slice(&mut pt);
                        if is_close_notify {
                            self.http_enc_len = 0;
                            self.num_http_recs = 0;
                            self.cached_resp = CachedResponse::zeroed();
                            self.resp_keep_alive = false;
                            self.tx_len = self.hs_len + 24;
                            self.s_ap_seq = self.s_ap_seq_base + 1;
                            self.resp_ready = true;
                            self.keys.zeroize_client_app_keys();
                        } else if is_user_canceled {
                            // RFC 8446 §6.1: ignore up to 2 warning `user_canceled` (`[1, 90]`) alerts per connection.
                            let uc_cnt = self.ccs_rcvd >> 4;
                            if uc_cnt < 2 {
                                self.ccs_rcvd = ((uc_cnt + 1) << 4) | (self.ccs_rcvd & 0x0fu8);
                            } else {
                                return (false, false, hs_started, hs_resumed);
                            }
                        } else {
                            return (false, false, hs_started, hs_resumed);
                        }
                    } else {
                        zeroize_slice(&mut pt);
                        return (false, false, hs_started, hs_resumed);
                    }
                }
            } else {
                return (false, false, hs_started, hs_resumed);
            }
        }

        (true, just_planned, hs_started, hs_resumed)
    }

    fn append_rx_payload(&mut self, payload: &[u8]) -> (copied: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            copied <= payload@.len(),
            final(self).rx_len == old(self).rx_len + copied,
            final(self).resp_ready == old(self).resp_ready,
            final(self).resp_keep_alive == old(self).resp_keep_alive,
    {
        let rx_len = if self.rx_len <= TLS_RX_CAP {
            self.rx_len
        } else {
            TLS_RX_CAP
        };
        let avail = TLS_RX_CAP - rx_len;
        let copy_len = if payload.len() < avail {
            payload.len()
        } else {
            avail
        };
        let mut i: usize = 0;
        while i < copy_len
            invariant
                0 <= i <= copy_len,
                rx_len == self.rx_len,
                self.rx_len + copy_len <= TLS_RX_CAP,
                copy_len <= payload@.len(),
                self.http_req_consumed == old(self).http_req_consumed,
                self.http_req_len == old(self).http_req_len,
                self.http_req_buf@ == old(self).http_req_buf@,
                self.hs_len == old(self).hs_len,
                self.http_enc_len == old(self).http_enc_len,
                self.num_http_recs == old(self).num_http_recs,
                self.s_ap_seq_base == old(self).s_ap_seq_base,
                self.tx_acked == old(self).tx_acked,
                self.tx_sent == old(self).tx_sent,
                self.tx_max_sent == old(self).tx_max_sent,
                self.tx_len == old(self).tx_len,
                self.peer_wscale == old(self).peer_wscale,
                self.cwnd == old(self).cwnd,
                self.ssthresh == old(self).ssthresh,
                self.cwnd_cnt == old(self).cwnd_cnt,
                self.keys.wf(),
                self.cached_resp.wf(),
                self.resp_ready == old(self).resp_ready,
                self.resp_keep_alive == old(self).resp_keep_alive,
            decreases copy_len - i,
        {
            self.rx_buf[rx_len + i] = payload[i];
            i += 1;
        }
        self.rx_len = rx_len + copy_len;
        copy_len
    }

    #[inline(never)]
    fn handle_rst_or_syn(
        &mut self,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(self).state != TCP_CLOSED,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            (seg.flags & (TCP_RST | TCP_SYN)) != 0,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let fin_off_cur: u32 = if self.fin_sent { 1 } else { 0 };
        let cur_my_seq = if self.state == TCP_SYN_RCVD {
            seq_add(self.iss, 1)
        } else {
            seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off_cur))
        };
        if (seg.flags & TCP_RST) != 0 {
            if seg.seq == self.rcv_nxt {
                self.close_and_zeroize();
                return None;
            }
            if !seq_in_rcv_window(seg.seq, self.rcv_nxt) {
                return None;
            }
        }
        let is_syn_ack_retrans = (seg.flags & TCP_RST) == 0
            && self.state == TCP_SYN_RCVD
            && (seg.flags & TCP_ACK) == 0
            && seq_add(seg.seq, 1) == self.rcv_nxt;
        let seq = if is_syn_ack_retrans {
            self.iss
        } else {
            cur_my_seq
        };
        let flags = if is_syn_ack_retrans {
            TCP_SYN | TCP_ACK
        } else {
            TCP_ACK
        };
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            src_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            seq,
            self.rcv_nxt,
            flags,
            TCP_ADV_WND,
            is_syn_ack_retrans,
        );
        Some(n)
    }

    #[inline(never)]
    #[verifier::rlimit(40)]
    fn handle_ack_and_keepalive<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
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
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        let mut planned_ka = false;
        let mut hs_started = false;
        let mut hs_resumed = false;
        if (self.tx_len > 0 || self.fin_sent) && (seg.flags & TCP_ACK) != 0 {
            let base = self.tx_base_seq;
            let acked_rel = seq_sub(seg.ack, base) as usize;
            let snd_max = self.tx_max_sent as usize;
            if acked_rel <= snd_max {
                if acked_rel > self.tx_acked {
                    let newly_acked = acked_rel - self.tx_acked;
                    self.tx_acked = acked_rel;
                    if self.tx_acked > self.tx_sent {
                        self.tx_sent = self.tx_acked;
                    }
                    self.dup_ack_count = 0;
                    if self.tx_acked >= (self.fast_retx_recovery as usize) {
                        self.fast_retx_recovery = 0;
                    }
                    self.cc_on_ack(newly_acked);
                }
            } else if self.fin_sent
                && self.tx_sent == self.tx_len
                && acked_rel == self.tx_len + 1
            {
                self.tx_acked = self.tx_len;
                self.dup_ack_count = 0;
                self.fast_retx_recovery = 0;
                self.fin_acked = true;
                self.cached_resp = CachedResponse::zeroed();
                if self.state == TCP_LAST_ACK || self.peer_fin_rcvd {
                    self.close_and_zeroize();
                } else {
                    self.keys.zeroize_all();
                    zeroize_64(&mut self.origin_verify_token_buf);
                    self.zeroize_http_req_used();
                    self.http_req_consumed = 0;
                    self.http_req_len = 0;
                    if self.state == TCP_FIN_WAIT_1 {
                        self.state = TCP_FIN_WAIT_2;
                    }
                }
            }
        }

        if !self.resp_ready
            && self.tls_stage == TLS_STAGE_APP_DATA
            && self.tx_len > 0
            && self.tx_acked == self.tx_len
        {
            self.tx_base_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
            self.hs_len = 0;
            self.tx_len = 0;
            self.tx_sent = 0;
            self.tx_acked = 0;
            self.tx_max_sent = 0;
            self.dup_ack_count = 0;
            self.fast_retx_recovery = 0;
        }

        if self.resp_ready && self.resp_keep_alive && self.tx_acked == self.tx_len {
            self.tx_base_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
            if self.s_ap_seq_base <= 0x0fff_fffe_0000_0000u64 {
                self.s_ap_seq_base = self.s_ap_seq_base + (self.num_http_recs as u64);
            }
            self.s_ap_seq = self.s_ap_seq_base;
            let consumed = self.http_req_consumed;
            self.hs_len = 0;
            self.http_enc_len = 0;
            self.num_http_recs = 0;
            self.tx_len = 0;
            self.tx_sent = 0;
            self.tx_acked = 0;
            self.tx_max_sent = 0;
            self.dup_ack_count = 0;
            self.fast_retx_recovery = 0;
            self.cached_resp = CachedResponse::zeroed();
            self.resp_ready = false;
            self.resp_keep_alive = false;
            self.cycle_age_ticks = 0;
            self.consume_http_req(consumed);

            if self.rx_len > 0 || self.http_req_len > 0 {
                let (ok, planned, hs, resumed) =
                    self.process_rx_records(content, tls_cfg, ticket_epoch_secs);
                if hs {
                    hs_started = true;
                }
                if resumed {
                    hs_resumed = true;
                }
                if planned {
                    planned_ka = true;
                }
                if !ok {
                    let my_seq = self.tx_base_seq;
                    let peer_ip = self.peer_ip;
                    let peer_is_ipv6 = self.peer_is_ipv6;
                    let local_ip6 = self.local_ip6;
                    let peer_ip6 = self.peer_ip6;
                    let local_port = self.local_port;
                    let peer_port = self.peer_port;
                    let rcv_nxt = self.rcv_nxt;
                    self.close_and_zeroize();
                    let n = Self::write_conn_tcp_ctrl_frame(
                        tx,
                        src_mac,
                        my_mac,
                        my_ip,
                        &peer_ip,
                        peer_is_ipv6,
                        &local_ip6,
                        &peer_ip6,
                        ip_id,
                        local_port,
                        peer_port,
                        my_seq,
                        rcv_nxt,
                        TCP_RST | TCP_ACK,
                        0,
                        false,
                    );
                    self.last_seg_flags = ((hs_started as u8) << 1) | ((hs_resumed as u8) << 2);
                    return Some(n);
                }
            }
        }
        self.last_seg_flags =
            (planned_ka as u8) | ((hs_started as u8) << 1) | ((hs_resumed as u8) << 2);
        None
    }

    #[inline(never)]
    fn handle_incoming_fin(
        &mut self,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            old(self).state != TCP_CLOSED,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
            seg.seq.wrapping_add(seg.payload@.len() as u32) != old(self).rcv_nxt
                && (!old(self).fin_sent
                    || seg.seq.wrapping_add(seg.payload@.len() as u32).wrapping_add(1) != old(self).rcv_nxt)
                ==> (*final(self) == *old(self) && r is None),
    {
        let fin_seq = seq_add(seg.seq, seg.payload.len() as u32);
        let peer_ip = self.peer_ip;
        let peer_is_ipv6 = self.peer_is_ipv6;
        let local_ip6 = self.local_ip6;
        let peer_ip6 = self.peer_ip6;
        let local_port = self.local_port;
        let peer_port = self.peer_port;
        let my_seq: u32;
        let rcv_nxt: u32;
        let flags: u8;

        if fin_seq != self.rcv_nxt {
            if !(self.fin_sent && seq_add(fin_seq, 1) == self.rcv_nxt) {
                return None;
            }
            my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, 1));
            rcv_nxt = self.rcv_nxt;
            flags = TCP_ACK;
            if self.fin_acked {
                self.close_and_zeroize();
            }
        } else {
            self.rcv_nxt = seq_add(self.rcv_nxt, 1);
            self.peer_fin_rcvd = true;
            if self.resp_ready && self.resp_keep_alive && self.tx_len <= 0x0b00_1000 - 24 {
                self.resp_keep_alive = false;
                self.tx_len = self.hs_len + self.http_enc_len + 24;
                self.s_ap_seq = self.s_ap_seq_base + ((self.num_http_recs + 1) as u64);
                self.keys.zeroize_client_app_keys();
            }
            if !self.resp_ready && self.tx_len == 0 {
                let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
                my_seq = seq_add(self.tx_base_seq, fin_off);
                rcv_nxt = self.rcv_nxt;
                let send_fin = !self.fin_sent;
                if self.fin_acked {
                    self.close_and_zeroize();
                } else if send_fin {
                    self.fin_sent = true;
                    self.state = TCP_LAST_ACK;
                    self.keys.zeroize_all();
                    zeroize_64(&mut self.origin_verify_token_buf);
                    self.zeroize_http_req_used();
                    self.http_req_consumed = 0;
                    self.http_req_len = 0;
                    self.has_origin_verify_token = false;
                }
                flags = if send_fin {
                    TCP_FIN | TCP_ACK
                } else {
                    TCP_ACK
                };
            } else if self.tx_sent >= self.tx_len || self.fin_sent {
                let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
                my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off));
                rcv_nxt = self.rcv_nxt;
                let send_fin = !self.fin_sent;
                if send_fin {
                    self.fin_sent = true;
                    self.state = TCP_LAST_ACK;
                }
                if self.fin_acked {
                    self.close_and_zeroize();
                }
                flags = if send_fin {
                    TCP_FIN | TCP_ACK
                } else {
                    TCP_ACK
                };
            } else {
                return None;
            }
        }
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            src_mac,
            my_mac,
            my_ip,
            &peer_ip,
            peer_is_ipv6,
            &local_ip6,
            &peer_ip6,
            ip_id,
            local_port,
            peer_port,
            my_seq,
            rcv_nxt,
            flags,
            TCP_ADV_WND,
            false,
        );
        Some(n)
    }

    #[inline(never)]
    pub fn handle_segment<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
    ) -> (r: (Option<usize>, bool, bool, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r.0 matches Some(n) ==> n <= final(tx)@.len(),
    {
        let mut meta = TxMeta::plain();
        self.handle_segment_ex(
            content,
            tls_cfg,
            ticket_epoch_secs,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            seg,
            tx,
            0,
            &mut meta,
        )
    }

    pub(crate) fn handle_segment_ex<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (r: (Option<usize>, bool, bool, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r.0 matches Some(n) ==> n <= final(tx)@.len(),
    {
        let hdr = TcpSegHdr {
            src_port: seg.src_port,
            dst_port: seg.dst_port,
            seq: seg.seq,
            ack: seg.ack,
            window: seg.window,
            flags: seg.flags,
            _pad: 0,
        };
        let r = self.handle_segment_parts(
            content,
            tls_cfg,
            ticket_epoch_secs,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            &hdr,
            seg.payload,
            tx,
            hw_offloads,
            meta_out,
        );
        let flags = self.last_seg_flags;
        (r, (flags & 1) != 0, (flags & 2) != 0, (flags & 4) != 0)
    }

    #[inline(never)]
    fn process_rx_wait_client_finished(
        rec_len: usize,
        ticket_epoch_secs: u32,
        conn: &mut TlsTcpConn,
        tls_cfg: &TlsServerConfig,
    ) -> (ok: bool)
        requires
            old(conn).wf(),
            !old(conn).resp_ready,
            rec_len <= old(conn).rx_len,
            rec_len <= 2048,
        ensures
            final(conn).wf(),
    {
        let base_hs = conn.hs_len;
        let nst_opt = conn.keys.verify_client_finished_and_append_nst(
            &tls_cfg.vault,
            &conn.rx_buf[..rec_len],
            &tls_cfg.server_random,
            ticket_epoch_secs,
            &mut conn.hs_buf,
            base_hs,
        );
        if let Some(nst_len) = nst_opt {
            if nst_len > 0 && nst_len <= 128 && base_hs <= TLS_HS_CAP && 117 <= TLS_HS_CAP - base_hs
            {
                conn.hs_len = base_hs + 117;
                conn.tx_len = base_hs + 117;
                conn.s_ap_seq_base = 1;
                conn.s_ap_seq = 1;
            } else {
                conn.s_ap_seq_base = 0;
                conn.s_ap_seq = 0;
                if nst_len == 0 && conn.tx_acked == conn.tx_len {
                    conn.tx_base_seq = seq_add(conn.tx_base_seq, conn.tx_len as u32);
                    conn.hs_len = 0;
                    conn.tx_len = 0;
                    conn.tx_sent = 0;
                    conn.tx_acked = 0;
                    conn.tx_max_sent = 0;
                }
            }
        }
        if nst_opt.is_none() {
            return false;
        }
        conn.consume_rx(rec_len);
        conn.tls_stage = TLS_STAGE_APP_DATA;
        conn.c_ap_seq = 0;
        true
    }

    #[inline(never)]
    fn handle_rx_payload<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        had_pending_tx: bool,
        rx_progress_out: &mut bool,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            tls_cfg.wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            seg.payload@.len() > 0,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        *rx_progress_out = false;
        let peer_ip = self.peer_ip;
        let peer_is_ipv6 = self.peer_is_ipv6;
        let local_ip6 = self.local_ip6;
        let peer_ip6 = self.peer_ip6;
        let local_port = self.local_port;
        let peer_port = self.peer_port;
        let my_seq: u32;
        let rcv_nxt: u32;
        let flags: u8;
        let window: u16;
        let already_rcvd = seq_sub(self.rcv_nxt, seg.seq) as usize;
        if already_rcvd < seg.payload.len() {
            let new_payload = &seg.payload[already_rcvd..];
            if !self.resp_ready {
                let prev_stage = self.tls_stage;
                let prev_http_req_len = self.http_req_len;
                let copied = self.append_rx_payload(new_payload);
                self.rcv_nxt = seq_add(self.rcv_nxt, copied as u32);

                let (ok, planned, hs, resumed) =
                    self.process_rx_records(content, tls_cfg, ticket_epoch_secs);
                self.last_seg_flags = self.last_seg_flags
                    | (planned as u8)
                    | ((hs as u8) << 1)
                    | ((resumed as u8) << 2);
                if !ok {
                    let f = self.last_seg_flags & !1u8;
                    my_seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
                    rcv_nxt = self.rcv_nxt;
                    flags = TCP_RST | TCP_ACK;
                    window = 0;
                    self.close_and_zeroize();
                    self.last_seg_flags = f;
                } else {
                    let rx_progress =
                        self.tls_stage != prev_stage || self.http_req_len > prev_http_req_len;
                    *rx_progress_out = !had_pending_tx && rx_progress;
                    return None;
                }
            } else if self.resp_keep_alive {
                if self.rx_len <= TLS_RX_CAP
                    && new_payload.len() <= TLS_RX_CAP - self.rx_len
                {
                    let copied = self.append_rx_payload(new_payload);
                    self.rcv_nxt = seq_add(self.rcv_nxt, copied as u32);
                }
                return None;
            } else if self.fin_sent && ((seg.flags & TCP_FIN) == 0 || self.peer_fin_rcvd) {
                let f = self.last_seg_flags & !1u8;
                my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, 1));
                rcv_nxt = self.rcv_nxt;
                flags = TCP_RST | TCP_ACK;
                window = 0;
                self.close_and_zeroize();
                self.last_seg_flags = f;
            } else {
                self.rcv_nxt = seq_add(self.rcv_nxt, new_payload.len() as u32);
                return None;
            }
        } else {
            let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
            my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off));
            rcv_nxt = self.rcv_nxt;
            flags = TCP_ACK;
            window = TCP_ADV_WND;
            self.last_seg_flags = self.last_seg_flags & !1u8;
        }
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            src_mac,
            my_mac,
            my_ip,
            &peer_ip,
            peer_is_ipv6,
            &local_ip6,
            &peer_ip6,
            ip_id,
            local_port,
            peer_port,
            my_seq,
            rcv_nxt,
            flags,
            window,
            false,
        );
        Some(n)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    #[verifier::rlimit(60)]
    /// @ct_contract(id = ServerTlsHandleSegment, content, dae(out_flags), allow_out_buf(meta_out), exit_pub(meta_out), alt_exit_pub(meta_out, 0..8), len(payload = 0..=2048, tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_segment_parts<'a>(
        &mut self,
        content: &Content<'a>,
        tls_cfg: &TlsServerConfig,
        ticket_epoch_secs: u32,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        hdr: &TcpSegHdr,
        payload: &[u8],
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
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
        *meta_out = TxMeta::plain();
        self.last_seg_flags = 0;
        let seg = TcpSegment {
            src_port: hdr.src_port,
            dst_port: hdr.dst_port,
            seq: hdr.seq,
            ack: hdr.ack,
            flags: hdr.flags,
            window: hdr.window,
            payload,
        };
        if self.state == TCP_CLOSED {
            return None;
        }
        if (seg.flags & (TCP_RST | TCP_SYN)) != 0 {
            return self.handle_rst_or_syn(src_mac, my_mac, my_ip, ip_id, &seg, tx);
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

        // RFC 793 §3.9: reject premature future ACKs (`SEG.ACK > SND.MAX`) without
        // advancing state, updating peer metadata, or resetting `idle_ticks`.
        // Accepting up to `tx_max_sent` (`SND.MAX`) preserves cumulative ACKs that arrive
        // after a Go-Back-N retransmit rewinds `tx_sent`.
        let snd_max_chk = self.tx_max_sent as usize;
        let acked_rel_chk = seq_sub(seg.ack, self.tx_base_seq) as usize;
        let valid_fin_ack_chk = self.fin_sent
            && self.tx_sent == self.tx_len
            && acked_rel_chk == self.tx_len + 1;
        if acked_rel_chk > snd_max_chk && !valid_fin_ack_chk && acked_rel_chk < 0x8000_0000 {
            return None;
        }

        let seq_valid = seq_in_rcv_window(seg.seq, self.rcv_nxt)
            || (seg.payload.len() > 0
                && (seq_sub(self.rcv_nxt, seg.seq) as usize) < seg.payload.len());
        let had_pending_tx = self.resp_ready || self.tx_sent > self.tx_acked;
        let prev_peer_wnd = self.peer_wnd;
        let prev_tx_acked = self.tx_acked;
        let prev_tx_base = self.tx_base_seq;
        let prev_fin_acked = self.fin_acked;

        if seq_valid {
            self.peer_mac = *src_mac;
            self.peer_wnd = seg.window;

            if let Some(n) = self.handle_ack_and_keepalive(
                content,
                tls_cfg,
                ticket_epoch_secs,
                src_mac,
                my_mac,
                my_ip,
                ip_id,
                &seg,
                tx,
            ) {
                return Some(n);
            }
            if self.state == TCP_CLOSED {
                return None;
            }
        }
        let ack_progress = seq_valid
            && (self.tx_acked > prev_tx_acked
                || self.tx_base_seq != prev_tx_base
                || (self.fin_acked && !prev_fin_acked));

        // RFC 5681 §3.2: 3-duplicate-ACK fast retransmit (window updates and FIN/SYN/RST excluded;
        // does not reset `idle_ticks`).
        if seq_valid
            && !ack_progress
            && acked_rel_chk == self.tx_acked
            && self.tx_acked < (self.tx_max_sent as usize)
            && !self.fin_acked
            && seg.payload.len() == 0
            && (seg.flags & (TCP_FIN | TCP_SYN | TCP_RST)) == 0
            && seg.window == prev_peer_wnd
        {
            if self.dup_ack_count < 0xff {
                self.dup_ack_count = self.dup_ack_count + 1;
            }
            if self.fast_retx_recovery == 0 && self.dup_ack_count == 3 {
                self.cc_on_loss(false);
                self.fast_retx_recovery = self.tx_max_sent;
                self.tx_sent = self.tx_acked;
                self.fin_sent = false;
                self.state = TCP_ESTABLISHED;
            }
        }

        let mut rx_progress = false;

        // 2. Accumulate incoming TCP payload when in-order (including RFC 793 §3.3 overlapping
        //    coalesced retransmissions that start before `rcv_nxt` and extend past `rcv_nxt`).
        if seg.payload.len() > 0 {
            if let Some(n) = self.handle_rx_payload(
                content,
                tls_cfg,
                ticket_epoch_secs,
                src_mac,
                my_mac,
                my_ip,
                ip_id,
                &seg,
                had_pending_tx,
                &mut rx_progress,
                tx,
            ) {
                return Some(n);
            }
        }

        if seq_valid && (ack_progress || rx_progress) {
            self.idle_ticks = 0;
        }

        // 3. Handle incoming FIN.
        if (seg.flags & TCP_FIN) != 0 && self.state != TCP_CLOSED {
            if let Some(n) = self.handle_incoming_fin(src_mac, my_mac, my_ip, ip_id, &seg, tx) {
                return Some(n);
            }
        }

        // 4. Send next encrypted segment if we have unsent bytes ready under window pacing.
        if self.can_emit_tx() {
            return self.send_next_chunk_inner(
                content,
                my_mac,
                my_ip,
                ip_id,
                tx,
                false,
                hw_offloads,
                meta_out,
            );
        }

        // 5. If client sent payload (e.g. Finished or partial record) and we have no new data to send yet, ACK it.
        if seg.payload.len() > 0 {
            let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
            let my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off));
            let n = Self::write_conn_tcp_ctrl_frame(
                tx,
                src_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                self.peer_is_ipv6,
                &self.local_ip6,
                &self.peer_ip6,
                ip_id,
                self.local_port,
                self.peer_port,
                my_seq,
                self.rcv_nxt,
                TCP_ACK,
                TCP_ADV_WND,
                false,
            );
            return Some(n);
        }

        None
    }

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
        let mut meta = TxMeta::plain();
        self.poll_tx_ex(content, my_mac, my_ip, ip_id, tx, 0, &mut meta)
    }

    pub(crate) fn poll_tx_ex<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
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
        *meta_out = TxMeta::plain();
        if self.can_emit_tx() {
            self.send_next_chunk_inner(
                content,
                my_mac,
                my_ip,
                ip_id,
                tx,
                false,
                hw_offloads,
                meta_out,
            )
        } else {
            None
        }
    }

    /// Advance idle timer by 1 tick (~500 ms) and close + zeroize idle or completed sessions.
    #[inline(never)]
    pub fn tick_idle(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if self.state == TCP_CLOSED {
            return;
        }
        if self.state == TCP_FIN_WAIT_2 || self.fin_acked {
            self.close_and_zeroize();
            return;
        }
        if self.idle_ticks < 0xffff {
            self.idle_ticks += 1;
        }
        // RFC 7661 idle congestion window decay when idle with no bytes in flight.
        if self.tx_sent == self.tx_acked && self.idle_ticks >= 2 && self.cwnd > TCP_INIT_CWND {
            let cur = self.cwnd;
            let half = cur >> 1u32;
            proof {
                assert((cur >> 1u32) <= cur) by (bit_vector);
            }
            self.cwnd = if half > TCP_INIT_CWND {
                half
            } else {
                TCP_INIT_CWND
            };
            self.cwnd_cnt = 0;
        }
        let in_clean_idle = self.tls_stage == TLS_STAGE_APP_DATA
            && !self.resp_ready
            && self.tx_len == 0
            && self.rx_len == 0
            && self.http_req_len == self.http_req_consumed;
        if !in_clean_idle {
            if self.cycle_age_ticks < 0xffff {
                self.cycle_age_ticks += 1;
            }
            if self.cycle_age_ticks >= MAX_CYCLE_AGE_TICKS {
                self.close_and_zeroize();
                return;
            }
        }
        if self.tls_stage == TLS_STAGE_APP_DATA
            && !self.resp_ready
            && self.tx_len == 0
            && self.state == TCP_ESTABLISHED
            && !self.fin_sent
        {
            if self.idle_ticks > 30 {
                // Stage encrypted `close_notify` + `FIN` (`hs_len == 0`, `http_enc_len == 0`)
                // while retaining `s_ap_keys` / `s_ap_seq_base` until `poll_tcp_tx` transmits it.
                self.http_enc_len = 0;
                self.num_http_recs = 0;
                self.tx_acked = 0;
                self.tx_sent = 0;
                self.tx_max_sent = 0;
                self.tx_len = 24;
                self.s_ap_seq = self.s_ap_seq_base + 1;
                self.cached_resp = CachedResponse::zeroed();
                self.resp_keep_alive = false;
                self.resp_ready = true;
                self.idle_ticks = 0;
                self.cycle_age_ticks = 0;
                self.rx_len = 0;
                self.zeroize_http_req_used();
                self.http_req_consumed = 0;
                self.http_req_len = 0;
                self.has_origin_verify_token = false;
                zeroize_64(&mut self.origin_verify_token_buf);
                zeroize_slice(&mut self.rx_buf);
                self.keys.zeroize_handshake_and_client_keys();
            }
            return;
        }
        if self.idle_ticks > 6 {
            self.close_and_zeroize();
        }
    }

    /// Emit a retransmission frame if this connection still has unacknowledged SYN-ACK or TLS data.
    pub fn emit_retransmit<'a>(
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
        let mut meta = TxMeta::plain();
        self.emit_retransmit_ex(content, my_mac, my_ip, ip_id, tx, 0, &mut meta)
    }

    #[inline(always)]
    pub(crate) fn emit_retransmit_ex<'a>(
        &mut self,
        content: &Content<'a>,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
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
        *meta_out = TxMeta::plain();
        if self.state == TCP_CLOSED {
            return None;
        }
        if self.state == TCP_SYN_RCVD {
            let n = Self::write_conn_tcp_ctrl_frame(
                tx,
                &self.peer_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                self.peer_is_ipv6,
                &self.local_ip6,
                &self.peer_ip6,
                ip_id,
                self.local_port,
                self.peer_port,
                self.iss,
                self.rcv_nxt,
                TCP_SYN | TCP_ACK,
                TCP_ADV_WND,
                true,
            );
            return Some(n);
        }
        if self.tx_acked < self.tx_len && !self.fin_acked {
            self.cc_on_loss(true);
            self.tx_sent = self.tx_acked;
            self.dup_ack_count = 0;
            self.fast_retx_recovery = 0;
            // Preserve `self.tx_max_sent` (SND.MAX) across Go-Back-N rewind.
            self.fin_sent = false;
            self.state = TCP_ESTABLISHED;
            return self.send_next_chunk_inner(
                content,
                my_mac,
                my_ip,
                ip_id,
                tx,
                true,
                hw_offloads,
                meta_out,
            );
        }
        None
    }

    pub fn emit_last_ack_fin(
        &self,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        if (self.state != TCP_LAST_ACK && self.state != TCP_FIN_WAIT_1)
            || !self.fin_sent
            || self.fin_acked
            || self.tx_acked != self.tx_len
        {
            return None;
        }
        let my_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            my_seq,
            self.rcv_nxt,
            TCP_FIN | TCP_ACK,
            TCP_ADV_WND,
            false,
        );
        Some(n)
    }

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
        self.tick_idle();
        if let Some(n) = self.emit_retransmit(content, my_mac, my_ip, ip_id, tx) {
            return Some(n);
        }
        self.emit_last_ack_fin(my_mac, my_ip, ip_id, tx)
    }

    /// Inspect strictly public app-record TX scheduling metadata without touching secret keys.
    pub fn peek_app_tx_meta(&self) -> (res: Option<AppTxMeta>)
        requires
            self.wf(),
    {
        if !self.can_emit_tx() || !self.resp_ready {
            return None;
        }
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        if self.tx_sent < hs_len || self.tx_sent >= self.tx_len {
            return None;
        }
        let app_off = self.tx_sent - hs_len;
        if app_off >= self.http_enc_len {
            return None;
        }
        let rec_idx = app_off / TLS_APP_RECORD_MAX_ENC;
        let in_rec = app_off % TLS_APP_RECORD_MAX_ENC;
        if rec_idx > 0x0010_0000 {
            return None;
        }
        let eff_mss = self.effective_mss();
        let max_send = self.compute_wnd_cap(false, TLS_APP_RECORD_MAX_ENC);
        if max_send == 0 {
            return None;
        }
        let has_next_rec = rec_idx + 1 < self.num_http_recs
            && (rec_idx + 1) * TLS_APP_RECORD_MAX_PT < self.cached_resp.len();
        Some(AppTxMeta {
            rec_idx,
            in_rec,
            max_send,
            eff_mss,
            tx_sent: self.tx_sent,
            tx_len: self.tx_len,
            http_enc_len: self.http_enc_len,
            num_http_recs: self.num_http_recs,
            is_ipv6: self.peer_is_ipv6,
            has_next_rec,
        })
    }

    /// Fill a strictly PUBLIC [`BuddyReqPub`] request for app record `rec_idx` without reading
    /// any secret key/IV bytes.
    pub fn fill_buddy_app_req(
        &self,
        rec_idx: usize,
        conn_slot: u16,
        conn_gen: u16,
        req_seq: u64,
        out_req: &mut BuddyReqPub,
    ) -> (ok: bool)
        requires
            self.wf(),
    {
        if !self.resp_ready || self.state == TCP_CLOSED || self.fin_sent || rec_idx > 0x0010_0000 {
            return false;
        }
        if rec_idx >= self.num_http_recs {
            return false;
        }
        let pt_off = rec_idx * TLS_APP_RECORD_MAX_PT;
        let total_http = self.cached_resp.len();
        if pt_off >= total_http {
            return false;
        }
        let rem_http = total_http - pt_off;
        let max_pt = if rem_http < TLS_APP_RECORD_MAX_PT {
            rem_http
        } else {
            TLS_APP_RECORD_MAX_PT
        };
        out_req.req_kind = REQ_KIND_SEAL_APP_RECORD;
        out_req.cipher_suite = self.keys.s_ap_cipher_suite();
        out_req.hs_slot = 0;
        out_req._pad0 = 0;
        out_req.max_pt = max_pt as u32;
        out_req.pt_off = pt_off as u32;
        out_req.record_seq = self.s_ap_seq_base + (rec_idx as u64);
        out_req.now_unix = 0;
        out_req.conn_slot = conn_slot;
        out_req.conn_gen = conn_gen;
        out_req.ch_len = 0;
        out_req._pad1 = 0;
        out_req.resp = self.cached_resp;
        let _ = req_seq;
        true
    }

    /// Copy ONLY the pure-secret server application traffic key and IV into `out_key_iv`
    /// (`BUDDY_TX_SEC`, intentionally excluding `cipher_suite`).
    pub fn copy_s_ap_key_iv(&self, out_key_iv: &mut BuddyAeadKeyIv) {
        self.keys
            .copy_s_ap_key_iv(&mut out_key_iv.key, &mut out_key_iv.iv);
    }

    /// Build ONLY the L2+L3+L4 header (`54 B` IPv4 / `74 B` IPv6) for a pre-sealed full
    /// TLS app record `rec_idx` of length `rec_n` in `BuddyCtZone`, advancing `tx_sent`.
    /// Never reads ciphertext payload bytes.
    #[allow(clippy::manual_is_multiple_of)]
    pub fn commit_presealed_app_record_hdr(
        &mut self,
        rec_idx: usize,
        rec_n: usize,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        hw_offloads: u8,
        hdr_buf: &mut [u8; 128],
        meta_out: &mut TxMeta,
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        *meta_out = TxMeta::plain();
        if !self.can_emit_tx() || !self.resp_ready || rec_n < 23 || rec_n > TLS_APP_RECORD_MAX_ENC {
            return None;
        }
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        if self.tx_sent < hs_len || self.tx_sent >= self.tx_len {
            return None;
        }
        let app_off = self.tx_sent - hs_len;
        if app_off >= self.http_enc_len {
            return None;
        }
        if app_off / TLS_APP_RECORD_MAX_ENC != rec_idx || (app_off % TLS_APP_RECORD_MAX_ENC) != 0 {
            return None;
        }
        let eff_mss = self.effective_mss();
        let max_send = self.compute_wnd_cap(false, TLS_APP_RECORD_MAX_ENC);
        let rem_tx = self.tx_len - self.tx_sent;
        if rec_n > max_send || rec_n > rem_tx || rec_n > self.http_enc_len - app_off {
            return None;
        }
        let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
        let hw_tso = hw_csum
            && if self.peer_is_ipv6 {
                (hw_offloads & TX_OFFLOAD_TSO6) != 0
            } else {
                (hw_offloads & TX_OFFLOAD_TSO4) != 0
            };
        if !hw_csum || (rec_n > eff_mss && !hw_tso) {
            return None;
        }
        let gso_size: u16 = if rec_n > eff_mss {
            eff_mss as u16
        } else {
            0u16
        };
        let seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
        let new_tx_sent = self.tx_sent + rec_n;
        let is_last_close = !self.resp_keep_alive && new_tx_sent >= self.tx_len;
        let flags = if is_last_close {
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let hdr_n = if self.peer_is_ipv6 {
            write_tcp_ipv6_hdr_sg2(
                hdr_buf,
                &self.peer_mac,
                my_mac,
                &self.local_ip6,
                &self.peer_ip6,
                self.local_port,
                self.peer_port,
                seq,
                self.rcv_nxt,
                flags,
                TCP_ADV_WND,
                rec_n,
                gso_size,
                hw_offloads,
                meta_out,
            )
        } else {
            write_tcp_ipv4_hdr_sg2(
                hdr_buf,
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
                rec_n,
                gso_size,
                hw_offloads,
                meta_out,
            )
        };
        if hdr_n == 0 {
            return None;
        }
        self.tx_sent = new_tx_sent;
        if self.tx_sent > self.tx_max_sent as usize {
            self.tx_max_sent = self.tx_sent as u32;
        }
        if is_last_close {
            self.fin_sent = true;
            self.state = if self.peer_fin_rcvd {
                TCP_LAST_ACK
            } else {
                TCP_FIN_WAIT_1
            };
        }
        Some(hdr_n)
    }

    /// Frame a pre-sealed TLS app record `rec_idx` by copying from `ct_slice` into `tx`
    /// (SW-GSO / non-SG2 fallback path), advancing `tx_sent`.
    /// Write the L2/L3/L4 header for a pre-sealed application record `(rec_idx, rec_n)`
    /// into `tx` for the SW copy/GSO fallback (without copying payload bytes via `memcpy`),
    /// returning `Some((hdr_len, in_rec, send_len))` and advancing `tx_sent`.
    #[allow(clippy::manual_is_multiple_of)]
    pub fn commit_presealed_app_record_copy(
        &mut self,
        rec_idx: usize,
        rec_n: usize,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        hw_offloads: u8,
        hdr_buf: &mut [u8; 128],
        tx_cap: usize,
        meta_out: &mut TxMeta,
    ) -> (r: Option<(usize, usize, usize)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Some((hdr_n, in_rec, send_len)) ==> (
                hdr_n <= 128
                    && send_len <= MAX_TX_FRAME_LEN
                    && hdr_n + send_len <= tx_cap
                    && in_rec + send_len <= rec_n
            ),
    {
        *meta_out = TxMeta::plain();
        if !self.can_emit_tx() || !self.resp_ready {
            return None;
        }
        if rec_n < 23 || rec_n > TLS_APP_RECORD_MAX_ENC {
            return None;
        }
        let hs_len = if self.hs_len <= TLS_HS_CAP {
            self.hs_len
        } else {
            TLS_HS_CAP
        };
        if self.tx_sent < hs_len || self.tx_sent >= self.tx_len {
            return None;
        }
        let app_off = self.tx_sent - hs_len;
        if app_off >= self.http_enc_len {
            return None;
        }
        let in_rec = app_off % TLS_APP_RECORD_MAX_ENC;
        if app_off / TLS_APP_RECORD_MAX_ENC != rec_idx || in_rec >= rec_n {
            return None;
        }
        let eff_mss = self.effective_mss();
        let max_send = self.compute_wnd_cap(false, TLS_APP_RECORD_MAX_ENC);
        let avail = rec_n - in_rec;
        let rem_tx = self.tx_len - self.tx_sent;
        let limit = if rem_tx < max_send { rem_tx } else { max_send };
        let send_len = if avail < limit { avail } else { limit };
        let hdr_need: usize = if self.peer_is_ipv6 {
            ETH_HDR_LEN + IPV6_HDR_LEN + TCP_MIN_HDR_LEN
        } else {
            ETH_HDR_LEN + IPV4_HDR_LEN + TCP_MIN_HDR_LEN
        };
        if send_len == 0
            || hdr_buf.len() < hdr_need
            || tx_cap < hdr_need
            || send_len > tx_cap - hdr_need
        {
            return None;
        }
        if send_len > MAX_TX_FRAME_LEN - hdr_need {
            return None;
        }
        let gso_size: u16 = if send_len > eff_mss {
            eff_mss as u16
        } else {
            0u16
        };
        let seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
        let new_tx_sent = self.tx_sent + send_len;
        let is_last_close = !self.resp_keep_alive && new_tx_sent >= self.tx_len;
        let flags = if is_last_close {
            TCP_FIN | TCP_PSH | TCP_ACK
        } else {
            TCP_PSH | TCP_ACK
        };
        let hdr_offloads = hw_offloads | TX_OFFLOAD_CSUM | TX_OFFLOAD_TSO4 | TX_OFFLOAD_TSO6;
        let hdr_n = if self.peer_is_ipv6 {
            write_tcp_ipv6_hdr_sg2(
                hdr_buf,
                &self.peer_mac,
                my_mac,
                &self.local_ip6,
                &self.peer_ip6,
                self.local_port,
                self.peer_port,
                seq,
                self.rcv_nxt,
                flags,
                TCP_ADV_WND,
                send_len,
                gso_size,
                hdr_offloads,
                meta_out,
            )
        } else {
            write_tcp_ipv4_hdr_sg2(
                hdr_buf,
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
                send_len,
                gso_size,
                hdr_offloads,
                meta_out,
            )
        };
        if hdr_n != hdr_need {
            return None;
        }
        self.tx_sent = new_tx_sent;
        if self.tx_sent > self.tx_max_sent as usize {
            self.tx_max_sent = self.tx_sent as u32;
        }
        if is_last_close {
            self.fin_sent = true;
            self.state = if self.peer_fin_rcvd {
                TCP_LAST_ACK
            } else {
                TCP_FIN_WAIT_1
            };
        }
        Some((hdr_n, in_rec, send_len))
    }

    /// Copy `copy_prefix` bytes of the public TLS RX staging prefix `self.rx_buf[..copy_prefix]`
    /// into `out_ch_wire[..copy_prefix]` for idle-buddy ClientHello offload.
    ///
    /// Kept `#[inline(never)]` so M3 binds `&self` as a single `TlsTcpConn` slot (`len == stride`),
    /// proving `[0..2048)` strictly disjoint from the slot's secret fields (`>= 24328`).
    #[inline(never)]
    pub fn copy_rx_prefix(
        &self,
        copy_prefix: usize,
        out_ch_wire: &mut [u8; crate::buddy::BUDDY_CH_WIRE_CAP],
    )
        requires
            self.wf(),
            copy_prefix <= crate::buddy::BUDDY_CH_WIRE_CAP,
            copy_prefix <= self.rx_len,
    {
        let mut pi: usize = 0;
        while pi < copy_prefix
            invariant
                0 <= pi <= copy_prefix,
                copy_prefix <= crate::buddy::BUDDY_CH_WIRE_CAP,
                copy_prefix <= self.rx_len,
                self.wf(),
            decreases copy_prefix - pi,
        {
            let k = uws_tls::primitives::ct_barrier_u64(pi as u64) as usize;
            if k >= copy_prefix || k >= crate::buddy::BUDDY_CH_WIRE_CAP || k >= TLS_RX_CAP {
                break;
            }
            out_ch_wire[k] = self.rx_buf[k];
            pi += 1;
        }
    }

    /// Buffer an in-order TCP segment carrying part or all of a `ClientHello` for buddy
    /// offload without running `process_rx_records`. Updates `rcv_nxt`, writes an ACK frame,
    /// and preserves `wf()`.
    #[inline(always)]
    pub fn ingest_deferred_ch_segment(
        &mut self,
        seq: u32,
        payload: &[u8],
        window: u16,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        tx: &mut [u8],
    ) -> (res: (Option<usize>, bool))
        requires
            old(self).wf(),
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            res.0 matches Some(n) ==> n <= final(tx)@.len(),
    {
        if self.state != TCP_ESTABLISHED
            || self.tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO
            || self.resp_ready
            || seq != self.rcv_nxt
            || payload.len() == 0
            || self.rx_len > TLS_RX_CAP
            || payload.len() > TLS_RX_CAP - self.rx_len
        {
            return (None, false);
        }
        self.peer_mac = *src_mac;
        self.peer_wnd = window;
        self.idle_ticks = 0;
        let base_len = self.rx_len;
        let plen = payload.len();
        let mut i: usize = 0;
        while i < plen
            invariant
                0 <= i <= plen,
                plen == payload@.len(),
                base_len == self.rx_len,
                base_len + plen <= TLS_RX_CAP,
                self.rx_buf@.len() == TLS_RX_CAP,
                self.wf(),
            decreases plen - i,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(i as u64) as usize;
            if idx >= plen || idx >= TLS_RX_CAP - base_len {
                break;
            }
            self.rx_buf[base_len + idx] = ct_barrier_u8(payload[idx]);
            i += 1;
        }
        self.rx_len = base_len + plen;
        self.rcv_nxt = seq_add(self.rcv_nxt, plen as u32);
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            &self.peer_mac,
            my_mac,
            my_ip,
            &self.peer_ip,
            self.peer_is_ipv6,
            &self.local_ip6,
            &self.peer_ip6,
            ip_id,
            self.local_port,
            self.peer_port,
            seq_add(self.tx_base_seq, self.tx_sent as u32),
            self.rcv_nxt,
            TCP_ACK,
            TCP_ADV_WND,
            false,
        );
        (Some(n), true)
    }

    /// Install a completed idle-buddy TLS 1.3 handshake result (public flight bytes from
    /// `BUDDY_RX_CT`, public metadata from `BUDDY_RX_PUB`, and pure secret session keys from
    /// `BUDDY_RX_SEC`) into this connection slot, preserving `TlsTcpConn::wf()`.
    #[inline(always)]
    pub fn install_buddy_hs_result(
        &mut self,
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
            tls_cfg.wf(),
        ensures
            final(self).wf(),
    {
        if self.state != TCP_ESTABLISHED
            || self.tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO
            || self.resp_ready
        {
            return false;
        }
        if ch_rec_len < 5
            || ch_rec_len > self.rx_len
            || ch_rec_len > BUDDY_CH_WIRE_CAP
            || flight_len < 7
            || flight_len > TLS_HS_CAP
            || flight_len > flight_bytes.len()
            || transcript_buf_len >= 64
        {
            return false;
        }
        let is_alert = flight_len == 7 && flight_bytes[0] == TLS_CONTENT_ALERT;
        if !is_alert
            && cipher_suite != uws_tls::aead::TLS_AES_128_GCM_SHA256
            && cipher_suite != uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256
        {
            return false;
        }
        let mut i: usize = 0;
        while i < flight_len
            invariant
                0 <= i <= flight_len,
                flight_len <= TLS_HS_CAP,
                flight_len <= flight_bytes@.len(),
                self.hs_buf@.len() == TLS_HS_CAP,
                self.wf(),
            decreases flight_len - i,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(i as u64) as usize;
            if idx >= flight_len || idx >= TLS_HS_CAP || idx >= flight_bytes.len() {
                break;
            }
            self.hs_buf[idx] = ct_barrier_u8(flight_bytes[idx]);
            i += 1;
        }
        self.hs_len = flight_len;
        self.http_enc_len = 0;
        self.num_http_recs = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_keep_alive = false;
        self.tx_len = flight_len;
        self.tx_sent = 0;
        self.tx_acked = 0;
        self.tx_max_sent = 0;
        if is_alert {
            self.keys = uws_tls::SessionKeyVault::zeroed();
            self.tls_stage = TLS_STAGE_FATAL_ALERT;
            self.consume_rx(ch_rec_len);
            return true;
        }
        let mut flight_keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
        sec.copy_into_session_keys(&mut flight_keys);
        self.copy_server_keys_into(
            &flight_keys,
            cipher_suite,
            transcript_buf_len,
            transcript_total_bytes,
            resumed,
        );
        flight_keys.zeroize();
        if tls_cfg
            .vault
            .copy_origin_verify_token_into(&mut self.origin_verify_token_buf)
        {
            self.has_origin_verify_token = true;
        } else {
            zeroize_64(&mut self.origin_verify_token_buf);
            self.has_origin_verify_token = false;
        }
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_FINISHED;
        self.consume_rx(ch_rec_len);
        true
    }

    // ========================================================================
    // Stage 2.5 Pod-Vault Frontend Helpers (ZERO `TlsServerConfig` / Vault Access)
    // ========================================================================

    /// Vault-free variant of [`process_rx_records`] for Frontend Core `2p` under
    /// `--features pod-vault` where `LIVE_TLS_CFG + 0x2000` is unmapped in hardware.
    ///
    /// Leaves complete `ClientHello` (`TLS_STAGE_WAIT_CLIENT_HELLO`) and `ClientFinished`
    /// (`TLS_STAGE_WAIT_CLIENT_FINISHED`) records buffered in `self.rx_buf` for offload to
    /// Vault Core `2p + 1` via `REQ_KIND_TLS13_HS` / `REQ_KIND_SEAL_NST`, while handling
    /// `ChangeCipherSpec`, `TLS_STAGE_APP_DATA` decryption, HTTP planning, and alerts locally.
    #[inline(never)]
    /// @ct_contract(m3, content, ret = u32)
    pub fn process_rx_records_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
    ) -> (res: (bool, bool, bool, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            final(self).wf(),
    {
        let mut just_planned = false;

        if self.tls_stage == TLS_STAGE_FATAL_ALERT {
            return (true, false, false, false);
        }

        if self.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO {
            let rx_len0 = if self.rx_len <= TLS_RX_CAP {
                self.rx_len
            } else {
                TLS_RX_CAP
            };
            if rx_len0 >= 5 {
                let b0 = self.rx_buf[0];
                let rec_body = uws_tls::read_u16_be(&self.rx_buf, 3) as usize;
                if b0 != TLS_CONTENT_HANDSHAKE || rec_body == 0 || rec_body > BUDDY_CH_WIRE_CAP - 5
                {
                    return (false, false, false, false);
                }
            }
            return (true, false, false, false);
        }

        if self.tls_stage == TLS_STAGE_APP_DATA && !self.resp_ready && self.http_req_len > 0 {
            if self.try_plan_buffered_http(content) != 0 {
                just_planned = true;
            }
        }

        let mut iter: usize = 0;
        while iter < 33 && self.tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO && !self.resp_ready
            invariant
                0 <= iter <= 33,
                self.wf(),
                content.wf(),
                content.bytes().len() <= 0x0800_0000,
            decreases 33 - iter,
        {
            iter += 1;
            let cur_rx_len = if self.rx_len <= TLS_RX_CAP {
                self.rx_len
            } else {
                TLS_RX_CAP
            };
            let Some(rec_len) = check_record_complete(&self.rx_buf[..cur_rx_len]) else {
                if cur_rx_len >= 5 && (uws_tls::read_u16_be(&self.rx_buf, 3) as usize) > 16640 {
                    return (false, false, false, false);
                }
                break;
            };
            if iter > 32 {
                return (false, false, false, false);
            }
            if rec_len > cur_rx_len {
                return (false, false, false, false);
            }
            let rtype = self.rx_buf[0];
            if rtype == TLS_CONTENT_CHANGE_CIPHER_SPEC {
                let ccs_cnt = self.ccs_rcvd & 0x0fu8;
                if self.tls_stage == TLS_STAGE_WAIT_CLIENT_FINISHED
                    && rec_len == 6
                    && self.rx_buf[5] == 0x01
                    && ccs_cnt < 2
                {
                    self.ccs_rcvd = (self.ccs_rcvd & 0xf0u8) | (ccs_cnt + 1);
                    self.consume_rx(rec_len);
                } else {
                    return (false, false, false, false);
                }
            } else if rtype == TLS_CONTENT_APPLICATION_DATA {
                if self.tls_stage == TLS_STAGE_WAIT_CLIENT_FINISHED {
                    if rec_len > BUDDY_CH_WIRE_CAP {
                        return (false, false, false, false);
                    }
                    // Defer ClientFinished verification + NewSessionTicket sealing to Vault Core.
                    break;
                } else {
                    if self.c_ap_seq == 0xffff_ffff_ffff_ffff {
                        return (false, false, false, false);
                    }
                    let mut pt = [0u8; 16640];
                    let Some((inner_type, pt_len)) = self.keys.open_app_record(
                        self.c_ap_seq,
                        &self.rx_buf[..rec_len],
                        &mut pt,
                    ) else {
                        zeroize_slice(&mut pt);
                        return (false, false, false, false);
                    };
                    self.c_ap_seq += 1;
                    self.consume_rx(rec_len);

                    if inner_type == TLS_CONTENT_APPLICATION_DATA {
                        let req_len = if self.http_req_len <= 16384 {
                            self.http_req_len
                        } else {
                            16384
                        };
                        let avail = 16384 - req_len;
                        if pt_len > avail {
                            zeroize_slice(&mut pt);
                            return (false, false, false, false);
                        }
                        let copy_len = pt_len;
                        let mut k: usize = 0;
                        while k < copy_len
                            invariant
                                0 <= k <= copy_len,
                                copy_len == pt_len,
                                pt_len <= avail,
                                pt_len <= 16640,
                                pt.len() == 16640,
                                req_len == self.http_req_len,
                                self.http_req_consumed <= self.http_req_len,
                                req_len + copy_len <= 16384,
                                self.http_req_buf@.len() == 16384,
                                forall|j: int|
                                    (req_len + copy_len) as int <= j < 16384
                                        ==> self.http_req_buf@[j] == 0u8,
                                self.rx_len <= TLS_RX_CAP,
                                self.hs_len <= TLS_HS_CAP,
                                self.http_enc_len <= 0x0b00_0000,
                                self.num_http_recs <= 0x0010_0000,
                                self.s_ap_seq_base <= 0x1000_0000_0000_0000u64,
                                self.tx_acked <= self.tx_sent,
                                self.tx_sent <= (self.tx_max_sent as usize),
                                (self.tx_max_sent as usize) <= self.tx_len,
                                self.tx_len <= 0x0b00_1000,
                                self.peer_wscale <= TCP_MAX_WSCALE,
                                (self.state == TCP_CLOSED || (2 * TCP_MIN_MSS) as u32 <= self.cwnd),
                                (self.cwnd as usize) <= TCP_SEND_WND,
                                (self.state == TCP_CLOSED
                                    || (2 * TCP_MIN_MSS) as u32 <= self.ssthresh),
                                (self.ssthresh as usize) <= TCP_SEND_WND,
                                self.keys.wf(),
                                self.cached_resp.wf(),
                                !self.resp_ready,
                                !self.resp_keep_alive,
                                self.tx_len == self.hs_len,
                            decreases copy_len - k,
                        {
                            let dst_idx = req_len + k;
                            proof {
                                assert((dst_idx & 0x3fffusize) == dst_idx) by (bit_vector)
                                    requires
                                        dst_idx < 16384;
                            }
                            self.http_req_buf[dst_idx & 0x3fffusize] = ct_barrier_u8(pt[k]);
                            k += 1;
                        }
                        zeroize_slice(&mut pt);
                        self.http_req_len = req_len + copy_len;

                        if self.try_plan_buffered_http(content) != 0 {
                            just_planned = true;
                        }
                    } else if inner_type == TLS_CONTENT_ALERT {
                        let (is_close_notify, is_user_canceled) = if pt_len == 2 {
                            let level = ct_barrier_u8(pt[0]);
                            let desc = ct_barrier_u8(pt[1]);
                            let is_l1 = (level == 1u8) as u8;
                            let is_l2 = (level == 2u8) as u8;
                            let is_d0 = (desc == 0x00u8) as u8;
                            let is_d90 = (desc == 90u8) as u8;
                            let cn = ct_release_bool(((is_l1 | is_l2) & is_d0) != 0);
                            let uc = ct_release_bool((is_l1 & is_d90) != 0);
                            (cn, uc)
                        } else {
                            (false, false)
                        };
                        zeroize_slice(&mut pt);
                        if is_close_notify {
                            self.http_enc_len = 0;
                            self.num_http_recs = 0;
                            self.cached_resp = CachedResponse::zeroed();
                            self.resp_keep_alive = false;
                            self.tx_len = self.hs_len + 24;
                            self.s_ap_seq = self.s_ap_seq_base + 1;
                            self.resp_ready = true;
                            self.keys.zeroize_client_app_keys();
                        } else if is_user_canceled {
                            let uc_cnt = self.ccs_rcvd >> 4;
                            if uc_cnt < 2 {
                                self.ccs_rcvd = ((uc_cnt + 1) << 4) | (self.ccs_rcvd & 0x0fu8);
                            } else {
                                return (false, false, false, false);
                            }
                        } else {
                            return (false, false, false, false);
                        }
                    } else {
                        zeroize_slice(&mut pt);
                        return (false, false, false, false);
                    }
                }
            } else {
                return (false, false, false, false);
            }
        }

        (true, just_planned, false, false)
    }

    #[inline(never)]
    #[verifier::rlimit(40)]
    fn handle_ack_and_keepalive_no_vault<'a>(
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
        let mut planned_ka = false;
        if (self.tx_len > 0 || self.fin_sent) && (seg.flags & TCP_ACK) != 0 {
            let base = self.tx_base_seq;
            let acked_rel = seq_sub(seg.ack, base) as usize;
            let snd_max = self.tx_max_sent as usize;
            if acked_rel <= snd_max {
                if acked_rel > self.tx_acked {
                    let newly_acked = acked_rel - self.tx_acked;
                    self.tx_acked = acked_rel;
                    if self.tx_acked > self.tx_sent {
                        self.tx_sent = self.tx_acked;
                    }
                    self.dup_ack_count = 0;
                    if self.tx_acked >= (self.fast_retx_recovery as usize) {
                        self.fast_retx_recovery = 0;
                    }
                    self.cc_on_ack(newly_acked);
                }
            } else if self.fin_sent
                && self.tx_sent == self.tx_len
                && acked_rel == self.tx_len + 1
            {
                self.tx_acked = self.tx_len;
                self.dup_ack_count = 0;
                self.fast_retx_recovery = 0;
                self.fin_acked = true;
                self.cached_resp = CachedResponse::zeroed();
                if self.state == TCP_LAST_ACK || self.peer_fin_rcvd {
                    self.close_and_zeroize();
                } else {
                    self.keys.zeroize_all();
                    zeroize_64(&mut self.origin_verify_token_buf);
                    self.zeroize_http_req_used();
                    self.http_req_consumed = 0;
                    self.http_req_len = 0;
                    if self.state == TCP_FIN_WAIT_1 {
                        self.state = TCP_FIN_WAIT_2;
                    }
                }
            }
        }

        if !self.resp_ready
            && self.tls_stage == TLS_STAGE_APP_DATA
            && self.tx_len > 0
            && self.tx_acked == self.tx_len
        {
            self.tx_base_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
            self.hs_len = 0;
            self.tx_len = 0;
            self.tx_sent = 0;
            self.tx_acked = 0;
            self.tx_max_sent = 0;
            self.dup_ack_count = 0;
            self.fast_retx_recovery = 0;
        }

        if self.resp_ready && self.resp_keep_alive && self.tx_acked == self.tx_len {
            self.tx_base_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
            if self.s_ap_seq_base <= 0x0fff_fffe_0000_0000u64 {
                self.s_ap_seq_base = self.s_ap_seq_base + (self.num_http_recs as u64);
            }
            self.s_ap_seq = self.s_ap_seq_base;
            let consumed = self.http_req_consumed;
            self.hs_len = 0;
            self.http_enc_len = 0;
            self.num_http_recs = 0;
            self.tx_len = 0;
            self.tx_sent = 0;
            self.tx_acked = 0;
            self.tx_max_sent = 0;
            self.dup_ack_count = 0;
            self.fast_retx_recovery = 0;
            self.cached_resp = CachedResponse::zeroed();
            self.resp_ready = false;
            self.resp_keep_alive = false;
            self.cycle_age_ticks = 0;
            self.consume_http_req(consumed);

            if self.rx_len > 0 || self.http_req_len > 0 {
                let (ok, planned, _, _) = self.process_rx_records_no_vault(content);
                if planned {
                    planned_ka = true;
                }
                if !ok {
                    let my_seq = self.tx_base_seq;
                    let peer_ip = self.peer_ip;
                    let peer_is_ipv6 = self.peer_is_ipv6;
                    let local_ip6 = self.local_ip6;
                    let peer_ip6 = self.peer_ip6;
                    let local_port = self.local_port;
                    let peer_port = self.peer_port;
                    let rcv_nxt = self.rcv_nxt;
                    self.close_and_zeroize();
                    let n = Self::write_conn_tcp_ctrl_frame(
                        tx,
                        src_mac,
                        my_mac,
                        my_ip,
                        &peer_ip,
                        peer_is_ipv6,
                        &local_ip6,
                        &peer_ip6,
                        ip_id,
                        local_port,
                        peer_port,
                        my_seq,
                        rcv_nxt,
                        TCP_RST | TCP_ACK,
                        0,
                        false,
                    );
                    self.last_seg_flags = 0;
                    return Some(n);
                }
            }
        }
        self.last_seg_flags = planned_ka as u8;
        None
    }

    #[inline(never)]
    fn handle_rx_payload_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        had_pending_tx: bool,
        rx_progress_out: &mut bool,
        tx: &mut [u8],
    ) -> (r: Option<usize>)
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
            seg.payload@.len() > 0,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r matches Some(n) ==> n <= final(tx)@.len(),
    {
        *rx_progress_out = false;
        let peer_ip = self.peer_ip;
        let peer_is_ipv6 = self.peer_is_ipv6;
        let local_ip6 = self.local_ip6;
        let peer_ip6 = self.peer_ip6;
        let local_port = self.local_port;
        let peer_port = self.peer_port;
        let my_seq: u32;
        let rcv_nxt: u32;
        let flags: u8;
        let window: u16;
        let already_rcvd = seq_sub(self.rcv_nxt, seg.seq) as usize;
        if already_rcvd < seg.payload.len() {
            let new_payload = &seg.payload[already_rcvd..];
            if !self.resp_ready {
                let prev_stage = self.tls_stage;
                let prev_http_req_len = self.http_req_len;
                let prev_rx_len = self.rx_len;
                let copied = self.append_rx_payload(new_payload);
                self.rcv_nxt = seq_add(self.rcv_nxt, copied as u32);

                let (ok, planned, _, _) = self.process_rx_records_no_vault(content);
                self.last_seg_flags = self.last_seg_flags | (planned as u8);
                if !ok {
                    let f = self.last_seg_flags & !1u8;
                    my_seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
                    rcv_nxt = self.rcv_nxt;
                    flags = TCP_RST | TCP_ACK;
                    window = 0;
                    self.close_and_zeroize();
                    self.last_seg_flags = f;
                } else {
                    let rx_progress = self.tls_stage != prev_stage
                        || self.http_req_len > prev_http_req_len
                        || self.rx_len > prev_rx_len;
                    *rx_progress_out = !had_pending_tx && rx_progress;
                    return None;
                }
            } else if self.resp_keep_alive {
                if self.rx_len <= TLS_RX_CAP && new_payload.len() <= TLS_RX_CAP - self.rx_len {
                    let copied = self.append_rx_payload(new_payload);
                    self.rcv_nxt = seq_add(self.rcv_nxt, copied as u32);
                }
                return None;
            } else if self.fin_sent && ((seg.flags & TCP_FIN) == 0 || self.peer_fin_rcvd) {
                let f = self.last_seg_flags & !1u8;
                my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, 1));
                rcv_nxt = self.rcv_nxt;
                flags = TCP_RST | TCP_ACK;
                window = 0;
                self.close_and_zeroize();
                self.last_seg_flags = f;
            } else {
                self.rcv_nxt = seq_add(self.rcv_nxt, new_payload.len() as u32);
                return None;
            }
        } else {
            let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
            my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off));
            rcv_nxt = self.rcv_nxt;
            flags = TCP_ACK;
            window = TCP_ADV_WND;
            self.last_seg_flags = self.last_seg_flags & !1u8;
        }
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            src_mac,
            my_mac,
            my_ip,
            &peer_ip,
            peer_is_ipv6,
            &local_ip6,
            &peer_ip6,
            ip_id,
            local_port,
            peer_port,
            my_seq,
            rcv_nxt,
            flags,
            window,
            false,
        );
        Some(n)
    }

    /// Vault-free variant of [`handle_segment_parts`] for Frontend Core `2p` under `--features pod-vault`.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    #[verifier::rlimit(60)]
    /// @ct_contract(m3, content, dae(out_flags), allow_out_buf(meta_out), exit_pub(meta_out), alt_exit_pub(meta_out, 0..8), len(payload = 0..=2048), dae_len(tx = 16352), tx_modes(tx, sink_pub_secret), alt_untouched(tx), ret = opt_usize(0..=16352))
    pub fn handle_segment_parts_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        hdr: &TcpSegHdr,
        payload: &[u8],
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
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
        *meta_out = TxMeta::plain();
        self.last_seg_flags = 0;
        let seg = TcpSegment {
            src_port: hdr.src_port,
            dst_port: hdr.dst_port,
            seq: hdr.seq,
            ack: hdr.ack,
            flags: hdr.flags,
            window: hdr.window,
            payload,
        };
        if self.state == TCP_CLOSED {
            return None;
        }
        if (seg.flags & (TCP_RST | TCP_SYN)) != 0 {
            return self.handle_rst_or_syn(src_mac, my_mac, my_ip, ip_id, &seg, tx);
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
        let snd_max_chk = self.tx_max_sent as usize;
        let acked_rel_chk = seq_sub(seg.ack, self.tx_base_seq) as usize;
        let valid_fin_ack_chk =
            self.fin_sent && self.tx_sent == self.tx_len && acked_rel_chk == self.tx_len + 1;
        if acked_rel_chk > snd_max_chk && !valid_fin_ack_chk && acked_rel_chk < 0x8000_0000 {
            return None;
        }

        let seq_valid = seq_in_rcv_window(seg.seq, self.rcv_nxt)
            || (seg.payload.len() > 0
                && (seq_sub(self.rcv_nxt, seg.seq) as usize) < seg.payload.len());
        let had_pending_tx = self.resp_ready || self.tx_sent > self.tx_acked;
        let prev_peer_wnd = self.peer_wnd;
        let prev_tx_acked = self.tx_acked;
        let prev_tx_base = self.tx_base_seq;
        let prev_fin_acked = self.fin_acked;

        if seq_valid {
            self.peer_mac = *src_mac;
            self.peer_wnd = seg.window;

            if let Some(n) = self.handle_ack_and_keepalive_no_vault(
                content, src_mac, my_mac, my_ip, ip_id, &seg, tx,
            ) {
                return Some(n);
            }
            if self.state == TCP_CLOSED {
                return None;
            }
        }
        let ack_progress = seq_valid
            && (self.tx_acked > prev_tx_acked
                || self.tx_base_seq != prev_tx_base
                || (self.fin_acked && !prev_fin_acked));

        if seq_valid
            && !ack_progress
            && acked_rel_chk == self.tx_acked
            && self.tx_acked < (self.tx_max_sent as usize)
            && !self.fin_acked
            && seg.payload.len() == 0
            && (seg.flags & (TCP_FIN | TCP_SYN | TCP_RST)) == 0
            && seg.window == prev_peer_wnd
        {
            if self.dup_ack_count < 0xff {
                self.dup_ack_count = self.dup_ack_count + 1;
            }
            if self.fast_retx_recovery == 0 && self.dup_ack_count == 3 {
                self.cc_on_loss(false);
                self.fast_retx_recovery = self.tx_max_sent;
                self.tx_sent = self.tx_acked;
                self.fin_sent = false;
                self.state = TCP_ESTABLISHED;
            }
        }

        let mut rx_progress = false;
        if seg.payload.len() > 0 {
            if let Some(n) = self.handle_rx_payload_no_vault(
                content,
                src_mac,
                my_mac,
                my_ip,
                ip_id,
                &seg,
                had_pending_tx,
                &mut rx_progress,
                tx,
            ) {
                return Some(n);
            }
        }

        if seq_valid && (ack_progress || rx_progress) {
            self.idle_ticks = 0;
        }

        if (seg.flags & TCP_FIN) != 0 && self.state != TCP_CLOSED {
            if let Some(n) = self.handle_incoming_fin(src_mac, my_mac, my_ip, ip_id, &seg, tx) {
                return Some(n);
            }
        }

        if self.can_emit_tx() {
            return self.send_next_chunk_inner(
                content,
                my_mac,
                my_ip,
                ip_id,
                tx,
                false,
                hw_offloads,
                meta_out,
            );
        }

        if seg.payload.len() > 0 {
            let fin_off: u32 = if self.fin_sent { 1 } else { 0 };
            let my_seq = seq_add(self.tx_base_seq, seq_add(self.tx_sent as u32, fin_off));
            let n = Self::write_conn_tcp_ctrl_frame(
                tx,
                src_mac,
                my_mac,
                my_ip,
                &self.peer_ip,
                self.peer_is_ipv6,
                &self.local_ip6,
                &self.peer_ip6,
                ip_id,
                self.local_port,
                self.peer_port,
                my_seq,
                self.rcv_nxt,
                TCP_ACK,
                TCP_ADV_WND,
                false,
            );
            return Some(n);
        }
        None
    }

    pub(crate) fn handle_segment_ex_no_vault<'a>(
        &mut self,
        content: &Content<'a>,
        src_mac: &[u8; 6],
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
        seg: &TcpSegment<'_>,
        tx: &mut [u8],
        hw_offloads: u8,
        meta_out: &mut TxMeta,
    ) -> (r: (Option<usize>, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
            old(tx)@.len() >= MIN_TX_BUF_LEN,
        ensures
            final(self).wf(),
            final(tx)@.len() == old(tx)@.len(),
            r.0 matches Some(n) ==> n <= final(tx)@.len(),
    {
        let hdr = TcpSegHdr {
            src_port: seg.src_port,
            dst_port: seg.dst_port,
            seq: seg.seq,
            ack: seg.ack,
            window: seg.window,
            flags: seg.flags,
            _pad: 0,
        };
        let r = self.handle_segment_parts_no_vault(
            content,
            src_mac,
            my_mac,
            my_ip,
            ip_id,
            &hdr,
            seg.payload,
            tx,
            hw_offloads,
            meta_out,
        );
        let planned = (self.last_seg_flags & 1) != 0;
        (r, planned)
    }

    /// Inspect strictly public connection state to see if this slot has a complete
    /// `ClientHello` (`REQ_KIND_TLS13_HS`) or `ClientFinished` (`REQ_KIND_SEAL_NST`)
    /// record ready in `self.rx_buf` for dispatch to Vault Core `2p + 1`.
    pub fn peek_pending_vault_req(&self) -> (res: (u32, usize))
        requires
            self.wf(),
        ensures
            res.0 == REQ_KIND_NONE
                || ((res.0 == REQ_KIND_TLS13_HS || res.0 == REQ_KIND_SEAL_NST)
                    && 5 <= res.1
                    && res.1 <= BUDDY_CH_WIRE_CAP
                    && res.1 <= self.rx_len),
    {
        if self.state != TCP_ESTABLISHED || self.resp_ready {
            return (REQ_KIND_NONE, 0);
        }
        let rx_len = if self.rx_len <= TLS_RX_CAP {
            self.rx_len
        } else {
            TLS_RX_CAP
        };
        let Some(rec_len) = check_record_complete(&self.rx_buf[..rx_len]) else {
            return (REQ_KIND_NONE, 0);
        };
        if rec_len < 5 || rec_len > BUDDY_CH_WIRE_CAP || rec_len > rx_len {
            return (REQ_KIND_NONE, 0);
        }
        if self.tls_stage == TLS_STAGE_WAIT_CLIENT_HELLO
            && self.rx_buf[0] == TLS_CONTENT_HANDSHAKE
        {
            return (REQ_KIND_TLS13_HS, rec_len);
        }
        if self.tls_stage == TLS_STAGE_WAIT_CLIENT_FINISHED
            && self.rx_buf[0] == TLS_CONTENT_APPLICATION_DATA
        {
            return (REQ_KIND_SEAL_NST, rec_len);
        }
        (REQ_KIND_NONE, 0)
    }

    /// Stage a `REQ_KIND_SEAL_NST` request for Vault Core `2p + 1`: copies strictly public
    /// metadata into `out_req`, the encrypted `ClientFinished` wire record into `out_wire`,
    /// and strictly pure-secret session fields into `out_sec` (`BUDDY_TX_SEC`).
    #[inline(never)]
    pub fn stage_buddy_nst_req(
        &self,
        fin_rec_len: usize,
        conn_slot: u16,
        conn_gen: u16,
        hs_slot: u8,
        ticket_epoch_secs: u32,
        out_req: &mut BuddyReqPub,
        out_wire: &mut [u8; BUDDY_CH_WIRE_CAP],
        out_sec: &mut BuddyNstReqSecrets,
    ) -> (ok: bool)
        requires
            self.wf(),
    {
        if self.state != TCP_ESTABLISHED
            || self.tls_stage != TLS_STAGE_WAIT_CLIENT_FINISHED
            || self.resp_ready
            || fin_rec_len < 5
            || fin_rec_len > BUDDY_CH_WIRE_CAP
            || fin_rec_len > self.rx_len
        {
            return false;
        }
        self.copy_rx_prefix(fin_rec_len, out_wire);
        let (cipher_suite, transcript_buf_len, transcript_total_bytes, resumed) =
            self.keys.nst_req_meta();
        out_req.req_kind = REQ_KIND_SEAL_NST;
        out_req.cipher_suite = cipher_suite;
        out_req.hs_slot = hs_slot;
        out_req._pad0 = 0;
        out_req.max_pt = transcript_buf_len;
        out_req.pt_off = if resumed { 1u32 } else { 0u32 };
        out_req.record_seq = transcript_total_bytes;
        out_req.now_unix = ticket_epoch_secs as u64;
        out_req.conn_slot = conn_slot;
        out_req.conn_gen = conn_gen;
        out_req.ch_len = fin_rec_len as u16;
        out_req._pad1 = 0;
        self.keys.copy_nst_req_secrets_into(
            &mut out_sec.expected_client_verify_data,
            &mut out_sec.master_secret,
            &mut out_sec.transcript_state,
            &mut out_sec.transcript_buf,
            &mut out_sec.c_hs_key,
            &mut out_sec.c_hs_iv,
            &mut out_sec.s_ap_key,
            &mut out_sec.s_ap_iv,
        );
        true
    }

    /// Vault-free variant of [`install_buddy_hs_result`] for Frontend Core `2p` under
    /// `--features pod-vault`: installs `origin_verify_token` directly from `sec`
    /// (`BUDDY_RX_SEC`) + `has_origin_verify` (`BUDDY_RX_PUB`), never touching `LIVE_TLS_CFG`.
    #[inline(always)]
    pub fn install_buddy_hs_result_no_vault(
        &mut self,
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
        ensures
            final(self).wf(),
    {
        if self.state != TCP_ESTABLISHED
            || self.tls_stage != TLS_STAGE_WAIT_CLIENT_HELLO
            || self.resp_ready
        {
            return false;
        }
        if ch_rec_len < 5
            || ch_rec_len > self.rx_len
            || ch_rec_len > BUDDY_CH_WIRE_CAP
            || flight_len < 7
            || flight_len > TLS_HS_CAP
            || flight_len > flight_bytes.len()
            || transcript_buf_len >= 64
        {
            return false;
        }
        let is_alert = flight_len == 7 && flight_bytes[0] == TLS_CONTENT_ALERT;
        if !is_alert
            && cipher_suite != uws_tls::aead::TLS_AES_128_GCM_SHA256
            && cipher_suite != uws_tls::aead::TLS_CHACHA20_POLY1305_SHA256
        {
            return false;
        }
        let mut i: usize = 0;
        while i < flight_len
            invariant
                0 <= i <= flight_len,
                flight_len <= TLS_HS_CAP,
                flight_len <= flight_bytes@.len(),
                self.hs_buf@.len() == TLS_HS_CAP,
                self.wf(),
            decreases flight_len - i,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(i as u64) as usize;
            if idx >= flight_len || idx >= TLS_HS_CAP || idx >= flight_bytes.len() {
                break;
            }
            self.hs_buf[idx] = ct_barrier_u8(flight_bytes[idx]);
            i += 1;
        }
        self.hs_len = flight_len;
        self.http_enc_len = 0;
        self.num_http_recs = 0;
        self.cached_resp = CachedResponse::zeroed();
        self.resp_ready = false;
        self.resp_keep_alive = false;
        self.tx_len = flight_len;
        self.tx_sent = 0;
        self.tx_acked = 0;
        self.tx_max_sent = 0;
        if is_alert {
            self.keys = uws_tls::SessionKeyVault::zeroed();
            self.tls_stage = TLS_STAGE_FATAL_ALERT;
            self.consume_rx(ch_rec_len);
            return true;
        }
        let mut flight_keys = uws_tls::Tls13ResumableSessionKeys::zeroed();
        sec.copy_into_session_keys(&mut flight_keys);
        self.copy_server_keys_into(
            &flight_keys,
            cipher_suite,
            transcript_buf_len,
            transcript_total_bytes,
            resumed,
        );
        flight_keys.zeroize();
        if has_origin_verify {
            sec.copy_origin_verify_token_into(&mut self.origin_verify_token_buf);
            self.has_origin_verify_token = true;
        } else {
            zeroize_64(&mut self.origin_verify_token_buf);
            self.has_origin_verify_token = false;
        }
        self.tls_stage = TLS_STAGE_WAIT_CLIENT_FINISHED;
        self.consume_rx(ch_rec_len);
        true
    }

    /// Install a completed Vault Core `REQ_KIND_SEAL_NST` result on Frontend Core `2p`:
    /// appends the sealed `117 B` `NewSessionTicket` record (if present), scrubs handshake keys,
    /// transitions to `TLS_STAGE_APP_DATA`, and immediately processes any pipelined encrypted
    /// HTTP request already buffered in `self.rx_buf`!
    #[inline(always)]
    pub fn install_buddy_nst_result<'a>(
        &mut self,
        content: &Content<'a>,
        fin_rec_len: usize,
        nst_ok: bool,
        has_nst: bool,
        nst_bytes: &[u8; 117],
    ) -> (res: (bool, bool))
        requires
            old(self).wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            final(self).wf(),
    {
        if !nst_ok
            || self.state != TCP_ESTABLISHED
            || self.tls_stage != TLS_STAGE_WAIT_CLIENT_FINISHED
            || self.resp_ready
            || fin_rec_len < 5
            || fin_rec_len > self.rx_len
            || fin_rec_len > BUDDY_CH_WIRE_CAP
        {
            return (false, false);
        }
        let base_hs = self.hs_len;
        if has_nst && base_hs <= TLS_HS_CAP && 117 <= TLS_HS_CAP - base_hs {
            let mut ni: usize = 0;
            while ni < 117
                invariant
                    0 <= ni <= 117,
                    base_hs + 117 <= TLS_HS_CAP,
                    self.hs_buf@.len() == TLS_HS_CAP,
                    self.wf(),
                decreases 117 - ni,
            {
                let idx = uws_tls::primitives::ct_barrier_u64(ni as u64) as usize;
                if idx >= 117 {
                    break;
                }
                self.hs_buf[base_hs + idx] = ct_barrier_u8(nst_bytes[idx]);
                ni += 1;
            }
            self.hs_len = base_hs + 117;
            self.tx_len = base_hs + 117;
            self.s_ap_seq_base = 1;
            self.s_ap_seq = 1;
        } else if !has_nst {
            self.s_ap_seq_base = 0;
            self.s_ap_seq = 0;
            if self.tx_acked == self.tx_len {
                self.tx_base_seq = seq_add(self.tx_base_seq, self.tx_len as u32);
                self.hs_len = 0;
                self.tx_len = 0;
                self.tx_sent = 0;
                self.tx_acked = 0;
                self.tx_max_sent = 0;
            }
        } else {
            return (false, false);
        }
        self.keys.zeroize_after_client_finished();
        self.consume_rx(fin_rec_len);
        self.tls_stage = TLS_STAGE_APP_DATA;
        self.c_ap_seq = 0;
        self.idle_ticks = 0;
        if self.rx_len > 0 {
            let (ok, planned, _, _) = self.process_rx_records_no_vault(content);
            return (ok, planned);
        }
        (true, false)
    }

    /// Close this connection slot, zeroize all secrets, and emit a TCP `RST|ACK` frame if open.
    #[inline(never)]
    pub fn close_and_write_rst(
        &mut self,
        my_mac: &[u8; 6],
        my_ip: &[u8; 4],
        ip_id: u16,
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
        if self.state == TCP_CLOSED {
            return None;
        }
        let peer_mac = self.peer_mac;
        let peer_ip = self.peer_ip;
        let peer_is_ipv6 = self.peer_is_ipv6;
        let local_ip6 = self.local_ip6;
        let peer_ip6 = self.peer_ip6;
        let local_port = self.local_port;
        let peer_port = self.peer_port;
        let my_seq = seq_add(self.tx_base_seq, self.tx_sent as u32);
        let rcv_nxt = self.rcv_nxt;
        self.close_and_zeroize();
        let n = Self::write_conn_tcp_ctrl_frame(
            tx,
            &peer_mac,
            my_mac,
            my_ip,
            &peer_ip,
            peer_is_ipv6,
            &local_ip6,
            &peer_ip6,
            ip_id,
            local_port,
            peer_port,
            my_seq,
            rcv_nxt,
            TCP_RST | TCP_ACK,
            0,
            false,
        );
        Some(n)
    }
}

} // verus!
