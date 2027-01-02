//! Stage 2 Buddy-Pod shared-memory zone layouts (`BuddyPubZone`, `BuddySecZone`, `BuddyCtZone`)
//! and Verus-verified record-sealing helper preserving `RP-1`.
//!
//! Matches the 3 page-isolated VMAs cloned by `uws-mmu::smp` in `PD[257]`/`PD[258]`:
//! - `BuddyPubZone` (`<= 16,384 B` = 4 pages at `+0x00000`): strictly PUBLIC metadata/requests.
//! - `BuddySecZone` (`<= 8,192 B` = 2 pages at `+0x04000`): strictly PURE SECRET key material.
//! - `BuddyCtZone` (`262,144 B` = 64 pages at `+0x06000`): 16 × `16,384 B` ciphertext slots.

use uws_content_format::Content;
use uws_http::CachedResponse;
use uws_tls::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256, zeroize_32, zeroize_64};
use uws_tls::record::encrypt_tls13_record;
use uws_tls::{
    TLS_CONTENT_ALERT, TLS_CONTENT_APPLICATION_DATA, TLS_CONTENT_HANDSHAKE,
    Tls13ResumableSessionKeys, TrafficKeys, check_record_complete,
    verify_client_finished_and_issue_ticket_opt,
};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::tls_conn::TLS_APP_RECORD_MAX_ENC;
use crate::tls_conn::{TLS_APP_RECORD_MAX_PT, TLS_HS_CAP, TlsServerConfig, TlsTcpConn};

verus! {

pub const BUDDY_SLOTS: usize = 16;
pub const BUDDY_HS_SLOTS: usize = 2;
pub const BUDDY_CH_WIRE_CAP: usize = 2048;
pub const BUDDY_CT_SLOT_BYTES: usize = 16_384;
pub const BUDDY_NST_SECRET_BYTES: usize = 256;

pub const BUDDY_PUB_ZONE_MAX_BYTES: usize = 16_384;
pub const BUDDY_SEC_ZONE_MAX_BYTES: usize = 8_192;
pub const BUDDY_CT_ZONE_BYTES: usize = BUDDY_SLOTS * BUDDY_CT_SLOT_BYTES;

pub const BUDDY_PUB_OFFSET: usize = 0x00000;
pub const BUDDY_SEC_OFFSET: usize = 0x04000;
pub const BUDDY_CT_OFFSET: usize = 0x06000;

pub const REQ_KIND_NONE: u32 = 0;
pub const REQ_KIND_SEAL_APP_RECORD: u32 = 1;
pub const REQ_KIND_TLS13_HS: u32 = 2;
pub const REQ_KIND_SEAL_NST: u32 = 3;

pub const BUDDY_STATUS_OK: u32 = 0;
pub const BUDDY_STATUS_ERR_BAD_REQ: u32 = 1;
pub const BUDDY_STATUS_ERR_BAD_RESP: u32 = 2;
pub const BUDDY_STATUS_ERR_BAD_KEY: u32 = 3;
pub const BUDDY_STATUS_ERR_HS: u32 = 4;

/// Cache-line-isolated public request slot written by the buddy TX owner and read
/// read-only by the partner core via `BUDDY_RX_PUB_VMA`. Plain POD `u64` `req_seq`
/// enables atomic `Acquire`/`Release` accesses via raw byte offsets in the kernel.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyReqPub {
    pub req_seq: u64,
    pub req_kind: u32,
    pub cipher_suite: u16,
    pub hs_slot: u8,
    pub _pad0: u8,
    pub max_pt: u32,
    pub pt_off: u32,
    pub record_seq: u64,
    pub now_unix: u64,
    pub conn_slot: u16,
    pub conn_gen: u16,
    pub ch_len: u16,
    pub _pad1: u16,
    pub resp: CachedResponse,
    pub _pad2: [u8; 56],
}

impl BuddyReqPub {
    pub const fn zeroed() -> (r: BuddyReqPub) {
        BuddyReqPub {
            req_seq: 0,
            req_kind: REQ_KIND_NONE,
            cipher_suite: 0,
            hs_slot: 0,
            _pad0: 0,
            max_pt: 0,
            pt_off: 0,
            record_seq: 0,
            now_unix: 0,
            conn_slot: 0,
            conn_gen: 0,
            ch_len: 0,
            _pad1: 0,
            resp: CachedResponse::zeroed(),
            _pad2: [0u8; 56],
        }
    }
}

/// Cache-line-isolated public response descriptor (`64 B`).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyRespPub {
    pub done_seq: u64,
    pub status: u32,
    pub resumed: u8,
    pub _pad0: u8,
    pub cipher_suite: u16,
    pub out_len: u32,
    pub transcript_buf_len: u32,
    pub transcript_total_bytes: u64,
    pub hs_slot: u8,
    pub has_origin_verify: u8,
    pub _pad1: [u8; 30],
}

impl BuddyRespPub {
    pub const fn zeroed() -> (r: BuddyRespPub) {
        BuddyRespPub {
            done_seq: 0,
            status: BUDDY_STATUS_OK,
            resumed: 0,
            _pad0: 0,
            cipher_suite: 0,
            out_len: 0,
            transcript_buf_len: 0,
            transcript_total_bytes: 0,
            hs_slot: 0,
            has_origin_verify: 0,
            _pad1: [0u8; 30],
        }
    }
}

/// Cache-line-isolated public consumer acknowledgement (`64 B`).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyAckPub {
    pub free_seq: u64,
    pub _pad: [u8; 56],
}

impl BuddyAckPub {
    pub const fn zeroed() -> (a: BuddyAckPub) {
        BuddyAckPub {
            free_seq: 0,
            _pad: [0u8; 56],
        }
    }
}

/// Strictly PUBLIC buddy slab zone (`<= 16,384 B` = 4 pages at `+0x00000`).
/// Contains zero secret bytes.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyPubZone {
    pub tx_load_busy_conns: u32,
    pub tx_idle_hint: u32,
    pub _cl0_pad: [u8; 56],
    pub out_reqs: [BuddyReqPub; BUDDY_SLOTS],
    pub out_resps: [BuddyRespPub; BUDDY_SLOTS],
    pub in_acks: [BuddyAckPub; BUDDY_SLOTS],
    pub hs_client_hello_wire: [[u8; BUDDY_CH_WIRE_CAP]; BUDDY_HS_SLOTS],
}

impl BuddyPubZone {
    pub const fn zeroed() -> (z: BuddyPubZone) {
        BuddyPubZone {
            tx_load_busy_conns: 0,
            tx_idle_hint: 0,
            _cl0_pad: [0u8; 56],
            out_reqs: [BuddyReqPub::zeroed(); BUDDY_SLOTS],
            out_resps: [BuddyRespPub::zeroed(); BUDDY_SLOTS],
            in_acks: [BuddyAckPub::zeroed(); BUDDY_SLOTS],
            hs_client_hello_wire: [[0u8; BUDDY_CH_WIRE_CAP]; BUDDY_HS_SLOTS],
        }
    }
}

/// Pure-secret AEAD key + IV (`64 B`, intentionally NO `cipher_suite` field).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyAeadKeyIv {
    pub key: [u8; 32],
    pub iv: [u8; 12],
    pub _pad: [u8; 20],
}

impl BuddyAeadKeyIv {
    pub const fn zeroed() -> (k: BuddyAeadKeyIv) {
        BuddyAeadKeyIv {
            key: [0u8; 32],
            iv: [0u8; 12],
            _pad: [0u8; 20],
        }
    }
}

/// Pure-secret fields of `Tls13ResumableSessionKeys` + `origin_verify_token` (`384 B`, zero public metadata).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyHsSecrets {
    pub expected_client_verify_data: [u8; 32],
    pub master_secret: [u8; 32],
    pub transcript_state: [u32; 8],
    pub transcript_buf: [u8; 64],
    pub c_hs_key: [u8; 32],
    pub c_hs_iv: [u8; 12],
    pub _pad0: [u8; 4],
    pub c_ap_key: [u8; 32],
    pub c_ap_iv: [u8; 12],
    pub _pad1: [u8; 4],
    pub s_ap_key: [u8; 32],
    pub s_ap_iv: [u8; 12],
    pub _pad2: [u8; 20],
    pub origin_verify_token: [u8; 64],
}

impl BuddyHsSecrets {
    pub const fn zeroed() -> (s: BuddyHsSecrets) {
        BuddyHsSecrets {
            expected_client_verify_data: [0u8; 32],
            master_secret: [0u8; 32],
            transcript_state: [0u32; 8],
            transcript_buf: [0u8; 64],
            c_hs_key: [0u8; 32],
            c_hs_iv: [0u8; 12],
            _pad0: [0u8; 4],
            c_ap_key: [0u8; 32],
            c_ap_iv: [0u8; 12],
            _pad1: [0u8; 4],
            s_ap_key: [0u8; 32],
            s_ap_iv: [0u8; 12],
            _pad2: [0u8; 20],
            origin_verify_token: [0u8; 64],
        }
    }
}

/// Pure-secret fields needed by Vault Core `2p + 1` to verify `ClientFinished` and seal
/// `NewSessionTicket` (`REQ_KIND_SEAL_NST`, `256 B`, zero public metadata).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddyNstReqSecrets {
    pub expected_client_verify_data: [u8; 32],
    pub master_secret: [u8; 32],
    pub transcript_state: [u32; 8],
    pub transcript_buf: [u8; 64],
    pub c_hs_key: [u8; 32],
    pub c_hs_iv: [u8; 12],
    pub _pad0: [u8; 4],
    pub s_ap_key: [u8; 32],
    pub s_ap_iv: [u8; 12],
    pub _pad1: [u8; 4],
}

impl BuddyNstReqSecrets {
    pub const fn zeroed() -> (s: BuddyNstReqSecrets) {
        BuddyNstReqSecrets {
            expected_client_verify_data: [0u8; 32],
            master_secret: [0u8; 32],
            transcript_state: [0u32; 8],
            transcript_buf: [0u8; 64],
            c_hs_key: [0u8; 32],
            c_hs_iv: [0u8; 12],
            _pad0: [0u8; 4],
            s_ap_key: [0u8; 32],
            s_ap_iv: [0u8; 12],
            _pad1: [0u8; 4],
        }
    }

    /// Zeroize all pure-secret fields in place.
    #[inline(always)]
    pub fn zeroize_fields(&mut self) {
        zeroize_32(&mut self.expected_client_verify_data);
        zeroize_32(&mut self.master_secret);
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(s as u64) as usize;
            if idx >= 8 {
                break;
            }
            self.transcript_state[idx] = 0u32;
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(b as u64) as usize;
            if idx >= 64 {
                break;
            }
            self.transcript_buf[idx] = 0u8;
            b += 1;
        }
        zeroize_32(&mut self.c_hs_key);
        zeroize_32(&mut self.s_ap_key);
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(j as u64) as usize;
            if idx >= 12 {
                break;
            }
            self.c_hs_iv[idx] = 0u8;
            self.s_ap_iv[idx] = 0u8;
            j += 1;
        }
    }

    /// Populate a stack-local [`Tls13ResumableSessionKeys`] from `self` and public metadata.
    #[inline(always)]
    pub fn copy_into_session_keys(&self, out_keys: &mut Tls13ResumableSessionKeys) {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            out_keys.expected_client_verify_data[i] = self.expected_client_verify_data[i];
            out_keys.master_secret[i] = self.master_secret[i];
            out_keys.c_hs_keys.key[i] = self.c_hs_key[i];
            out_keys.s_ap_keys.key[i] = self.s_ap_key[i];
            i += 1;
        }
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            out_keys.transcript_after_sfin.state[s] = self.transcript_state[s];
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            out_keys.transcript_after_sfin.buf[b] = self.transcript_buf[b];
            b += 1;
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            out_keys.c_hs_keys.iv[j] = self.c_hs_iv[j];
            out_keys.s_ap_keys.iv[j] = self.s_ap_iv[j];
            j += 1;
        }
    }
}

/// Strictly PURE SECRET buddy slab zone (`<= 8,192 B` = 2 pages at `+0x04000`).
/// Contains zero public metadata.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct BuddySecZone {
    pub out_aead_keys: [BuddyAeadKeyIv; BUDDY_SLOTS],
    pub out_hs_secrets: [BuddyHsSecrets; BUDDY_HS_SLOTS],
    pub out_nst_req_secrets: [BuddyNstReqSecrets; BUDDY_HS_SLOTS],
}

impl BuddySecZone {
    pub const fn zeroed() -> (z: BuddySecZone) {
        BuddySecZone {
            out_aead_keys: [BuddyAeadKeyIv::zeroed(); BUDDY_SLOTS],
            out_hs_secrets: [BuddyHsSecrets::zeroed(); BUDDY_HS_SLOTS],
            out_nst_req_secrets: [BuddyNstReqSecrets::zeroed(); BUDDY_HS_SLOTS],
        }
    }
}

/// Ciphertext output zone (`262,144 B` == `64 * 4096 B` at `+0x06000`).
/// Directly DMA-read by the partner core's `SG-2` Virtio TX descriptors (`d1`).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct BuddyCtZone {
    pub ct_slots: [[u8; BUDDY_CT_SLOT_BYTES]; BUDDY_SLOTS],
}

impl BuddyCtZone {
    pub const fn zeroed() -> (z: BuddyCtZone) {
        BuddyCtZone {
            ct_slots: [[0u8; BUDDY_CT_SLOT_BYTES]; BUDDY_SLOTS],
        }
    }
}

/// Validate an untrusted buddy seal request (`resp.check_wf_exec(content)`),
/// stream up to `min(max_pt, TLS_APP_RECORD_MAX_PT)` plaintext bytes starting at
/// `pt_off` directly from `.rdata` `content`, and seal a TLS 1.3 application-data
/// record into `out_ct` via [`encrypt_tls13_record`] (preserving `RP-1`).
///
/// Takes plain scalar/reference parameters (`align <= 8`) so callers never trigger
/// dynamic 64-byte stack realignment (`and rsp, -64`) in post-link M2/M3 proofs.
pub fn buddy_seal_app_record_raw<'a>(
    content: &Content<'a>,
    req_kind: u32,
    cipher_suite: u16,
    max_pt: u32,
    pt_off: u32,
    record_seq: u64,
    resp: &CachedResponse,
    key: &[u8; 32],
    iv: &[u8; 12],
    out_ct: &mut [u8; BUDDY_CT_SLOT_BYTES],
) -> (res: Option<usize>)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
    ensures
        res matches Some(rec_len) ==> (23 <= rec_len && rec_len <= TLS_APP_RECORD_MAX_ENC),
{
    if req_kind != REQ_KIND_SEAL_APP_RECORD {
        return None;
    }
    if cipher_suite != TLS_AES_128_GCM_SHA256 && cipher_suite != TLS_CHACHA20_POLY1305_SHA256 {
        return None;
    }
    let want = max_pt as usize;
    if want == 0 || want > TLS_APP_RECORD_MAX_PT {
        return None;
    }
    if !resp.check_wf_exec(content) {
        return None;
    }
    let total = resp.len();
    let pt_off_u = pt_off as usize;
    if pt_off_u >= total {
        return None;
    }
    let rem = total - pt_off_u;
    let take = if rem < want { rem } else { want };
    let mut pt = [0u8; TLS_APP_RECORD_MAX_PT];
    // Pass the full fixed-size stack buffer so `copy_range`'s `dst.len()` is a compile-time
    // constant (`TLS_APP_RECORD_MAX_PT`) in post-link M2/M3 `copy_slice_segment` proofs, then
    // clamp the encrypted plaintext slice to `take`.
    let copied = resp.copy_range(content, pt_off_u, &mut pt);
    let n = if copied < take { copied } else { take };
    if n == 0 || n > take {
        return None;
    }
    let mut keys = TrafficKeys {
        cipher_suite,
        key: *key,
        iv: *iv,
    };
    let rec_len = encrypt_tls13_record(
        &keys,
        record_seq,
        TLS_CONTENT_APPLICATION_DATA,
        &pt[..n],
        out_ct,
    );
    keys.zeroize();
    Some(rec_len)
}

/// Validate an untrusted buddy seal request (`req.resp.check_wf_exec(content)`),
/// stream up to `min(req.max_pt, TLS_APP_RECORD_MAX_PT)` plaintext bytes starting at
/// `req.pt_off` directly from `.rdata` `content`, and seal a TLS 1.3 application-data
/// record into `out_ct` via [`encrypt_tls13_record`] (preserving `RP-1`).
pub fn buddy_seal_app_record<'a>(
    content: &Content<'a>,
    req: &BuddyReqPub,
    key_iv: &BuddyAeadKeyIv,
    out_ct: &mut [u8; BUDDY_CT_SLOT_BYTES],
) -> (res: Option<usize>)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
    ensures
        res matches Some(rec_len) ==> (23 <= rec_len && rec_len <= TLS_APP_RECORD_MAX_ENC),
{
    buddy_seal_app_record_raw(
        content,
        req.req_kind,
        req.cipher_suite,
        req.max_pt,
        req.pt_off,
        req.record_seq,
        &req.resp,
        &key_iv.key,
        &key_iv.iv,
        out_ct,
    )
}

/// Strictly public metadata returned by [`buddy_process_tls13_client_hello`].
#[repr(C)]
#[derive(Clone, Copy)]
pub struct BuddyHsResult {
    pub out_len: usize,
    pub transcript_total_bytes: u64,
    pub transcript_buf_len: u32,
    pub cipher_suite: u16,
    pub resumed: u8,
    pub has_origin_verify: u8,
}

impl BuddyHsSecrets {
    /// Zeroize all pure-secret fields in place.
    #[inline(always)]
    pub fn zeroize_fields(&mut self) {
        zeroize_32(&mut self.expected_client_verify_data);
        zeroize_32(&mut self.master_secret);
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(s as u64) as usize;
            if idx >= 8 {
                break;
            }
            self.transcript_state[idx] = 0u32;
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(b as u64) as usize;
            if idx >= 64 {
                break;
            }
            self.transcript_buf[idx] = 0u8;
            b += 1;
        }
        zeroize_32(&mut self.c_hs_key);
        let mut i0: usize = 0;
        while i0 < 12
            invariant
                0 <= i0 <= 12,
            decreases 12 - i0,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(i0 as u64) as usize;
            if idx >= 12 {
                break;
            }
            self.c_hs_iv[idx] = 0u8;
            self.c_ap_iv[idx] = 0u8;
            self.s_ap_iv[idx] = 0u8;
            i0 += 1;
        }
        zeroize_32(&mut self.c_ap_key);
        zeroize_32(&mut self.s_ap_key);
        zeroize_64(&mut self.origin_verify_token);
    }

    /// Copy the 64-byte `X-Origin-Verify` shared secret into `dst`.
    #[inline(always)]
    pub fn copy_origin_verify_token_into(&self, dst: &mut [u8; 64]) {
        *dst = self.origin_verify_token;
    }

    /// Copy pure-secret session key fields from `keys` into `self` (no public metadata).
    #[inline(always)]
    pub fn copy_from_session_keys(&mut self, keys: &Tls13ResumableSessionKeys) {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(i as u64) as usize;
            if idx >= 32 {
                break;
            }
            self.expected_client_verify_data[idx] =
                uws_tls::aead::ct_barrier_u8(keys.expected_client_verify_data[idx]);
            self.master_secret[idx] = uws_tls::aead::ct_barrier_u8(keys.master_secret[idx]);
            self.c_hs_key[idx] = uws_tls::aead::ct_barrier_u8(keys.c_hs_keys.key[idx]);
            self.c_ap_key[idx] = uws_tls::aead::ct_barrier_u8(keys.c_ap_keys.key[idx]);
            self.s_ap_key[idx] = uws_tls::aead::ct_barrier_u8(keys.s_ap_keys.key[idx]);
            i += 1;
        }
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(s as u64) as usize;
            if idx >= 8 {
                break;
            }
            self.transcript_state[idx] = keys.transcript_after_sfin.state[idx];
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(b as u64) as usize;
            if idx >= 64 {
                break;
            }
            self.transcript_buf[idx] =
                uws_tls::aead::ct_barrier_u8(keys.transcript_after_sfin.buf[idx]);
            b += 1;
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            let idx = uws_tls::primitives::ct_barrier_u64(j as u64) as usize;
            if idx >= 12 {
                break;
            }
            self.c_hs_iv[idx] = uws_tls::aead::ct_barrier_u8(keys.c_hs_keys.iv[idx]);
            self.c_ap_iv[idx] = uws_tls::aead::ct_barrier_u8(keys.c_ap_keys.iv[idx]);
            self.s_ap_iv[idx] = uws_tls::aead::ct_barrier_u8(keys.s_ap_keys.iv[idx]);
            j += 1;
        }
    }

    /// Copy pure-secret session key fields from `self` into `out_keys` (leaving public fields intact).
    #[inline(always)]
    pub fn copy_into_session_keys(&self, out_keys: &mut Tls13ResumableSessionKeys) {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
            decreases 32 - i,
        {
            out_keys.expected_client_verify_data[i] = self.expected_client_verify_data[i];
            out_keys.master_secret[i] = self.master_secret[i];
            out_keys.c_hs_keys.key[i] = self.c_hs_key[i];
            out_keys.c_ap_keys.key[i] = self.c_ap_key[i];
            out_keys.s_ap_keys.key[i] = self.s_ap_key[i];
            i += 1;
        }
        let mut s: usize = 0;
        while s < 8
            invariant
                0 <= s <= 8,
            decreases 8 - s,
        {
            out_keys.transcript_after_sfin.state[s] = self.transcript_state[s];
            s += 1;
        }
        let mut b: usize = 0;
        while b < 64
            invariant
                0 <= b <= 64,
            decreases 64 - b,
        {
            out_keys.transcript_after_sfin.buf[b] = self.transcript_buf[b];
            b += 1;
        }
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
            decreases 12 - j,
        {
            out_keys.c_hs_keys.iv[j] = self.c_hs_iv[j];
            out_keys.c_ap_keys.iv[j] = self.c_ap_iv[j];
            out_keys.s_ap_keys.iv[j] = self.s_ap_iv[j];
            j += 1;
        }
    }
}

impl BuddyHsResult {
    pub const fn zeroed() -> Self {
        Self {
            out_len: 0,
            transcript_total_bytes: 0,
            transcript_buf_len: 0,
            cipher_suite: 0,
            resumed: 0,
            has_origin_verify: 0,
        }
    }
}

/// Process an offloaded TLS 1.3 `ClientHello` record (`<= BUDDY_CH_WIRE_CAP`) on the idle buddy
/// core using this core's `TlsServerConfig` (same certificate, P-384 key, epoch STEK, cached
/// `x25519_pub`, and private ephemeral secrets).
///
/// Writes the public server flight (or 7-byte fatal alert) into `out_flight` (firing existing
/// `RP-1..RP-5` release points unchanged!), writes strictly pure-secret session keys +
/// `origin_verify_token` into `out_sec`, zeroizes stack secret temporaries, and populates public
/// metadata in `out_res`, returning `true` on success (`out_res.out_len in 7..=TLS_HS_CAP`) or
/// `false` on error.
#[inline(never)]
pub fn buddy_process_tls13_client_hello(
    tls_cfg: &TlsServerConfig,
    ch_rx: &[u8; 4352],
    ch_len: usize,
    ticket_epoch_secs: u32,
    out_flight: &mut [u8],
    out_sec: &mut BuddyHsSecrets,
    out_res: &mut BuddyHsResult,
) -> (ok: bool)
    requires
        tls_cfg.wf(),
        old(out_flight)@.len() >= TLS_HS_CAP,
    ensures
        final(out_flight)@.len() == old(out_flight)@.len(),
        ok ==> (
            final(out_res).out_len >= 7
                && final(out_res).out_len <= TLS_HS_CAP
                && final(out_res).transcript_buf_len < 64
                && (final(out_res).resumed == 0 || final(out_res).resumed == 1)
                && (final(out_res).has_origin_verify == 0 || final(out_res).has_origin_verify == 1)
        ),
{
    *out_res = BuddyHsResult::zeroed();
    if ch_len < 5 || ch_len > BUDDY_CH_WIRE_CAP || ch_rx[0] != TLS_CONTENT_HANDSHAKE {
        return false;
    }
    let Some(complete_len) = check_record_complete(&ch_rx[..ch_len]) else {
        return false;
    };
    if complete_len != ch_len {
        return false;
    }
    if tls_cfg.cert_len == 0 || tls_cfg.cert_len > 6144 {
        return false;
    }
    let mut ch = uws_tls::ClientHelloParsed::empty();
    if !TlsTcpConn::parse_ch_from_padded_buf(ch_rx, ch_len, &mut ch) {
        return false;
    }
    let cert_len = tls_cfg.cert_len;
    let mut flight_keys = Tls13ResumableSessionKeys::zeroed();
    let flight_res = tls_cfg.vault.build_server_handshake_flight(
        &ch_rx[5..ch_len],
        &ch,
        &tls_cfg.server_random,
        &tls_cfg.cached_x25519_pub,
        &tls_cfg.cert_der[..cert_len],
        tls_cfg.cert_key_alg,
        ticket_epoch_secs,
        &mut flight_keys,
        out_flight,
    );
    let flen = flight_res.flight_len;
    if flen < 7 || flen > TLS_HS_CAP {
        flight_keys.zeroize();
        out_sec.zeroize_fields();
        return false;
    }
    if flen == 7 && out_flight[0] == TLS_CONTENT_ALERT {
        flight_keys.zeroize();
        out_sec.zeroize_fields();
        *out_res = BuddyHsResult {
            out_len: 7,
            transcript_total_bytes: 0,
            transcript_buf_len: 0,
            cipher_suite: ch.cipher_suite,
            resumed: 0,
            has_origin_verify: 0,
        };
        return true;
    }
    out_sec.copy_from_session_keys(&flight_keys);
    flight_keys.zeroize();
    let has_ov = tls_cfg
        .vault
        .copy_origin_verify_token_into(&mut out_sec.origin_verify_token);
    if !has_ov {
        zeroize_64(&mut out_sec.origin_verify_token);
    }
    *out_res = BuddyHsResult {
        out_len: flen,
        transcript_total_bytes: flight_res.transcript_total_bytes,
        transcript_buf_len: flight_res.transcript_buf_len as u32,
        cipher_suite: ch.cipher_suite,
        resumed: if flight_res.resumed { 1u8 } else { 0u8 },
        has_origin_verify: if has_ov { 1u8 } else { 0u8 },
    };
    true
}

/// Process an offloaded `REQ_KIND_SEAL_NST` request on Vault Core `2p + 1`:
/// verifies the client's encrypted `Finished` record (`RP-2(a)` / `RP-3`) and, when a
/// session ticket key (`STEK`) is active on this Vault Core and `!resumed`, seals a
/// `117 B` TLS 1.3 `NewSessionTicket` wire record (`RP-6` / `RP-1`) into `out_nst[0..117]`.
///
/// Returns `Some(117)` when a ticket was sealed, `Some(0)` when `ClientFinished` verified
/// without issuing a ticket (resumed or no STEK), or `None` on verification/framing failure.
#[inline(never)]
pub fn buddy_verify_client_finished_and_seal_nst(
    tls_cfg: &TlsServerConfig,
    fin_rec: &[u8],
    cipher_suite: u16,
    transcript_buf_len: usize,
    transcript_total_bytes: u64,
    resumed: bool,
    ticket_epoch_secs: u32,
    sec: &BuddyNstReqSecrets,
    out_nst: &mut [u8],
) -> (res: Option<usize>)
    requires
        tls_cfg.wf(),
        old(out_nst)@.len() >= 128,
    ensures
        final(out_nst)@.len() == old(out_nst)@.len(),
        res matches Some(n) ==> (n == 0 || n == 117),
{
    if fin_rec.len() < 5
        || fin_rec.len() > BUDDY_CH_WIRE_CAP
        || transcript_buf_len >= 64
        || (cipher_suite != TLS_AES_128_GCM_SHA256
            && cipher_suite != TLS_CHACHA20_POLY1305_SHA256)
    {
        return None;
    }
    let mut keys_copy = Tls13ResumableSessionKeys::zeroed();
    sec.copy_into_session_keys(&mut keys_copy);
    keys_copy.c_hs_keys.cipher_suite = cipher_suite;
    keys_copy.s_ap_keys.cipher_suite = cipher_suite;
    keys_copy.transcript_after_sfin.buf_len = transcript_buf_len;
    keys_copy.transcript_after_sfin.total_bytes = transcript_total_bytes;
    keys_copy.resumed = resumed;

    let mut tkey_buf = [0u8; 32];
    let has_tkey = tls_cfg.vault.copy_ticket_key_into(&mut tkey_buf);
    let meta_packed: u64 = (cipher_suite as u64)
        | ((transcript_buf_len as u64) << 16)
        | ((resumed as u64) << 24)
        | ((has_tkey as u64) << 25);
    proof {
        let cs = cipher_suite as u64;
        let bl = transcript_buf_len as u64;
        let res_b = resumed as u64;
        let tk_b = has_tkey as u64;
        assert(
            (((cs | (bl << 16u64) | (res_b << 24u64) | (tk_b << 25u64)) >> 16u64) & 0xffu64)
                == bl
        ) by (bit_vector)
            requires
                cs <= 0xffffu64,
                bl < 64u64,
                res_b <= 1u64,
                tk_b <= 1u64,
        ;
    }
    let mut nst_rec = [0u8; 128];
    let nst_opt = verify_client_finished_and_issue_ticket_opt(
        &mut keys_copy,
        fin_rec,
        &tkey_buf,
        &tls_cfg.server_random,
        ticket_epoch_secs,
        meta_packed,
        transcript_total_bytes,
        &mut nst_rec,
    );
    if let Some(nst_len) = nst_opt {
        if nst_len == 117 {
            let mut i: usize = 0;
            while i < 117
                invariant
                    0 <= i <= 117,
                    out_nst@.len() == old(out_nst)@.len(),
                    out_nst@.len() >= 128,
                decreases 117 - i,
            {
                let idx = uws_tls::primitives::ct_barrier_u64(i as u64) as usize;
                if idx >= 117 {
                    break;
                }
                out_nst[idx] = uws_tls::aead::ct_barrier_u8(nst_rec[idx]);
                i += 1;
            }
        }
    }
    zeroize_32(&mut tkey_buf);
    keys_copy.zeroize();
    nst_opt
}

} // verus!

// Byte-offset constants for atomic `Acquire`/`Release` loads and stores in `crates/kernel`.
pub const BUDDY_PUB_TX_LOAD_BUSY_OFF: usize =
    core::mem::offset_of!(BuddyPubZone, tx_load_busy_conns);
pub const BUDDY_PUB_TX_IDLE_HINT_OFF: usize = core::mem::offset_of!(BuddyPubZone, tx_idle_hint);
pub const BUDDY_PUB_OUT_REQS_OFF: usize = core::mem::offset_of!(BuddyPubZone, out_reqs);
pub const BUDDY_PUB_OUT_RESPS_OFF: usize = core::mem::offset_of!(BuddyPubZone, out_resps);
pub const BUDDY_PUB_IN_ACKS_OFF: usize = core::mem::offset_of!(BuddyPubZone, in_acks);
pub const BUDDY_PUB_HS_CH_WIRE_OFF: usize =
    core::mem::offset_of!(BuddyPubZone, hs_client_hello_wire);

pub const BUDDY_REQ_SEQ_OFF: usize = core::mem::offset_of!(BuddyReqPub, req_seq);
pub const BUDDY_RESP_DONE_SEQ_OFF: usize = core::mem::offset_of!(BuddyRespPub, done_seq);
pub const BUDDY_ACK_FREE_SEQ_OFF: usize = core::mem::offset_of!(BuddyAckPub, free_seq);

pub const BUDDY_SEC_AEAD_KEYS_OFF: usize = core::mem::offset_of!(BuddySecZone, out_aead_keys);
pub const BUDDY_SEC_HS_SECRETS_OFF: usize = core::mem::offset_of!(BuddySecZone, out_hs_secrets);
pub const BUDDY_SEC_NST_SECRETS_OFF: usize =
    core::mem::offset_of!(BuddySecZone, out_nst_req_secrets);

const _: () = {
    use core::mem::{align_of, size_of};
    assert!(size_of::<BuddyReqPub>() == 512);
    assert!(align_of::<BuddyReqPub>() == 64);
    assert!(size_of::<BuddyRespPub>() == 64);
    assert!(align_of::<BuddyRespPub>() == 64);
    assert!(size_of::<BuddyAckPub>() == 64);
    assert!(align_of::<BuddyAckPub>() == 64);
    assert!(size_of::<BuddyPubZone>() <= BUDDY_PUB_ZONE_MAX_BYTES);
    assert!(size_of::<BuddyPubZone>() == 14_400);
    assert!(size_of::<BuddyAeadKeyIv>() == 64);
    assert!(align_of::<BuddyAeadKeyIv>() == 64);
    assert!(size_of::<BuddyHsSecrets>() == 384);
    assert!(align_of::<BuddyHsSecrets>() == 64);
    assert!(size_of::<BuddyNstReqSecrets>() == BUDDY_NST_SECRET_BYTES);
    assert!(align_of::<BuddyNstReqSecrets>() == 64);
    assert!(size_of::<BuddySecZone>() <= BUDDY_SEC_ZONE_MAX_BYTES);
    assert!(size_of::<BuddySecZone>() == 2_304);
    assert!(size_of::<BuddyCtZone>() == BUDDY_CT_ZONE_BYTES);
    assert!(size_of::<BuddyCtZone>() == 64 * 4096);
    assert!(BUDDY_REQ_SEQ_OFF == 0);
    assert!(BUDDY_RESP_DONE_SEQ_OFF == 0);
    assert!(BUDDY_ACK_FREE_SEQ_OFF == 0);
    assert!(BUDDY_PUB_OUT_REQS_OFF == 64);
};
