//! Stage 2 Buddy-Pod shared-memory zone layouts (`BuddyPubZone`, `BuddySecZone`, `BuddyCtZone`)
//! and Verus-verified record-sealing helper preserving `RP-1`.
//!
//! Matches the 3 page-isolated VMAs cloned by `uws-mmu::smp` in `PD[257]`/`PD[258]`:
//! - `BuddyPubZone` (`<= 16,384 B` = 4 pages at `+0x00000`): strictly PUBLIC metadata/requests.
//! - `BuddySecZone` (`<= 8,192 B` = 2 pages at `+0x04000`): strictly PURE SECRET key material.
//! - `BuddyCtZone` (`262,144 B` = 64 pages at `+0x06000`): 16 × `16,384 B` ciphertext slots.

use uws_content_format::Content;
use uws_http::CachedResponse;
use uws_tls::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256};
use uws_tls::record::encrypt_tls13_record;
use uws_tls::{TLS_CONTENT_APPLICATION_DATA, TrafficKeys};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::tls_conn::TLS_APP_RECORD_MAX_ENC;
use crate::tls_conn::TLS_APP_RECORD_MAX_PT;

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
    pub _pad1: [u8; 31],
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
            _pad1: [0u8; 31],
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

/// Pure-secret fields of `Tls13ResumableSessionKeys` (`320 B`, zero public metadata).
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
    pub out_nst_req_secrets: [[u8; BUDDY_NST_SECRET_BYTES]; BUDDY_HS_SLOTS],
}

impl BuddySecZone {
    pub const fn zeroed() -> (z: BuddySecZone) {
        BuddySecZone {
            out_aead_keys: [BuddyAeadKeyIv::zeroed(); BUDDY_SLOTS],
            out_hs_secrets: [BuddyHsSecrets::zeroed(); BUDDY_HS_SLOTS],
            out_nst_req_secrets: [[0u8; BUDDY_NST_SECRET_BYTES]; BUDDY_HS_SLOTS],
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
    assert!(size_of::<BuddyHsSecrets>() == 320);
    assert!(align_of::<BuddyHsSecrets>() == 64);
    assert!(size_of::<BuddySecZone>() <= BUDDY_SEC_ZONE_MAX_BYTES);
    assert!(size_of::<BuddySecZone>() == 2_176);
    assert!(size_of::<BuddyCtZone>() == BUDDY_CT_ZONE_BYTES);
    assert!(size_of::<BuddyCtZone>() == 64 * 4096);
    assert!(BUDDY_REQ_SEQ_OFF == 0);
    assert!(BUDDY_RESP_DONE_SEQ_OFF == 0);
    assert!(BUDDY_ACK_FREE_SEQ_OFF == 0);
    assert!(BUDDY_PUB_OUT_REQS_OFF == 64);
};
