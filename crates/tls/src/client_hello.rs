//! TLS 1.3 ClientHello parser and record completeness check.

use vstd::prelude::*;

use crate::aead::{TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256};
use crate::*;

verus! {


/// Check if `buf` begins with a complete 5-byte-header TLS record.
/// Returns `Some(total_record_len)` if `buf.len() >= 5 + payload_len` and `payload_len <= 16640`.
pub fn check_record_complete(buf: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(total) ==> 5 <= total <= buf@.len() && total <= 16645,
{
    if buf.len() < 5 {
        return None;
    }
    let rec_len = read_u16_be(buf, 3) as usize;
    if rec_len > 16640 {
        return None;
    }
    let total = 5 + rec_len;
    if buf.len() < total {
        return None;
    }
    Some(total)
}

/// Parsed fields of a TLS 1.3 `ClientHello` message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientHelloParsed {
    pub record_len: usize,
    pub hs_len: usize,
    pub cipher_suite: u16,
    pub key_share_group: u16,
    pub client_random: [u8; 32],
    pub session_id: [u8; 32],
    pub session_id_len: usize,
    pub client_x25519_pub: [u8; 32],
    pub client_mlkem_ek: [u8; 1184],
    pub has_psk_dhe_mode: bool,
    pub has_offered_psk: bool,
    pub offered_ticket: [u8; STATELESS_TICKET_LEN],
    pub offered_binder: [u8; 32],
    pub ch_trunc_hs_len: usize,
    pub offers_ecdsa_p256: bool,
    pub offers_ecdsa_p384: bool,
    pub has_sig_algs_ext: bool,
    pub has_psk_ext: bool,
    pub has_psk_modes_ext: bool,
    pub has_alpn_ext: bool,
    pub offers_alpn_http11: bool,
    pub _pad: [u8; 5],
}

impl ClientHelloParsed {
    pub open spec fn wf(&self, buf_len: int) -> bool {
        &&& self.record_len == 5 + self.hs_len
        &&& self.record_len <= buf_len
        &&& self.session_id_len <= 32
        &&& self.ch_trunc_hs_len <= self.hs_len
        &&& (self.cipher_suite == TLS_CHACHA20_POLY1305_SHA256
            || self.cipher_suite == TLS_AES_128_GCM_SHA256)
        &&& (self.key_share_group == TLS_GROUP_X25519
            || self.key_share_group == TLS_GROUP_X25519MLKEM768)
        &&& (self.has_alpn_ext ==> self.offers_alpn_http11)
    }

    pub const fn empty() -> Self {
        ClientHelloParsed {
            record_len: 0,
            hs_len: 0,
            cipher_suite: 0,
            key_share_group: 0,
            client_random: [0u8; 32],
            session_id: [0u8; 32],
            session_id_len: 0,
            client_x25519_pub: [0u8; 32],
            client_mlkem_ek: [0u8; 1184],
            has_psk_dhe_mode: false,
            has_offered_psk: false,
            offered_ticket: [0u8; STATELESS_TICKET_LEN],
            offered_binder: [0u8; 32],
            ch_trunc_hs_len: 0,
            offers_ecdsa_p256: false,
            offers_ecdsa_p384: false,
            has_sig_algs_ext: false,
            has_psk_ext: false,
            has_psk_modes_ext: false,
            has_alpn_ext: false,
            offers_alpn_http11: false,
            _pad: [0u8; 5],
        }
    }
}

#[cfg(not(verus_only))]
const _: () = {
    // ClientHelloParsed layout check (64-bit target, no unexpected growth).
    assert!(core::mem::size_of::<ClientHelloParsed>() <= 1440);
};

/// Parse a TLS 1.3 `ClientHello` record at the start of `buf`.
///
/// Enforces server cipher-suite preference (`TLS_CHACHA20_POLY1305_SHA256` preferred over
/// `TLS_AES_128_GCM_SHA256`) and parses RFC 8446 §4.2.9 `psk_key_exchange_modes` (`psk_dhe_ke`)
/// and §4.2.11 `pre_shared_key` (requiring `pre_shared_key` to be the final extension).
#[inline(never)]
fn record_seen_ext(seen_exts: &mut [u16; 128], seen_cnt: usize, ext_type: u16) -> (out: Option<usize>)
    requires
        seen_cnt <= 128,
    ensures
        match out {
            Some(next) => next == seen_cnt + 1 && next <= 128,
            None => true,
        },
{
    if seen_cnt >= 128 {
        return None;
    }
    let mut d: usize = 0;
    while d < seen_cnt
        invariant
            0 <= d <= seen_cnt,
            seen_cnt < 128,
        decreases seen_cnt - d,
    {
        if seen_exts[d] == ext_type {
            return None;
        }
        d += 1;
    }
    seen_exts[seen_cnt] = ext_type;
    Some(seen_cnt + 1)
}

#[inline(never)]
pub fn parse_client_hello_record(buf: &[u8]) -> (r: Option<ClientHelloParsed>)
    ensures
        r matches Some(ch) ==> ch.wf(buf@.len() as int),
{
    let mut out = ClientHelloParsed::empty();
    if parse_client_hello_record_into(buf, &mut out) {
        Some(out)
    } else {
        None
    }
}

/// Validate an RFC 7301 §3.1 ALPN `ProtocolNameList` extension payload and return `true`
/// iff every entry is cleanly framed (`1..=255` bytes, exact packing) and at least one entry
/// equals `b"http/1.1"`.
#[inline(never)]
fn parse_alpn_ext(buf: &[u8], start: usize, end: usize) -> (ok: bool)
    requires
        start <= end <= buf@.len(),
{
    if start > end || end > buf.len() {
        return false;
    }
    let n = end - start;
    if n < 3 {
        return false;
    }
    let list_len = read_u16_be(buf, start) as usize;
    if list_len < 2 || list_len != n - 2 {
        return false;
    }
    let mut offers_http11 = false;
    let mut i: usize = start + 2;
    while i < end
        invariant
            start + 2 <= i <= end,
            end <= buf@.len(),
        decreases end - i,
    {
        if end - i < 2 {
            return false;
        }
        let name_len = buf[i] as usize;
        i = i + 1;
        if name_len == 0 || name_len > end - i {
            return false;
        }
        if name_len == 8 {
            let mut acc: u64 = 0;
            let mut k: usize = 0;
            let mut p: usize = i;
            while k < 8 && p < end
                invariant
                    0 <= k <= 8,
                    i <= p <= end,
                    p == i + k,
                    end <= buf@.len(),
                decreases 8 - k,
            {
                acc = (acc << 8) | (buf[p] as u64);
                p = p + 1;
                k = k + 1;
            }
            if k == 8 && acc == 0x6874_7470_2f31_2e31u64 {
                offers_http11 = true;
            }
        }
        i = i + name_len;
    }
    i == end && offers_http11
}

/// @ct_contract(m3, layer = L0, len(buf = 0..=16645), range(total_rec = 44..=16645), entry_pub(buf, dst), exit_pub(dst), ret = u64)
#[inline(never)]
fn copy_sid_from_buf(buf: &[u8], total_rec: usize, dst: &mut [u8; 32]) -> (r: u64)
    requires
        44 <= total_rec <= buf@.len(),
    ensures
        r <= 33,
        r > 0 ==> (r - 1) <= 32 && 44 + ((r - 1) as int) <= total_rec,
{
    if total_rec < 44 || total_rec > buf.len() {
        return 0;
    }
    let sid_len = buf[43] as usize;
    if sid_len > 32 || sid_len > total_rec - 44 {
        return 0;
    }
    let mut j: usize = 0;
    while j < sid_len
        invariant
            0 <= j <= sid_len,
            sid_len <= 32,
            44 + sid_len <= total_rec,
            total_rec <= buf@.len(),
        decreases sid_len - j,
    {
        dst[j] = buf[44 + j];
        j += 1;
    }
    1 + (sid_len as u64)
}

/// @ct_contract(m3, layer = L0, no_rdata, len(buf = 0..=16645), entry_pub(buf), ret = u64)
#[inline(never)]
fn psk_ext_offers_stateless_ticket(
    buf: &[u8],
    ext_start_off: usize,
    ext_end: usize,
) -> (r: u64)
    requires
        ext_end == 0 || (ext_start_off >= 5 && ext_start_off <= ext_end && ext_end <= buf@.len()),
    ensures
        r <= 1,
{
    if ext_end == 0 || ext_start_off < 5 || ext_start_off > ext_end || ext_end > buf.len() {
        return 0;
    }
    let ext_len = ext_end - ext_start_off;
    if ext_len < 4 + STATELESS_TICKET_LEN {
        return 0;
    }
    let ids_len = read_u16_be(buf, ext_start_off) as usize;
    if ids_len < 7 || ids_len + 37 > ext_len {
        return 0;
    }
    let binders_off = 2 + ids_len;
    let binders_abs = ext_start_off + binders_off;
    let binders_len = read_u16_be(buf, binders_abs) as usize;
    if binders_len < 33 || binders_off + 2 + binders_len != ext_len {
        return 0;
    }
    let id0_len = read_u16_be(buf, ext_start_off + 2) as usize;
    if id0_len < 1 || 2 + id0_len + 4 > ids_len {
        return 0;
    }
    let b0_len = buf[binders_abs + 2] as usize;
    if b0_len < 32 || 1 + b0_len > binders_len {
        return 0;
    }
    if id0_len == STATELESS_TICKET_LEN && b0_len == 32 {
        1
    } else {
        0
    }
}

#[inline(never)]
pub fn parse_psk_ext(
    buf: &[u8],
    ext_start_off: usize,
    ext_end: usize,
    out: &mut ClientHelloParsed,
) -> (res: u8)
    requires
        ext_end == 0 || (ext_start_off >= 5 && ext_start_off <= ext_end && ext_end <= buf@.len()),
    ensures
        res <= 2,
        res != 0 ==> (ext_end == 0 ==> final(out).ch_trunc_hs_len == 0),
        res != 0 ==> (ext_end > 0 ==> final(out).ch_trunc_hs_len <= ext_end - 5),
        final(out).key_share_group == old(out).key_share_group,
{
    let mut zi: usize = 0;
    while zi < STATELESS_TICKET_LEN
        invariant
            0 <= zi <= STATELESS_TICKET_LEN,
        decreases STATELESS_TICKET_LEN - zi,
    {
        out.offered_ticket[zi] = 0;
        zi += 1;
    }
    let mut bi: usize = 0;
    while bi < 32
        invariant
            0 <= bi <= 32,
        decreases 32 - bi,
    {
        out.offered_binder[bi] = 0;
        bi += 1;
    }
    out.ch_trunc_hs_len = 0;
    if ext_end == 0 {
        return 1;
    }
    if ext_start_off < 5 || ext_start_off > ext_end || ext_end > buf.len() {
        return 0;
    }
    let ext_len = ext_end - ext_start_off;
    if ext_len < 44 {
        return 0;
    }
    let ids_len = read_u16_be(buf, ext_start_off) as usize;
    if ids_len < 7 || ids_len + 37 > ext_len {
        return 0;
    }
    let binders_off = 2 + ids_len;
    let binders_abs = ext_start_off + binders_off;
    if binders_abs + 3 > buf.len() {
        return 0;
    }
    let binders_len = read_u16_be(buf, binders_abs) as usize;
    if binders_len < 33 || binders_off + 2 + binders_len != ext_len {
        return 0;
    }
    let ids_end = ext_start_off + 2 + ids_len;
    let mut id_pos: usize = ext_start_off + 2;
    let mut num_identities: usize = 0;
    while id_pos < ids_end
        invariant
            ext_start_off + 2 <= id_pos <= ids_end,
            ids_end == ext_start_off + 2 + ids_len,
            ids_end >= 7,
            ids_end <= ext_end,
            ext_end <= buf@.len(),
            num_identities <= id_pos - (ext_start_off + 2),
        decreases ids_end - id_pos,
    {
        if id_pos > ids_end - 7 {
            return 0;
        }
        let cur_id_len = read_u16_be(buf, id_pos) as usize;
        if cur_id_len < 1 || cur_id_len > ids_end - id_pos - 6 {
            return 0;
        }
        id_pos = id_pos + 2 + cur_id_len + 4;
        num_identities += 1;
    }
    if id_pos != ids_end || num_identities == 0 {
        return 0;
    }

    let mut b_pos: usize = binders_abs + 2;
    let mut num_binders: usize = 0;
    while b_pos < ext_end
        invariant
            binders_abs + 2 <= b_pos <= ext_end,
            ext_end >= 33,
            ext_end <= buf@.len(),
            num_binders <= b_pos - (binders_abs + 2),
        decreases ext_end - b_pos,
    {
        if b_pos > ext_end - 33 {
            return 0;
        }
        let cur_b_len = buf[b_pos] as usize;
        if cur_b_len < 32 || cur_b_len > ext_end - b_pos - 1 {
            return 0;
        }
        b_pos = b_pos + 1 + cur_b_len;
        num_binders += 1;
    }
    if b_pos != ext_end || num_binders != num_identities {
        return 0;
    }

    let id0_len = read_u16_be(buf, ext_start_off + 2) as usize;
    if id0_len < 1 || 2 + id0_len + 4 > ids_len {
        return 0;
    }
    let b0_len = buf[binders_abs + 2] as usize;
    if b0_len < 32 || 1 + b0_len > binders_len {
        return 0;
    }
    if id0_len == STATELESS_TICKET_LEN
        && b0_len == 32
        && 4 + STATELESS_TICKET_LEN <= ext_len
        && ext_start_off + 4 + STATELESS_TICKET_LEN <= buf.len()
        && binders_abs + 35 <= buf.len()
    {
        let mut t_idx: usize = 0;
        while t_idx < STATELESS_TICKET_LEN
            invariant
                0 <= t_idx <= STATELESS_TICKET_LEN,
                ext_start_off + 4 + STATELESS_TICKET_LEN <= buf@.len(),
                ext_start_off + 4 + STATELESS_TICKET_LEN <= usize::MAX,
            decreases STATELESS_TICKET_LEN - t_idx,
        {
            out.offered_ticket[t_idx] = buf[ext_start_off + 4 + t_idx];
            t_idx += 1;
        }
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                binders_abs + 3 + 32 <= buf@.len(),
                binders_abs + 3 + 32 <= usize::MAX,
            decreases 32 - i,
        {
            out.offered_binder[i] = buf[binders_abs + 3 + i];
            i += 1;
        }
        out.ch_trunc_hs_len = ext_start_off + binders_off - 5;
        return 2;
    }
    1
}

/// @ct_contract(m3, layer = L0, no_rdata, len(buf = 0..=16645), entry_pub(buf, out_ek, out_x25519), exit_pub(out_ek, out_x25519), ret = u64)
#[inline(never)]
fn copy_hybrid_key_share_from_buf(
    buf: &[u8],
    off: usize,
    out_ek: &mut [u8; 1184],
    out_x25519: &mut [u8; 32],
) -> (ok: u64) {
    if off > buf.len() || buf.len() - off < 1216 {
        return 0;
    }
    let mut i: usize = 0;
    while i < 1184
        invariant
            0 <= i <= 1184,
            off + 1216 <= buf@.len(),
            off + 1216 <= usize::MAX,
        decreases 1184 - i,
    {
        out_ek[i] = buf[off + i];
        i += 1;
    }
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
            off + 1216 <= buf@.len(),
            off + 1216 <= usize::MAX,
        decreases 32 - j,
    {
        out_x25519[j] = buf[off + 1184 + j];
        j += 1;
    }
    1
}

/// @ct_contract(m3, layer = L0, no_rdata, len(buf = 0..=16645), entry_pub(buf, out_x25519), exit_pub(out_x25519), ret = u64)
#[inline(never)]
fn copy_x25519_key_share_from_buf(
    buf: &[u8],
    off: usize,
    out_x25519: &mut [u8; 32],
) -> (ok: u64) {
    if off > buf.len() {
        return 0;
    }
    if buf.len() - off < 32 {
        return 0;
    }
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            off + 32 <= buf@.len(),
            off + 32 <= usize::MAX,
        decreases 32 - i,
    {
        out_x25519[i] = buf[off + i];
        i += 1;
    }
    1
}

/// @ct_contract(m3, layer = L0, no_rdata, exit_pub(buf))
#[inline(never)]
fn zero_pub_32(buf: &mut [u8; 32]) {
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        buf[i] = 0;
        i += 1;
    }
}

fn parse_ch_key_share_ext(
    buf: &[u8],
    ext_start_off: usize,
    ext_end: usize,
    out_group: &mut u16,
    client_mlkem_ek: &mut [u8; 1184],
    client_x25519_pub: &mut [u8; 32],
) -> (ok: bool)
    requires
        ext_start_off <= ext_end,
        ext_end <= buf@.len(),
        ext_end <= 16645,
    ensures
        ok ==> (*final(out_group) == TLS_GROUP_X25519
            || *final(out_group) == TLS_GROUP_X25519MLKEM768),
{
    *out_group = 0;
    zero_pub_32(client_x25519_pub);
    let mut mi: usize = 0;
    while mi < 1184
        invariant
            0 <= mi <= 1184,
        decreases 1184 - mi,
    {
        client_mlkem_ek[mi] = 0;
        mi += 1;
    }
    if ext_start_off > ext_end || ext_end > buf.len() {
        return false;
    }
    let mut found_hybrid = false;
    let mut found_x25519 = false;
    if ext_end < ext_start_off + 2 || ext_start_off + 2 > buf.len() {
        return false;
    }
    let shares_len = read_u16_be(buf, ext_start_off) as usize;
    let mut s_pos = ext_start_off + 2;
    let shares_end = s_pos + shares_len;
    if shares_end != ext_end || shares_end > buf.len() {
        return false;
    }
    let mut seen_groups = [0u16; 128];
    let mut seen_g_cnt: usize = 0;
    while s_pos + 4 <= shares_end && s_pos + 4 <= buf.len()
        invariant
            s_pos <= shares_end,
            shares_end == ext_end,
            shares_end <= buf@.len(),
            ext_end <= 16645,
            seen_g_cnt <= 128,
        decreases shares_end - s_pos,
    {
        let grp = read_u16_be(buf, s_pos);
        let klen = read_u16_be(buf, s_pos + 2) as usize;
        s_pos = s_pos + 4;
        // RFC 8446 §4.2.8: `opaque key_exchange<1..2^16-1>` MUST be non-empty.
        if klen == 0 || klen > shares_end - s_pos || s_pos + klen > buf.len() {
            return false;
        }
        // RFC 8446 §4.2.8: clients MUST NOT offer multiple KeyShareEntry values for the same group.
        match record_seen_ext(&mut seen_groups, seen_g_cnt, grp) {
            Some(next_cnt) => {
                seen_g_cnt = next_cnt;
            }
            None => {
                return false;
            }
        }
        if grp == TLS_GROUP_X25519MLKEM768 {
            if klen != 1216 {
                return false;
            }
            if !found_hybrid {
                if copy_hybrid_key_share_from_buf(
                    buf,
                    s_pos,
                    client_mlkem_ek,
                    client_x25519_pub,
                ) != 0
                {
                    found_hybrid = true;
                }
            }
        } else if grp == TLS_GROUP_X25519 {
            if klen != 32 {
                return false;
            }
            if !found_hybrid && !found_x25519 {
                if copy_x25519_key_share_from_buf(buf, s_pos, client_x25519_pub) != 0 {
                    found_x25519 = true;
                }
            }
        }
        s_pos = s_pos + klen;
    }
    if s_pos != shares_end {
        return false;
    }
    if found_hybrid {
        *out_group = TLS_GROUP_X25519MLKEM768;
        true
    } else if found_x25519 {
        *out_group = TLS_GROUP_X25519;
        true
    } else {
        false
    }
}

pub fn parse_client_hello_record_into(buf: &[u8], out: &mut ClientHelloParsed) -> (ok: bool)
    ensures
        ok ==> final(out).wf(buf@.len() as int),
{
    let total_rec = match check_record_complete(buf) {
        Some(t) => t,
        None => return false,
    };
    if buf[0] != TLS_CONTENT_HANDSHAKE {
        return false;
    }
    let rec_payload_len = total_rec - 5;
    if rec_payload_len < 42 {
        return false;
    }
    if buf[5] != TLS_HS_CLIENT_HELLO {
        return false;
    }
    let ch_body_len = read_u24_be(buf, 6);
    if ch_body_len + 4 != rec_payload_len {
        return false;
    }
    let hs_len = rec_payload_len;
    // Legacy version at buf[9..11]
    let legacy_ver = read_u16_be(buf, 9);
    if legacy_ver < 0x0301 {
        return false;
    }

    let mut pos: usize = 43;
    if pos >= total_rec {
        return false;
    }
    let sid_len = buf[pos] as usize;
    pos += 1;
    if sid_len > 32 || pos + sid_len > total_rec {
        return false;
    }
    pos = pos + sid_len;

    // CipherSuites vector (server preference: TLS_CHACHA20_POLY1305_SHA256 > TLS_AES_128_GCM_SHA256)
    if pos + 2 > total_rec {
        return false;
    }
    let cs_bytes = read_u16_be(buf, pos) as usize;
    pos += 2;
    let cs_end = pos + cs_bytes;
    if cs_bytes < 2 || cs_end > total_rec {
        return false;
    }
    let mut saw_chacha = false;
    let mut saw_aes = false;
    let mut cs_pos: usize = pos;
    while cs_pos + 2 <= cs_end
        invariant
            pos <= cs_pos <= cs_end,
            cs_end == pos + cs_bytes,
            cs_bytes <= 65535,
            pos >= 46,
            cs_end <= total_rec,
            total_rec <= 16645,
            total_rec <= buf@.len(),
        decreases cs_end - cs_pos,
    {
        if cs_pos >= buf.len() || cs_pos + 1 >= buf.len() {
            return false;
        }
        let suite = read_u16_be(buf, cs_pos);
        if suite == TLS_CHACHA20_POLY1305_SHA256 {
            saw_chacha = true;
        } else if suite == TLS_AES_128_GCM_SHA256 {
            saw_aes = true;
        }
        cs_pos = cs_pos + 2;
    }
    if cs_pos != cs_end {
        return false;
    }
    let chosen_cs: u16 = if saw_chacha {
        TLS_CHACHA20_POLY1305_SHA256
    } else if saw_aes {
        TLS_AES_128_GCM_SHA256
    } else {
        return false;
    };
    pos = cs_end;

    // CompressionMethods vector (RFC 8446 §4.1.2: MUST be exactly [0x01, 0x00])
    if pos + 2 > total_rec {
        return false;
    }
    if buf[pos] != 1 || buf[pos + 1] != 0 {
        return false;
    }
    pos = pos + 2;

    // Extensions vector
    if pos + 2 > total_rec {
        return false;
    }
    let exts_len = read_u16_be(buf, pos) as usize;
    pos += 2;
    if pos + exts_len != total_rec {
        return false;
    }
    let exts_end = pos + exts_len;

    let mut ext_flags: u64 = 0;
    let mut ks_start: usize = 0;
    let mut ks_end: usize = 0;
    let mut psk_start: usize = 0;
    let mut psk_end: usize = 0;
    let mut seen_exts = [0u16; 128];
    let mut seen_cnt: usize = 0;

    while pos + 4 <= exts_end
        invariant
            pos >= 5,
            pos <= exts_end,
            ks_start <= ks_end,
            ks_end <= exts_end,
            psk_start <= psk_end,
            psk_end == 0 || psk_start >= 5,
            psk_end <= exts_end,
            exts_end == total_rec,
            total_rec == 5 + hs_len,
            total_rec <= 16645,
            total_rec <= buf@.len(),
            seen_cnt <= 128,
        decreases exts_end - pos,
    {
        let ext_type = read_u16_be(buf, pos);
        let ext_len = read_u16_be(buf, pos + 2) as usize;
        pos = pos + 4;
        let ext_end = pos + ext_len;
        if ext_end > exts_end {
            return false;
        }
        // RFC 8446 §4.2: duplicate extension types in the same extension block are forbidden.
        match record_seen_ext(&mut seen_exts, seen_cnt, ext_type) {
            Some(next_cnt) => {
                seen_cnt = next_cnt;
            }
            None => {
                return false;
            }
        }

        if ext_type == TLS_EXT_SUPPORTED_VERSIONS {
            if ext_len < 3 {
                return false;
            }
            let list_len = buf[pos] as usize;
            let list_end = pos + 1 + list_len;
            if list_len < 2 || (list_len % 2) != 0 || list_end != ext_end {
                return false;
            }
            let mut found_tls13: u64 = 0;
            let mut v_pos: usize = pos + 1;
            while v_pos + 2 <= list_end
                invariant
                    pos + 1 <= v_pos <= list_end,
                    list_end <= exts_end,
                    exts_end <= 16645,
                    exts_end <= buf@.len(),
                decreases list_end - v_pos,
            {
                let ver = read_u16_be(buf, v_pos);
                found_tls13 |= (ver == 0x0304) as u64;
                v_pos = v_pos + 2;
            }
            if found_tls13 != 0 {
                ext_flags |= 1;
            }
        } else if ext_type == TLS_EXT_KEY_SHARE {
            ks_start = pos;
            ks_end = ext_end;
        } else if ext_type == TLS_EXT_SIGNATURE_ALGORITHMS {
            if ext_len < 4 {
                return false;
            }
            let list_len = read_u16_be(buf, pos) as usize;
            if (list_len % 2) != 0 || pos + 2 + list_len != ext_end {
                return false;
            }
            let mut sa_pos = pos + 2;
            while sa_pos + 2 <= ext_end
                invariant
                    pos + 2 <= sa_pos <= ext_end,
                    ext_end <= exts_end,
                    exts_end <= 16645,
                    exts_end <= buf@.len(),
                decreases ext_end - sa_pos,
            {
                let scheme = read_u16_be(buf, sa_pos);
                ext_flags |= (((scheme == TLS_SIG_ECDSA_SECP256R1_SHA256) as u64) << 2)
                    | (((scheme == TLS_SIG_ECDSA_SECP384R1_SHA384) as u64) << 3);
                sa_pos = sa_pos + 2;
            }
            if list_len < 2 {
                return false;
            }
            ext_flags |= 2;
        } else if ext_type == TLS_EXT_PSK_KEY_EXCHANGE_MODES {
            if ext_len < 2 {
                return false;
            }
            let modes_len = buf[pos] as usize;
            let modes_end = pos + 1 + modes_len;
            if modes_len < 1 || modes_end != ext_end {
                return false;
            }
            let mut m_pos: usize = pos + 1;
            while m_pos < ext_end
                invariant
                    pos + 1 <= m_pos <= ext_end,
                    ext_end <= exts_end,
                    exts_end <= 16645,
                    exts_end <= buf@.len(),
                decreases ext_end - m_pos,
            {
                ext_flags |= ((buf[m_pos] == TLS_PSK_DHE_KE) as u64) << 4;
                m_pos += 1;
            }
            ext_flags |= 32;
        } else if ext_type == TLS_EXT_ALPN {
            // RFC 7301 §3.1/§3.2: validate ProtocolNameList framing and require "http/1.1".
            if !parse_alpn_ext(buf, pos, ext_end) {
                return false;
            }
            ext_flags |= 64;
        } else if ext_type == TLS_EXT_PRE_SHARED_KEY {
            // RFC 8446 §4.2.11: pre_shared_key MUST be the final extension in ClientHello.
            if ext_end != exts_end || exts_end != total_rec {
                return false;
            }
            psk_start = pos;
            psk_end = ext_end;
            ext_flags |= (psk_ext_offers_stateless_ticket(buf, pos, ext_end) & 1) << 7;
        }

        pos = ext_end;
    }

    let has_tls13 = (ext_flags & 1) != 0;
    let has_sig_algs_ext = (ext_flags & 2) != 0;
    let offers_ecdsa_p256 = (ext_flags & 4) != 0;
    let offers_ecdsa_p384 = (ext_flags & 8) != 0;
    let has_psk_dhe_mode = (ext_flags & 16) != 0;
    let has_psk_modes_ext = (ext_flags & 32) != 0;
    let has_alpn_ext = (ext_flags & 64) != 0;
    let has_offered_psk = (ext_flags & 128) != 0;

    if pos != exts_end || !has_tls13 || ks_end == 0 || ext_flags > 0xff {
        return false;
    }

    if !parse_ch_key_share_ext(
        buf,
        ks_start,
        ks_end,
        &mut out.key_share_group,
        &mut out.client_mlkem_ek,
        &mut out.client_x25519_pub,
    ) {
        return false;
    }
    if parse_psk_ext(buf, psk_start, psk_end, out) == 0 {
        return false;
    }

    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            total_rec <= buf@.len(),
            total_rec >= 47,
            psk_end == 0 ==> out.ch_trunc_hs_len == 0,
            psk_end > 0 ==> out.ch_trunc_hs_len <= psk_end - 5,
        decreases 32 - i,
    {
        out.client_random[i] = buf[11 + i];
        i += 1;
    }

    zero_pub_32(&mut out.session_id);
    let sid_res = copy_sid_from_buf(buf, total_rec, &mut out.session_id);
    if sid_res == 0 || sid_res > 33 {
        return false;
    }
    let sid_len_post = (sid_res - 1) as usize;

    out.record_len = total_rec;
    out.hs_len = hs_len;
    out.cipher_suite = chosen_cs;
    out.session_id_len = sid_len_post;
    out.has_psk_dhe_mode = has_psk_dhe_mode;
    out.has_offered_psk = has_offered_psk;
    out.offers_ecdsa_p256 = offers_ecdsa_p256;
    out.offers_ecdsa_p384 = offers_ecdsa_p384;
    out.has_sig_algs_ext = has_sig_algs_ext;
    out.has_psk_ext = psk_end != 0;
    out.has_psk_modes_ext = has_psk_modes_ext;
    out.has_alpn_ext = has_alpn_ext;
    out.offers_alpn_http11 = has_alpn_ext;
    out._pad = [0u8; 5];
    true
}


} // verus!
