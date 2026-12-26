//! TLS 1.3 client handshake record builder and ServerHello/Finished processing.

use vstd::prelude::*;

use crate::aead::{
    TLS_AES_128_GCM_SHA256, TLS_CHACHA20_POLY1305_SHA256, ct_eq_32, ct_is_zero_32, zeroize_32,
    zeroize_64, zeroize_slice,
};
use crate::sha256::{Sha256, derive_secret, hkdf_expand_label, hkdf_extract, hmac_sha256, sha256};
use crate::x25519::x25519;
use crate::*;

verus! {

#[cfg(verus_only)]
use crate::sha256::{spec_derive_secret, spec_hkdf_extract, spec_sha256};
#[cfg(verus_only)]
use crate::x25519::{spec_le32_val, spec_le_bytes_prefix, spec_pow8, spec_rfc7748_x25519};
use crate::x509::{
    verify_tls13_server_cert_and_cv_policy,
};
#[cfg(verus_only)]
use crate::x509::spec_tls13_cert_chain_and_cv_sound_policy;

// ===========================================================================
// TLS 1.3 Client Record & Handshake Functions (M5: GCP & ACME HTTPS Client)
// ===========================================================================

/// Build a TLS 1.3 `ClientHello` record with SNI `sni_host`, `X25519` key share,
/// and `TLS_CHACHA20_POLY1305_SHA256` + `TLS_AES_128_GCM_SHA256` cipher suites.
/// Returns the total record length written to `out_record[..rec_len]` (`<= 256`).
pub fn build_client_hello_record(
    sni_host: &[u8],
    client_random: &[u8; 32],
    session_id: &[u8; 32],
    client_x25519_pub: &[u8; 32],
    allow_p256: bool,
    out_record: &mut [u8; 256],
) -> (rec_len: usize)
    requires
        1 <= sni_host@.len() <= 64,
    ensures
        50 <= rec_len <= 256,
{
    let hlen = sni_host.len();
    // Extensions:
    //   1. server_name (0x0000): 4 (hdr) + 2 (list_len = 3+hlen) + 1 (type=0) + 2 (hlen) + hlen = 9 + hlen
    //   2. supported_versions (0x002b): 4 (hdr) + 1 (list_len=2) + 2 (0x0304) = 7
    //   3. supported_groups (0x000a): 4 (hdr) + 2 (list_len=2) + 2 (0x001d) = 8
    //   4. signature_algorithms (0x000d):
    //        allow_p256=false -> 4 + 2 + 4 (0x0503, 0x0804) = 10
    //        allow_p256=true  -> 4 + 2 + 6 (0x0503, 0x0804, 0x0403) = 12
    //   5. key_share (0x0033): 4 (hdr) + 2 (shares_len=36) + 2 (0x001d) + 2 (32) + 32 = 42
    // Total exts_len = 76 + hlen (or 78 + hlen when allow_p256).
    let sigalg_list_len: usize = if allow_p256 { 6 } else { 4 };
    let exts_len = 72 + sigalg_list_len + hlen;
    // ClientHello body:
    //   2 (ver 0x0303) + 32 (random) + 1 + 32 (session_id) + 2 + 4 (cipher_suites) + 2 (comp) + 2 (exts_len) + exts_len
    //   = 77 + exts_len = 157 + hlen.
    let ch_body_len = 77 + exts_len;
    let hs_len = 4 + ch_body_len;
    let total_rec_len = 5 + hs_len;

    out_record[0] = TLS_CONTENT_HANDSHAKE;
    out_record[1] = 0x03;
    out_record[2] = 0x01;
    write_u16_be(out_record, 3, hs_len as u16);

    out_record[5] = TLS_HS_CLIENT_HELLO;
    out_record[6] = 0x00;
    out_record[7] = ((ch_body_len >> 8) & 0xff) as u8;
    out_record[8] = (ch_body_len & 0xff) as u8;
    out_record[9] = 0x03;
    out_record[10] = 0x03;

    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        out_record[11 + i] = client_random[i];
        i += 1;
    }
    out_record[43] = 32;
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
        decreases 32 - j,
    {
        out_record[44 + j] = session_id[j];
        j += 1;
    }

    // CipherSuites: length 4, [0x1303, 0x1301]
    out_record[76] = 0x00;
    out_record[77] = 0x04;
    write_u16_be(out_record, 78, TLS_CHACHA20_POLY1305_SHA256);
    write_u16_be(out_record, 80, TLS_AES_128_GCM_SHA256);
    // CompressionMethods: length 1, [0x00]
    out_record[82] = 0x01;
    out_record[83] = 0x00;

    // Extensions length
    write_u16_be(out_record, 84, exts_len as u16);

    // Ext 1: supported_versions (0x002b) at fixed offset 86..93
    write_u16_be(out_record, 86, TLS_EXT_SUPPORTED_VERSIONS);
    write_u16_be(out_record, 88, 3);
    out_record[90] = 2;
    write_u16_be(out_record, 91, 0x0304);

    // Ext 2: supported_groups (0x000a) at fixed offset 93..101 — X25519 only
    write_u16_be(out_record, 93, 0x000a);
    write_u16_be(out_record, 95, 4);
    write_u16_be(out_record, 97, 2);
    write_u16_be(out_record, 99, TLS_GROUP_X25519);

    // Ext 3: key_share (0x0033) at fixed offset 101..143
    write_u16_be(out_record, 101, TLS_EXT_KEY_SHARE);
    write_u16_be(out_record, 103, 38);
    write_u16_be(out_record, 105, 36);
    write_u16_be(out_record, 107, TLS_GROUP_X25519);
    write_u16_be(out_record, 109, 32);
    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
        decreases 32 - k,
    {
        out_record[111 + k] = client_x25519_pub[k];
        k += 1;
    }

    // Ext 4: server_name (0x0000) at fixed start 143..152 + hlen
    write_u16_be(out_record, 143, 0x0000);
    write_u16_be(out_record, 145, (5 + hlen) as u16);
    write_u16_be(out_record, 147, (3 + hlen) as u16);
    out_record[149] = 0x00; // host_name type
    write_u16_be(out_record, 150, hlen as u16);
    let mut s: usize = 0;
    while s < hlen
        invariant
            0 <= s <= hlen,
            hlen == sni_host@.len(),
            1 <= hlen <= 64,
        decreases hlen - s,
    {
        out_record[152 + s] = sni_host[s];
        s += 1;
    }

    // Ext 5: signature_algorithms (0x000d) last at pos = 152 + hlen
    let pos = 152 + hlen;
    write_u16_be(out_record, pos, TLS_EXT_SIGNATURE_ALGORITHMS);
    write_u16_be(out_record, pos + 2, (2 + sigalg_list_len) as u16);
    write_u16_be(out_record, pos + 4, sigalg_list_len as u16);
    write_u16_be(out_record, pos + 6, 0x0503); // ecdsa_secp384r1_sha384
    write_u16_be(out_record, pos + 8, 0x0804); // rsa_pss_rsae_sha256
    write_u16_be(out_record, pos + 10, 0x0403); // ecdsa_secp256r1_sha256 (past total_rec_len if !allow_p256)

    total_rec_len
}

/// RFC 8446 §4.1.3 `HelloRetryRequest` sentinel `server_random` (SHA-256("HelloRetryRequest")).
pub open spec fn spec_hrr_server_random() -> Seq<u8> {
    seq![
        0xcfu8, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ]
}

/// Build a hybrid `X25519MLKEM768` + `X25519` TLS 1.3 `ClientHello` record into `out_record`.
/// Uses fixed-offset extensions first (`supported_versions`, `supported_groups` `[0x11EC, 0x001D]`,
/// `key_share` `[0x11EC (1216 B = ek || x25519_pub), 0x001D (32 B)]`), followed by `server_name`
/// and `signature_algorithms` (`[0x0503, 0x0804]` or `[0x0503, 0x0804, 0x0403]`).
pub fn build_client_hello_record_hybrid(
    sni_host: &[u8],
    client_random: &[u8; 32],
    session_id: &[u8; 32],
    client_mlkem_ek: &[u8; 1184],
    client_x25519_pub: &[u8; 32],
    allow_p256: bool,
    out_record: &mut [u8; 1536],
) -> (rec_len: usize)
    requires
        1 <= sni_host@.len() <= 64,
    ensures
        1384 <= rec_len <= 1536,
{
    let hlen = sni_host.len();
    // Extensions:
    //   1. supported_versions (0x002b): 7 B (86..93)
    //   2. supported_groups (0x000a): 4 + 2 + 4 = 10 B (93..103): [0x11EC, 0x001D]
    //   3. key_share (0x0033): 4 + 2 + (4 + 1216) + (4 + 32) = 1262 B (103..1365)
    //   4. server_name (0x0000): 9 + hlen B (1365..1374 + hlen)
    //   5. signature_algorithms (0x000d): 6 + sigalg_list_len B (1374 + hlen..)
    // Total exts_len = 1294 + sigalg_list_len + hlen.
    let sigalg_list_len: usize = if allow_p256 { 6 } else { 4 };
    let exts_len = 1294 + sigalg_list_len + hlen;
    let ch_body_len = 77 + exts_len;
    let hs_len = 4 + ch_body_len;
    let total_rec_len = 5 + hs_len;

    out_record[0] = TLS_CONTENT_HANDSHAKE;
    out_record[1] = 0x03;
    out_record[2] = 0x01;
    write_u16_be(out_record, 3, hs_len as u16);

    out_record[5] = TLS_HS_CLIENT_HELLO;
    out_record[6] = 0x00;
    out_record[7] = ((ch_body_len >> 8) & 0xff) as u8;
    out_record[8] = (ch_body_len & 0xff) as u8;
    out_record[9] = 0x03;
    out_record[10] = 0x03;

    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        out_record[11 + i] = client_random[i];
        i += 1;
    }
    out_record[43] = 32;
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
        decreases 32 - j,
    {
        out_record[44 + j] = session_id[j];
        j += 1;
    }

    // CipherSuites: length 4, [0x1303, 0x1301]
    out_record[76] = 0x00;
    out_record[77] = 0x04;
    write_u16_be(out_record, 78, TLS_CHACHA20_POLY1305_SHA256);
    write_u16_be(out_record, 80, TLS_AES_128_GCM_SHA256);
    out_record[82] = 0x01;
    out_record[83] = 0x00;
    write_u16_be(out_record, 84, exts_len as u16);

    // Ext 1: supported_versions (0x002b) at 86..93
    write_u16_be(out_record, 86, TLS_EXT_SUPPORTED_VERSIONS);
    write_u16_be(out_record, 88, 3);
    out_record[90] = 2;
    write_u16_be(out_record, 91, 0x0304);

    // Ext 2: supported_groups (0x000a) at 93..103 — [X25519MLKEM768, X25519]
    write_u16_be(out_record, 93, 0x000a);
    write_u16_be(out_record, 95, 6);
    write_u16_be(out_record, 97, 4);
    write_u16_be(out_record, 99, TLS_GROUP_X25519MLKEM768);
    write_u16_be(out_record, 101, TLS_GROUP_X25519);

    // Ext 3: key_share (0x0033) at 103..1365
    write_u16_be(out_record, 103, TLS_EXT_KEY_SHARE);
    write_u16_be(out_record, 105, 1258);
    write_u16_be(out_record, 107, 1256);
    // Share 1: X25519MLKEM768 (0x11EC), 1216 B = ek(1184) || x25519_pub(32)
    write_u16_be(out_record, 109, TLS_GROUP_X25519MLKEM768);
    write_u16_be(out_record, 111, 1216);
    let mut m: usize = 0;
    while m < 1184
        invariant
            0 <= m <= 1184,
        decreases 1184 - m,
    {
        out_record[113 + m] = client_mlkem_ek[m];
        m += 1;
    }
    let mut k1: usize = 0;
    while k1 < 32
        invariant
            0 <= k1 <= 32,
        decreases 32 - k1,
    {
        out_record[1297 + k1] = client_x25519_pub[k1];
        k1 += 1;
    }
    // Share 2: X25519 (0x001D), 32 B
    write_u16_be(out_record, 1329, TLS_GROUP_X25519);
    write_u16_be(out_record, 1331, 32);
    let mut k2: usize = 0;
    while k2 < 32
        invariant
            0 <= k2 <= 32,
        decreases 32 - k2,
    {
        out_record[1333 + k2] = client_x25519_pub[k2];
        k2 += 1;
    }

    // Ext 4: server_name (0x0000) at 1365..1374 + hlen
    write_u16_be(out_record, 1365, 0x0000);
    write_u16_be(out_record, 1367, (5 + hlen) as u16);
    write_u16_be(out_record, 1369, (3 + hlen) as u16);
    out_record[1371] = 0x00;
    write_u16_be(out_record, 1372, hlen as u16);
    let mut s: usize = 0;
    while s < hlen
        invariant
            0 <= s <= hlen,
            hlen == sni_host@.len(),
            1 <= hlen <= 64,
        decreases hlen - s,
    {
        out_record[1374 + s] = sni_host[s];
        s += 1;
    }

    // Ext 5: signature_algorithms (0x000d) last at pos = 1374 + hlen
    let pos = 1374 + hlen;
    write_u16_be(out_record, pos, TLS_EXT_SIGNATURE_ALGORITHMS);
    write_u16_be(out_record, pos + 2, (2 + sigalg_list_len) as u16);
    write_u16_be(out_record, pos + 4, sigalg_list_len as u16);
    write_u16_be(out_record, pos + 6, 0x0503);
    write_u16_be(out_record, pos + 8, 0x0804);
    write_u16_be(out_record, pos + 10, 0x0403);

    total_rec_len
}

/// Parsed fields from a TLS 1.3 `ServerHello` record.
#[derive(Clone, Copy)]
pub struct ServerHelloParsed {
    pub record_len: usize,
    pub hs_len: usize,
    pub cipher_suite: u16,
    pub key_share_group: u16,
    pub server_random: [u8; 32],
    pub server_x25519_pub: [u8; 32],
    pub server_mlkem_ct: [u8; 1088],
}

impl ServerHelloParsed {
    pub open spec fn wf(&self, buf_len: int) -> bool {
        &&& self.record_len == 5 + self.hs_len
        &&& self.record_len <= buf_len
        &&& (self.cipher_suite == TLS_CHACHA20_POLY1305_SHA256
            || self.cipher_suite == TLS_AES_128_GCM_SHA256)
        &&& (self.key_share_group == TLS_GROUP_X25519
            || self.key_share_group == TLS_GROUP_X25519MLKEM768)
        &&& (self.key_share_group == TLS_GROUP_X25519
            || self.key_share_group == TLS_GROUP_X25519MLKEM768)
        &&& self.server_random@ != spec_hrr_server_random()
    }

    /// All-zero placeholder for `parse_server_hello_record_into`.
    #[inline]
    pub fn empty() -> (s: Self) {
        Self {
            record_len: 0,
            hs_len: 0,
            cipher_suite: 0,
            key_share_group: 0,
            server_random: [0u8; 32],
            server_x25519_pub: [0u8; 32],
            server_mlkem_ct: [0u8; 1088],
        }
    }
}

#[cfg(not(verus_only))]
const _: () = {
    // ServerHelloParsed layout check (8-byte aligned, no unexpected interior padding).
    let sum = core::mem::size_of::<usize>() * 2 + 2 + 2 + 32 + 32 + 1088;
    assert!(core::mem::size_of::<ServerHelloParsed>() == sum.div_ceil(8) * 8);
};

/// Parse a TLS 1.3 `ServerHello` record at the start of `buf` into `out` in-place.
#[inline(never)]
pub fn parse_server_hello_record_into(buf: &[u8], out: &mut ServerHelloParsed) -> (ok: bool)
    ensures
        ok ==> final(out).wf(buf@.len() as int),
{
    *out = ServerHelloParsed::empty();
    let total_rec = match check_record_complete(buf) {
        Some(t) => t,
        None => return false,
    };
    if buf[0] != TLS_CONTENT_HANDSHAKE {
        return false;
    }
    let rec_payload_len = total_rec - 5;
    if rec_payload_len < 44 {
        return false;
    }
    if buf[5] != TLS_HS_SERVER_HELLO {
        return false;
    }
    let sh_body_len = read_u24_be(buf, 6);
    if sh_body_len + 4 != rec_payload_len {
        return false;
    }
    let hs_len = rec_payload_len;
    let legacy_ver = read_u16_be(buf, 9);
    if legacy_ver != 0x0303 {
        return false;
    }

    let hrr_magic: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    let mut is_hrr = true;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            total_rec <= buf@.len(),
            total_rec >= 49,
            !is_hrr ==> exists|k: int| 0 <= k < (i as int) && out.server_random@[k] != hrr_magic@[k],
        decreases 32 - i,
    {
        let b = buf[11 + i];
        out.server_random[i] = b;
        if b != hrr_magic[i] {
            is_hrr = false;
        }
        i += 1;
    }
    if is_hrr {
        return false;
    }
    proof {
        assert(hrr_magic@ =~= spec_hrr_server_random());
        let k = choose|k: int| 0 <= k < 32 && out.server_random@[k] != hrr_magic@[k];
        assert(out.server_random@[k] != spec_hrr_server_random()[k]);
    }

    let mut pos: usize = 43;
    if pos >= total_rec {
        return false;
    }
    let sid_len = buf[pos] as usize;
    pos += 1;
    if sid_len > 32 || pos + sid_len + 5 > total_rec {
        return false;
    }
    pos = pos + sid_len;

    let cipher_suite = read_u16_be(buf, pos);
    if cipher_suite != TLS_CHACHA20_POLY1305_SHA256 && cipher_suite != TLS_AES_128_GCM_SHA256 {
        return false;
    }
    let comp_method = buf[pos + 2];
    if comp_method != 0 {
        return false;
    }
    let exts_len = read_u16_be(buf, pos + 3) as usize;
    pos = pos + 5;
    if pos + exts_len != total_rec {
        return false;
    }
    let exts_end = pos + exts_len;

    let mut has_tls13 = false;
    let mut has_key_share = false;
    let mut key_share_group: u16 = 0;
    let mut seen_exts = [0u16; 128];
    let mut seen_cnt: usize = 0;

    while pos + 4 <= exts_end && pos + 4 <= buf.len()
        invariant
            pos <= exts_end,
            exts_end <= 65536,
            exts_end == total_rec,
            total_rec <= buf@.len(),
            seen_cnt <= 128,
            has_key_share ==> (key_share_group == TLS_GROUP_X25519
                || key_share_group == TLS_GROUP_X25519MLKEM768),
        decreases exts_end - pos,
    {
        let ext_type = read_u16_be(buf, pos);
        let ext_len = read_u16_be(buf, pos + 2) as usize;
        pos = pos + 4;
        if pos + ext_len > exts_end || pos + ext_len > buf.len() {
            return false;
        }
        let mut d: usize = 0;
        while d < seen_cnt
            invariant
                0 <= d <= seen_cnt,
                seen_cnt <= 128,
            decreases seen_cnt - d,
        {
            if seen_exts[d] == ext_type {
                return false;
            }
            d += 1;
        }
        if seen_cnt == 128 {
            return false;
        }
        seen_exts[seen_cnt] = ext_type;
        seen_cnt += 1;
        if ext_type == TLS_EXT_SUPPORTED_VERSIONS {
            if ext_len == 2 && read_u16_be(buf, pos) == 0x0304 {
                has_tls13 = true;
            } else {
                return false;
            }
        } else if ext_type == TLS_EXT_KEY_SHARE {
            if ext_len == 36
                && read_u16_be(buf, pos) == TLS_GROUP_X25519
                && read_u16_be(buf, pos + 2) == 32
            {
                let start = pos + 4;
                let end = pos + 36;
                if start > end || end > buf.len() {
                    return false;
                }
                let share = &buf[start..end];
                let mut k: usize = 0;
                while k < 32
                    invariant
                        0 <= k <= 32,
                        share@.len() == 32,
                    decreases 32 - k,
                {
                    out.server_x25519_pub[k] = share[k];
                    k += 1;
                }
                key_share_group = TLS_GROUP_X25519;
                has_key_share = true;
            } else if ext_len == 1124
                && read_u16_be(buf, pos) == TLS_GROUP_X25519MLKEM768
                && read_u16_be(buf, pos + 2) == 1120
            {
                let start = pos + 4;
                let end = pos + 1124;
                if start > end || end > buf.len() {
                    return false;
                }
                let share = &buf[start..end];
                let mut m: usize = 0;
                while m < 1088
                    invariant
                        0 <= m <= 1088,
                        share@.len() == 1120,
                    decreases 1088 - m,
                {
                    out.server_mlkem_ct[m] = share[m];
                    m += 1;
                }
                let mut k: usize = 0;
                while k < 32
                    invariant
                        0 <= k <= 32,
                        share@.len() == 1120,
                    decreases 32 - k,
                {
                    out.server_x25519_pub[k] = share[1088 + k];
                    k += 1;
                }
                key_share_group = TLS_GROUP_X25519MLKEM768;
                has_key_share = true;
            } else {
                return false;
            }
        }
        pos = pos + ext_len;
    }

    if pos != exts_end || !has_tls13 || !has_key_share {
        return false;
    }

    out.record_len = total_rec;
    out.hs_len = hs_len;
    out.cipher_suite = cipher_suite;
    out.key_share_group = key_share_group;
    true
}

/// Parse a TLS 1.3 `ServerHello` record at the start of `buf`.
#[inline(never)]
pub fn parse_server_hello_record(buf: &[u8]) -> (r: Option<ServerHelloParsed>)
    ensures
        r matches Some(sh) ==> sh.wf(buf@.len() as int),
{
    let mut sh = ServerHelloParsed::empty();
    if parse_server_hello_record_into(buf, &mut sh) {
        Some(sh)
    } else {
        None
    }
}

/// Handshake keys and secrets derived by the TLS 1.3 client upon receiving `ServerHello`.
#[derive(Clone, Copy)]
pub struct ClientHandshakeKeys {
    pub cipher_suite: u16,
    pub valid_shared_secret: bool,
    pub handshake_secret: [u8; 32],
    pub c_hs_traffic: [u8; 32],
    pub s_hs_traffic: [u8; 32],
    pub c_hs_keys: TrafficKeys,
    pub s_hs_keys: TrafficKeys,
}

impl ClientHandshakeKeys {
    /// Scrub all client handshake secrets and derived traffic keys.
    #[inline(never)]
    pub fn zeroize(&mut self) {
        self.cipher_suite = 0;
        self.valid_shared_secret = false;
        zeroize_32(&mut self.handshake_secret);
        zeroize_32(&mut self.c_hs_traffic);
        zeroize_32(&mut self.s_hs_traffic);
        self.c_hs_keys.zeroize();
        self.s_hs_keys.zeroize();
    }
}

pub open spec fn spec_le_u256_to_bytes(v: nat) -> Seq<u8> {
    Seq::new(32, |i: int| ((v / spec_pow8(i as nat)) % 256) as u8)
}

pub open spec fn spec_u256_le_bytes(v: nat) -> Seq<u8> {
    spec_le_u256_to_bytes(v)
}

proof fn lemma_pow8_pos_and_prefix_bound(b: Seq<u8>, n: nat)
    requires
        n <= b.len(),
    ensures
        spec_pow8(n) > 0,
        spec_le_bytes_prefix(b, n) < spec_pow8(n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_pow8_pos_and_prefix_bound(b, m);
        let p = spec_pow8(m);
        let lo = spec_le_bytes_prefix(b, m);
        let d = b[m as int] as nat;
        assert(lo + d * p < 256 * p) by (nonlinear_arith)
            requires
                lo < p,
                d <= 255,
                p > 0,
        ;
    }
}

proof fn lemma_pow8_split(k: nat, m: nat)
    requires
        k < m,
    ensures
        spec_pow8(m) == spec_pow8(k) * 256 * spec_pow8((m - k - 1) as nat),
    decreases m - k,
{
    if m == k + 1 {
        assert(((m - k - 1) as nat) == 0);
        assert(spec_pow8(0) == 1);
        let pk = spec_pow8(k);
        assert(256 * pk == pk * 256 * 1) by (nonlinear_arith);
    } else {
        let m1 = (m - 1) as nat;
        lemma_pow8_split(k, m1);
        let r1 = (m1 - k - 1) as nat;
        assert(((m - k - 1) as nat) == r1 + 1);
        let pk = spec_pow8(k);
        let pr1 = spec_pow8(r1);
        assert(256 * (pk * 256 * pr1) == pk * 256 * (256 * pr1)) by (nonlinear_arith);
    }
}

proof fn lemma_le_bytes_extract_byte(b: Seq<u8>, n: nat, k: nat)
    requires
        k < n <= b.len(),
    ensures
        ((spec_le_bytes_prefix(b, n) / spec_pow8(k)) % 256) as u8 == b[k as int],
    decreases n - k,
{
    lemma_pow8_pos_and_prefix_bound(b, k);
    let pk = spec_pow8(k);
    if n == k + 1 {
        let lo = spec_le_bytes_prefix(b, k);
        let d = b[k as int] as nat;
        assert((lo + d * pk) / pk == d) by (nonlinear_arith)
            requires
                0 <= lo < pk,
                pk > 0,
                d >= 0,
        ;
        vstd::arithmetic::div_mod::lemma_small_mod(d, 256);
    } else {
        let m = (n - 1) as nat;
        lemma_le_bytes_extract_byte(b, m, k);
        lemma_pow8_split(k, m);
        let prev = spec_le_bytes_prefix(b, m);
        let dm = b[m as int] as nat;
        let r = spec_pow8((m - k - 1) as nat);
        let q: nat = dm * 256 * r;
        assert(dm * spec_pow8(m) == q * pk) by (nonlinear_arith)
            requires
                spec_pow8(m) == pk * 256 * r,
                q == dm * 256 * r,
        ;
        assert((prev + q * pk) / pk == prev / pk + q) by (nonlinear_arith)
            requires
                prev >= 0,
                q >= 0,
                pk > 0,
        ;
        assert(q == (dm * r) * 256) by (nonlinear_arith)
            requires
                q == dm * 256 * r,
        ;
        let qp: nat = prev / pk;
        assert((qp + q) as int == ((dm * r) as int) * 256 + (qp as int));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            (dm * r) as int,
            qp as int,
            256,
        );
    }
}

proof fn lemma_le_bytes_all_zero_prefix(b: Seq<u8>, n: nat)
    requires
        n <= b.len(),
        forall|k: int| 0 <= k < (n as int) ==> b[k] == 0u8,
    ensures
        spec_le_bytes_prefix(b, n) == 0,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_le_bytes_all_zero_prefix(b, m);
        assert(b[m as int] == 0u8);
        assert(0nat * spec_pow8(m) == 0);
    }
}

pub proof fn lemma_le32_unique_and_zero(b: &[u8; 32], v: nat)
    requires
        spec_le32_val(b) == v,
    ensures
        b@ == spec_le_u256_to_bytes(v),
        (forall|k: int| 0 <= k < 32 ==> b@[k] == 0u8) <==> (v == 0),
{
    assert forall|i: int| 0 <= i < 32 implies b@[i] == spec_le_u256_to_bytes(v)[i] by {
        lemma_le_bytes_extract_byte(b@, 32, i as nat);
    }
    assert(b@ =~= spec_le_u256_to_bytes(v));
    if forall|k: int| 0 <= k < 32 ==> b@[k] == 0u8 {
        lemma_le_bytes_all_zero_prefix(b@, 32);
    }
    if v == 0 {
        assert forall|k: int| 0 <= k < 32 implies b@[k] == 0u8 by {
            lemma_pow8_pos_and_prefix_bound(b@, k as nat);
            let pk = spec_pow8(k as nat);
            assert(0nat / pk == 0) by (nonlinear_arith)
                requires
                    pk > 0,
            ;
            assert(b@[k] == spec_le_u256_to_bytes(0)[k]);
        }
    }
}

pub open spec fn spec_tls13_early_secret_no_psk() -> Seq<u8> {
    spec_hkdf_extract(Seq::new(32, |_i: int| 0u8), Seq::new(32, |_i: int| 0u8))
}

pub open spec fn spec_tls13_handshake_secret(ecdhe_shared: Seq<u8>) -> Seq<u8> {
    spec_hkdf_extract(
        spec_derive_secret(
            spec_tls13_early_secret_no_psk(),
            seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64], // "derived"
            spec_sha256(Seq::empty()),
        ),
        ecdhe_shared,
    )
}

pub open spec fn spec_tls13_c_hs_traffic(hs_secret: Seq<u8>, th_hello: Seq<u8>) -> Seq<u8> {
    spec_derive_secret(
        hs_secret,
        seq![0x63u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63], // "c hs traffic"
        th_hello,
    )
}

pub open spec fn spec_tls13_s_hs_traffic(hs_secret: Seq<u8>, th_hello: Seq<u8>) -> Seq<u8> {
    spec_derive_secret(
        hs_secret,
        seq![0x73u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63], // "s hs traffic"
        th_hello,
    )
}

pub open spec fn spec_tls13_master_secret(hs_secret: Seq<u8>) -> Seq<u8> {
    spec_hkdf_extract(
        spec_derive_secret(
            hs_secret,
            seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64], // "derived"
            spec_sha256(Seq::empty()),
        ),
        Seq::new(32, |_i: int| 0u8),
    )
}

pub open spec fn spec_tls13_c_ap_traffic(master_secret: Seq<u8>, th_after_s_fin: Seq<u8>) -> Seq<u8> {
    spec_derive_secret(
        master_secret,
        seq![0x63u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63], // "c ap traffic"
        th_after_s_fin,
    )
}

pub open spec fn spec_tls13_s_ap_traffic(master_secret: Seq<u8>, th_after_s_fin: Seq<u8>) -> Seq<u8> {
    spec_derive_secret(
        master_secret,
        seq![0x73u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63], // "s ap traffic"
        th_after_s_fin,
    )
}

/// Derive the TLS 1.3 client handshake traffic keys from `ClientHello` and `ServerHello`.
pub fn derive_client_handshake_keys(
    client_hello_hs: &[u8],
    server_hello_hs: &[u8],
    sh: &ServerHelloParsed,
    client_x25519_priv: &[u8; 32],
) -> (hs: ClientHandshakeKeys)
    ensures
        hs.cipher_suite == sh.cipher_suite,
        hs.valid_shared_secret
            <==> (spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@) != 0),
        ({
            let shared_bytes = spec_le_u256_to_bytes(
                spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@),
            );
            let th_hello = spec_sha256(client_hello_hs@ + server_hello_hs@);
            &&& hs.handshake_secret@ == spec_tls13_handshake_secret(shared_bytes)
            &&& hs.c_hs_traffic@ == spec_tls13_c_hs_traffic(hs.handshake_secret@, th_hello)
            &&& hs.s_hs_traffic@ == spec_tls13_s_hs_traffic(hs.handshake_secret@, th_hello)
            &&& hs.c_hs_keys.cipher_suite == sh.cipher_suite
            &&& hs.c_hs_keys.key@ == spec_derive_traffic_key_bytes(sh.cipher_suite, hs.c_hs_traffic@)
            &&& hs.c_hs_keys.iv@ == spec_derive_traffic_iv(hs.c_hs_traffic@)
            &&& hs.s_hs_keys.cipher_suite == sh.cipher_suite
            &&& hs.s_hs_keys.key@ == spec_derive_traffic_key_bytes(sh.cipher_suite, hs.s_hs_traffic@)
            &&& hs.s_hs_keys.iv@ == spec_derive_traffic_iv(hs.s_hs_traffic@)
        }),
{
    let mut shared_secret = x25519(client_x25519_priv, &sh.server_x25519_pub);
    let valid_shared_secret = !ct_is_zero_32(&shared_secret);
    proof {
        lemma_le32_unique_and_zero(
            &shared_secret,
            spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@),
        );
    }
    let mut transcript = Sha256::new();
    transcript.update(client_hello_hs);
    transcript.update(server_hello_hs);
    let th_ch_sh = transcript.finalize();

    let zero_32 = [0u8; 32];
    let empty_bytes: [u8; 0] = [];
    let mut early_secret = hkdf_extract(&zero_32, &zero_32);
    let empty_hash = sha256(&empty_bytes);
    let label_derived: [u8; 7] = [0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]; // "derived"
    proof {
        assert(zero_32@ =~= Seq::new(32, |_i: int| 0u8));
        assert(empty_bytes@ =~= Seq::<u8>::empty());
        assert(label_derived@ =~= seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]);
    }
    let mut derived_0 = derive_secret(&early_secret, &label_derived, &empty_hash);
    let handshake_secret = hkdf_extract(&derived_0, &shared_secret);
    zeroize_32(&mut shared_secret);
    zeroize_32(&mut early_secret);
    zeroize_32(&mut derived_0);

    let label_c_hs: [u8; 12] = [0x63, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    let label_s_hs: [u8; 12] = [0x73, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    proof {
        assert(label_c_hs@ =~= seq![0x63u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
        assert(label_s_hs@ =~= seq![0x73u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
    }
    let c_hs_traffic = derive_secret(&handshake_secret, &label_c_hs, &th_ch_sh);
    let s_hs_traffic = derive_secret(&handshake_secret, &label_s_hs, &th_ch_sh);
    let c_hs_keys = derive_traffic_keys(sh.cipher_suite, &c_hs_traffic);
    let s_hs_keys = derive_traffic_keys(sh.cipher_suite, &s_hs_traffic);

    ClientHandshakeKeys {
        cipher_suite: sh.cipher_suite,
        valid_shared_secret,
        handshake_secret,
        c_hs_traffic,
        s_hs_traffic,
        c_hs_keys,
        s_hs_keys,
    }
}

/// Derive the TLS 1.3 client handshake traffic keys for hybrid `X25519MLKEM768`,
/// using `ikm = mlkem_ss(32) || x25519_ss(32)` (ML-KEM first per draft-ietf-tls-ecdhe-mlkem).
pub fn derive_client_handshake_keys_hybrid(
    client_hello_hs: &[u8],
    server_hello_hs: &[u8],
    sh: &ServerHelloParsed,
    client_x25519_priv: &[u8; 32],
    mlkem_ss: &[u8; 32],
) -> (hs: ClientHandshakeKeys)
    ensures
        hs.cipher_suite == sh.cipher_suite,
        hs.valid_shared_secret
            <==> (spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@) != 0),
        ({
            let shared_bytes = mlkem_ss@ + spec_le_u256_to_bytes(
                spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@),
            );
            let th_hello = spec_sha256(client_hello_hs@ + server_hello_hs@);
            &&& hs.handshake_secret@ == spec_tls13_handshake_secret(shared_bytes)
            &&& hs.c_hs_traffic@ == spec_tls13_c_hs_traffic(hs.handshake_secret@, th_hello)
            &&& hs.s_hs_traffic@ == spec_tls13_s_hs_traffic(hs.handshake_secret@, th_hello)
            &&& hs.c_hs_keys.cipher_suite == sh.cipher_suite
            &&& hs.c_hs_keys.key@ == spec_derive_traffic_key_bytes(sh.cipher_suite, hs.c_hs_traffic@)
            &&& hs.c_hs_keys.iv@ == spec_derive_traffic_iv(hs.c_hs_traffic@)
            &&& hs.s_hs_keys.cipher_suite == sh.cipher_suite
            &&& hs.s_hs_keys.key@ == spec_derive_traffic_key_bytes(sh.cipher_suite, hs.s_hs_traffic@)
            &&& hs.s_hs_keys.iv@ == spec_derive_traffic_iv(hs.s_hs_traffic@)
        }),
{
    let mut x25519_ss = x25519(client_x25519_priv, &sh.server_x25519_pub);
    let valid_shared_secret = !ct_is_zero_32(&x25519_ss);
    proof {
        lemma_le32_unique_and_zero(
            &x25519_ss,
            spec_rfc7748_x25519(client_x25519_priv@, sh.server_x25519_pub@),
        );
    }
    let mut ikm = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < (i as int) ==> ikm@[k] == #[trigger] mlkem_ss@[k],
        decreases 32 - i,
    {
        ikm[i] = mlkem_ss[i];
        i += 1;
    }
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
            forall|k: int| 0 <= k < 32 ==> ikm@[k] == #[trigger] mlkem_ss@[k],
            forall|k: int| 0 <= k < (j as int) ==> ikm@[32 + k] == #[trigger] x25519_ss@[k],
        decreases 32 - j,
    {
        ikm[32 + j] = x25519_ss[j];
        j += 1;
    }
    proof {
        assert(ikm@ =~= mlkem_ss@ + x25519_ss@);
    }
    let mut transcript = Sha256::new();
    transcript.update(client_hello_hs);
    transcript.update(server_hello_hs);
    let th_ch_sh = transcript.finalize();

    let zero_32 = [0u8; 32];
    let empty_bytes: [u8; 0] = [];
    let mut early_secret = hkdf_extract(&zero_32, &zero_32);
    let empty_hash = sha256(&empty_bytes);
    let label_derived: [u8; 7] = [0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64];
    proof {
        assert(zero_32@ =~= Seq::new(32, |_i: int| 0u8));
        assert(empty_bytes@ =~= Seq::<u8>::empty());
        assert(label_derived@ =~= seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]);
    }
    let mut derived_0 = derive_secret(&early_secret, &label_derived, &empty_hash);
    let handshake_secret = hkdf_extract(&derived_0, &ikm);
    zeroize_32(&mut x25519_ss);
    zeroize_64(&mut ikm);
    zeroize_32(&mut early_secret);
    zeroize_32(&mut derived_0);

    let label_c_hs: [u8; 12] = [0x63, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    let label_s_hs: [u8; 12] = [0x73, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    proof {
        assert(label_c_hs@ =~= seq![0x63u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
        assert(label_s_hs@ =~= seq![0x73u8, 0x20, 0x68, 0x73, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
    }
    let c_hs_traffic = derive_secret(&handshake_secret, &label_c_hs, &th_ch_sh);
    let s_hs_traffic = derive_secret(&handshake_secret, &label_s_hs, &th_ch_sh);
    let c_hs_keys = derive_traffic_keys(sh.cipher_suite, &c_hs_traffic);
    let s_hs_keys = derive_traffic_keys(sh.cipher_suite, &s_hs_traffic);

    ClientHandshakeKeys {
        cipher_suite: sh.cipher_suite,
        valid_shared_secret,
        handshake_secret,
        c_hs_traffic,
        s_hs_traffic,
        c_hs_keys,
        s_hs_keys,
    }
}

/// Verify the server's `Finished` verify_data (`server_verify_data`) against the transcript hash
/// prior to server `Finished` (`th_before_s_fin`), and if valid, derive `(c_ap_keys, s_ap_keys)`
/// and write the encrypted client `Finished` record into `out_client_finished_rec[..58]`.
pub fn verify_server_finished_and_derive_app_keys(
    hs: &ClientHandshakeKeys,
    th_before_s_fin: &[u8; 32],
    server_verify_data: &[u8; 32],
    th_after_s_fin: &[u8; 32],
    out_client_finished_rec: &mut [u8; 64],
) -> (res: Option<( usize, TrafficKeys, TrafficKeys )>)
    ensures
        final(out_client_finished_rec)@.len() == old(out_client_finished_rec)@.len(),
        res.is_some()
            <==> (hs.valid_shared_secret
                && server_verify_data@
                    == spec_tls13_finished_verify_data(hs.s_hs_traffic@, th_before_s_fin@)),
        res matches Some((n, c_ap_keys, s_ap_keys)) ==> ({
            let ms = spec_tls13_master_secret(hs.handshake_secret@);
            let c_ap = spec_tls13_c_ap_traffic(ms, th_after_s_fin@);
            let s_ap = spec_tls13_s_ap_traffic(ms, th_after_s_fin@);
            &&& n == 58
            &&& n <= final(out_client_finished_rec)@.len()
            &&& c_ap_keys.cipher_suite == hs.cipher_suite
            &&& c_ap_keys.key@ == spec_derive_traffic_key_bytes(hs.cipher_suite, c_ap)
            &&& c_ap_keys.iv@ == spec_derive_traffic_iv(c_ap)
            &&& s_ap_keys.cipher_suite == hs.cipher_suite
            &&& s_ap_keys.key@ == spec_derive_traffic_key_bytes(hs.cipher_suite, s_ap)
            &&& s_ap_keys.iv@ == spec_derive_traffic_iv(s_ap)
        }),
{
    if !hs.valid_shared_secret {
        return None;
    }
    let empty_bytes: [u8; 0] = [];
    let label_finished: [u8; 8] = [0x66, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64];
    proof {
        assert(empty_bytes@ =~= Seq::<u8>::empty());
        assert(label_finished@ =~= seq![0x66u8, 0x69, 0x6e, 0x69, 0x73, 0x68, 0x65, 0x64]);
    }
    let mut s_fin_key = [0u8; 32];
    hkdf_expand_label(&hs.s_hs_traffic, &label_finished, &empty_bytes, &mut s_fin_key);
    let expected_s_vd = hmac_sha256(&s_fin_key, th_before_s_fin);
    zeroize_32(&mut s_fin_key);
    if !ct_eq_32(&expected_s_vd, server_verify_data) {
        return None;
    }

    let zero_32 = [0u8; 32];
    let empty_hash = sha256(&empty_bytes);
    let label_derived: [u8; 7] = [0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64];
    proof {
        assert(zero_32@ =~= Seq::new(32, |_i: int| 0u8));
        assert(label_derived@ =~= seq![0x64u8, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64]);
    }
    let mut derived_1 = derive_secret(&hs.handshake_secret, &label_derived, &empty_hash);
    let mut master_secret = hkdf_extract(&derived_1, &zero_32);

    let label_c_ap: [u8; 12] = [0x63, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    let label_s_ap: [u8; 12] = [0x73, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63];
    proof {
        assert(label_c_ap@ =~= seq![0x63u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
        assert(label_s_ap@ =~= seq![0x73u8, 0x20, 0x61, 0x70, 0x20, 0x74, 0x72, 0x61, 0x66, 0x66, 0x69, 0x63]);
    }
    let mut c_ap_traffic = derive_secret(&master_secret, &label_c_ap, th_after_s_fin);
    let mut s_ap_traffic = derive_secret(&master_secret, &label_s_ap, th_after_s_fin);
    let c_ap_keys = derive_traffic_keys(hs.cipher_suite, &c_ap_traffic);
    let s_ap_keys = derive_traffic_keys(hs.cipher_suite, &s_ap_traffic);

    let mut c_fin_key = [0u8; 32];
    hkdf_expand_label(&hs.c_hs_traffic, &label_finished, &empty_bytes, &mut c_fin_key);
    let mut c_vd = hmac_sha256(&c_fin_key, th_after_s_fin);
    zeroize_32(&mut derived_1);
    zeroize_32(&mut master_secret);
    zeroize_32(&mut c_ap_traffic);
    zeroize_32(&mut s_ap_traffic);
    zeroize_32(&mut c_fin_key);

    let mut c_fin_hs = [0u8; 36];
    c_fin_hs[0] = TLS_HS_FINISHED;
    c_fin_hs[1] = 0x00;
    c_fin_hs[2] = 0x00;
    c_fin_hs[3] = 32;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        c_fin_hs[4 + i] = c_vd[i];
        i += 1;
    }
    zeroize_32(&mut c_vd);
    let rec_len = encrypt_tls13_record(
        &hs.c_hs_keys,
        0,
        TLS_CONTENT_HANDSHAKE,
        &c_fin_hs,
        out_client_finished_rec,
    );
    zeroize_slice(&mut c_fin_hs);
    Some((rec_len, c_ap_keys, s_ap_keys))
}

// ===========================================================================
// TLS 1.3 Server Handshake Flight Parser & Authenticator (EE -> Cert -> CV -> Fin)
// ===========================================================================

pub const HS_FLIGHT_ERR_UNEXPECTED_MSG: u8 = 4;
pub const HS_FLIGHT_ERR_STREAM_OVERFLOW: u8 = 5;
pub const HS_FLIGHT_ERR_MSG_TOO_LARGE: u8 = 6;
pub const HS_FLIGHT_ERR_BAD_CERT: u8 = 7;
pub const HS_FLIGHT_ERR_MISSING_CERT: u8 = 8;
pub const HS_FLIGHT_ERR_SHORT_CERT: u8 = 9;
pub const HS_FLIGHT_ERR_SHORT_CV: u8 = 10;
pub const HS_FLIGHT_ERR_X509_OR_CV: u8 = 12;
pub const HS_FLIGHT_ERR_BAD_FINISHED: u8 = 13;
pub const HS_FLIGHT_ERR_FINISHED_MAC: u8 = 14;
pub const HS_FLIGHT_ERR_BAD_EE: u8 = 15;

pub open spec fn spec_tls_u16_be(buf: Seq<u8>, off: int) -> u16 {
    ((buf[off] as u16) << 8u16) | (buf[off + 1] as u16)
}

pub open spec fn spec_tls_u24_be(buf: Seq<u8>, off: int) -> int {
    (buf[off] as int) * 65536 + (buf[off + 1] as int) * 256 + (buf[off + 2] as int)
}

/// RFC 8446 §4.2 / §4.3.1 extension-list framing & uniqueness check (`<= 64` extensions).
pub open spec fn spec_tls_extensions_valid_from(
    body: Seq<u8>,
    pos: int,
    seen: Seq<u16>,
) -> bool
    decreases (if pos <= body.len() { body.len() - pos } else { 0 }),
{
    if pos == body.len() {
        true
    } else if pos < 0 || pos + 4 > body.len() || seen.len() >= 64 {
        false
    } else {
        let ext_type = spec_tls_u16_be(body, pos);
        let ext_len = spec_tls_u16_be(body, pos + 2) as int;
        let next = pos + 4 + ext_len;
        next <= body.len()
            && !seen.contains(ext_type)
            && spec_tls_extensions_valid_from(body, next, seen.push(ext_type))
    }
}

/// RFC 8446 §4.3.1 `EncryptedExtensions` body validity: `opaque extensions<0..2^16-1>`
/// with well-formed, duplicate-free TLV entries and zero trailing bytes.
pub open spec fn spec_encrypted_extensions_valid(body: Seq<u8>) -> bool {
    body.len() >= 2
        && 2 + (spec_tls_u16_be(body, 0) as int) == body.len()
        && spec_tls_extensions_valid_from(body, 2, Seq::empty())
}

/// Validate an RFC 8446 §4.3.1 `EncryptedExtensions` message body (excluding the 4-byte handshake header).
#[inline(never)]
pub fn validate_encrypted_extensions_body(body: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_encrypted_extensions_valid(body@),
{
    if body.len() < 2 {
        return false;
    }
    let exts_len = read_u16_be(body, 0) as usize;
    if 2 + exts_len != body.len() {
        return false;
    }
    let end = body.len();
    let mut pos: usize = 2;
    let mut seen_exts = [0u16; 64];
    let mut seen_cnt: usize = 0;
    let ghost mut seen_seq: Seq<u16> = Seq::empty();

    while pos < end
        invariant
            2 <= pos <= end,
            end == body@.len(),
            2 + (spec_tls_u16_be(body@, 0) as int) == body@.len(),
            seen_cnt <= 64,
            seen_seq.len() == seen_cnt,
            forall|k: int| 0 <= k < seen_cnt ==> #[trigger] seen_seq[k] == seen_exts@[k],
            spec_encrypted_extensions_valid(body@)
                <==> spec_tls_extensions_valid_from(body@, pos as int, seen_seq),
        decreases end - pos,
    {
        if end - pos < 4 || seen_cnt >= 64 {
            return false;
        }
        let ext_type = read_u16_be(body, pos);
        let ext_len = read_u16_be(body, pos + 2) as usize;
        if ext_len > end - pos - 4 {
            return false;
        }
        let mut d: usize = 0;
        while d < seen_cnt
            invariant
                0 <= d <= seen_cnt,
                seen_cnt < 64,
                2 <= pos && pos + 4 <= end && end == body@.len(),
                ext_type == spec_tls_u16_be(body@, pos as int),
                ext_len as int == spec_tls_u16_be(body@, pos as int + 2) as int,
                pos + 4 + ext_len <= end,
                seen_seq.len() == seen_cnt,
                spec_encrypted_extensions_valid(body@)
                    <==> spec_tls_extensions_valid_from(body@, pos as int, seen_seq),
                forall|k: int| 0 <= k < seen_cnt ==> #[trigger] seen_seq[k] == seen_exts@[k],
                forall|k: int| 0 <= k < d ==> #[trigger] seen_seq[k] != ext_type,
            decreases seen_cnt - d,
        {
            if seen_exts[d] == ext_type {
                proof {
                    assert(seen_seq[d as int] == ext_type);
                    assert(seen_seq.contains(ext_type));
                    assert(!spec_tls_extensions_valid_from(body@, pos as int, seen_seq));
                }
                return false;
            }
            d += 1;
        }
        proof {
            assert(!seen_seq.contains(ext_type));
        }
        seen_exts[seen_cnt] = ext_type;
        seen_cnt += 1;
        proof {
            seen_seq = seen_seq.push(ext_type);
            assert forall|k: int| 0 <= k < seen_cnt implies #[trigger] seen_seq[k] == seen_exts@[k] by {
                if k < seen_cnt - 1 {
                    assert(seen_seq[k] == seen_exts@[k]);
                }
            }
        }
        pos = pos + 4 + ext_len;
    }
    true
}

/// Exact RFC 8446 §2/§4.3/§4.4 framing predicate for a server handshake flight split
/// `(ee_end, cert_end, cv_end)` over `hs_stream` (`EncryptedExtensions || Certificate ||
/// CertificateVerify || Finished`).
pub open spec fn spec_tls13_server_flight_framing_split(
    hs_stream: Seq<u8>,
    ee_end: int,
    cert_end: int,
    cv_end: int,
) -> bool {
    &&& 4 <= ee_end
    &&& ee_end + 8 <= cert_end
    &&& cert_end + 8 <= cv_end
    &&& cv_end + 36 == hs_stream.len()
    &&& hs_stream.len() <= 12288
    // Message 1: EncryptedExtensions (type 8)
    &&& hs_stream[0] == TLS_HS_ENCRYPTED_EXTENSIONS
    &&& spec_tls_u24_be(hs_stream, 1) == ee_end - 4
    &&& spec_encrypted_extensions_valid(hs_stream.subrange(4, ee_end))
    // Message 2: Certificate (type 11) with empty certificate_request_context (RFC 8446 §4.4.2)
    &&& hs_stream[ee_end] == TLS_HS_CERTIFICATE
    &&& spec_tls_u24_be(hs_stream, ee_end + 1) == cert_end - (ee_end + 4)
    &&& hs_stream[ee_end + 4] == 0u8
    // Message 3: CertificateVerify (type 15)
    &&& hs_stream[cert_end] == TLS_HS_CERTIFICATE_VERIFY
    &&& spec_tls_u24_be(hs_stream, cert_end + 1) == cv_end - (cert_end + 4)
    &&& cv_end - (cert_end + 4) <= 1024
    // Message 4: Finished (type 20), exact 32-byte verify_data, zero trailing bytes
    &&& hs_stream[cv_end] == TLS_HS_FINISHED
    &&& spec_tls_u24_be(hs_stream, cv_end + 1) == 32
}

/// Complete RFC 8446 §2/§4.3/§4.4 server flight framing & authentication predicate over a
/// specific split `(ee_end, cert_end, cv_end)` of `hs_stream` (`EncryptedExtensions ||
/// Certificate || CertificateVerify || Finished`).
pub open spec fn spec_tls13_server_flight_split_valid(
    ch_hs: Seq<u8>,
    sh_hs: Seq<u8>,
    hs_stream: Seq<u8>,
    hs_keys: ClientHandshakeKeys,
    expected_host: Seq<u8>,
    now_unix: u64,
    allow_p256: bool,
    ee_end: int,
    cert_end: int,
    cv_end: int,
) -> bool {
    &&& spec_tls13_server_flight_framing_split(hs_stream, ee_end, cert_end, cv_end)
    // X.509v3 chain + hostname + validity + CertificateVerify signature over exact transcript
    &&& spec_tls13_cert_chain_and_cv_sound_policy(
        hs_stream.subrange(ee_end + 4, cert_end),
        hs_stream.subrange(cert_end + 4, cv_end),
        spec_sha256(ch_hs + sh_hs + hs_stream.subrange(0, cert_end)),
        expected_host,
        now_unix,
        allow_p256,
    )
    // Server Finished HMAC verified over exact transcript prior to Finished
    &&& hs_keys.valid_shared_secret
    &&& hs_stream.subrange(cv_end + 4, cv_end + 36)
        == spec_tls13_finished_verify_data(
            hs_keys.s_hs_traffic@,
            spec_sha256(ch_hs + sh_hs + hs_stream.subrange(0, cv_end)),
        )
}

/// Existential form of `spec_tls13_server_flight_split_valid`.
pub open spec fn spec_tls13_server_flight_auth(
    ch_hs: Seq<u8>,
    sh_hs: Seq<u8>,
    hs_stream: Seq<u8>,
    hs_keys: ClientHandshakeKeys,
    expected_host: Seq<u8>,
    now_unix: u64,
    allow_p256: bool,
) -> bool {
    exists|ee_end: int, cert_end: int, cv_end: int|
        #[trigger] spec_tls13_server_flight_split_valid(
            ch_hs,
            sh_hs,
            hs_stream,
            hs_keys,
            expected_host,
            now_unix,
            allow_p256,
            ee_end,
            cert_end,
            cv_end,
        )
}

/// Check an incremental reassembled server handshake stream prefix against strict
/// `EncryptedExtensions -> Certificate -> CertificateVerify -> Finished` ordering and framing.
///
/// - Returns `Err(code)` immediately on unexpected message type/order, duplicate messages,
///   malformed `EncryptedExtensions` TLVs, non-empty `certificate_request_context`, oversized
///   messages exceeding the 12,288-byte stream buffer, invalid `Finished` length (`!= 32`), or
///   trailing bytes after `Finished`.
/// - Returns `Ok(false)` if the prefix is valid so far and awaits more TLS record bytes (proved
///   for every strict prefix `0 <= k < full.len()` of any valid framed flight).
/// - Returns `Ok(true)` iff `hs_stream` is a complete 4-message server flight with zero trailing bytes.
#[inline(never)]
#[verifier::rlimit(20)]
pub fn server_flight_has_complete_finished(hs_stream: &[u8]) -> (res: Result<bool, u8>)
    ensures
        res matches Ok(true) <==> (exists|ee_end: int, cert_end: int, cv_end: int|
            #[trigger] spec_tls13_server_flight_framing_split(
                hs_stream@,
                ee_end,
                cert_end,
                cv_end,
            )),
        forall|full: Seq<u8>, ee_end: int, cert_end: int, cv_end: int|
            #[trigger] spec_tls13_server_flight_framing_split(full, ee_end, cert_end, cv_end)
                && hs_stream@.len() < full.len()
                && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                ==> res == Ok::<bool, u8>(false),
{
    let total = hs_stream.len();
    if total > 12288 {
        return Err(HS_FLIGHT_ERR_STREAM_OVERFLOW);
    }
    let mut off: usize = 0;
    let mut stage: u8 = 0;
    let ghost mut g_ee_end: int = 0;
    let ghost mut g_cert_end: int = 0;
    let ghost mut g_cv_end: int = 0;

    while total - off >= 4
        invariant
            off <= total,
            total == hs_stream@.len(),
            total <= 12288,
            stage <= 3,
            stage >= 1 ==> (
                4 <= g_ee_end
                && g_ee_end <= off as int
                && hs_stream@[0] == TLS_HS_ENCRYPTED_EXTENSIONS
                && spec_tls_u24_be(hs_stream@, 1) == g_ee_end - 4
                && spec_encrypted_extensions_valid(hs_stream@.subrange(4, g_ee_end))
            ),
            stage == 0 ==> off == 0,
            stage == 1 ==> off as int == g_ee_end,
            stage >= 2 ==> (
                g_ee_end + 8 <= g_cert_end
                && g_cert_end <= off as int
                && hs_stream@[g_ee_end] == TLS_HS_CERTIFICATE
                && spec_tls_u24_be(hs_stream@, g_ee_end + 1) == g_cert_end - (g_ee_end + 4)
                && hs_stream@[g_ee_end + 4] == 0u8
            ),
            stage == 2 ==> off as int == g_cert_end,
            stage == 3 ==> (
                g_cert_end + 8 <= g_cv_end
                && g_cv_end == off as int
                && hs_stream@[g_cert_end] == TLS_HS_CERTIFICATE_VERIFY
                && spec_tls_u24_be(hs_stream@, g_cert_end + 1) == g_cv_end - (g_cert_end + 4)
                && g_cv_end - (g_cert_end + 4) <= 1024
            ),
            forall|full: Seq<u8>, ee_end: int, cert_end: int, cv_end: int|
                #[trigger] spec_tls13_server_flight_framing_split(full, ee_end, cert_end, cv_end)
                    && hs_stream@.len() <= full.len()
                    && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    ==> (
                        (stage == 0 ==> off as int == 0)
                        && (stage == 1 ==> off as int == ee_end)
                        && (stage == 2 ==> off as int == cert_end)
                        && (stage == 3 ==> off as int == cv_end)
                    ),
        decreases total - off,
    {
        let hs_type = hs_stream[off];
        let body_len = read_u24_be(hs_stream, off + 1);
        if body_len > 12284 {
            proof {
                assert forall|full: Seq<u8>, ee_end: int, cert_end: int, cv_end: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, ee_end, cert_end, cv_end)
                        && hs_stream@.len() <= full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies false
                by {
                    assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                }
            }
            return Err(HS_FLIGHT_ERR_MSG_TOO_LARGE);
        }
        let msg_len = 4 + body_len;
        if msg_len > 12288 - off {
            proof {
                assert forall|full: Seq<u8>, ee_end: int, cert_end: int, cv_end: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, ee_end, cert_end, cv_end)
                        && hs_stream@.len() <= full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies false
                by {
                    assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                }
            }
            return Err(HS_FLIGHT_ERR_STREAM_OVERFLOW);
        }
        if total - off < msg_len {
            proof {
                assert forall|ee_end: int, cert_end: int, cv_end: int|
                    #[trigger] spec_tls13_server_flight_framing_split(
                        hs_stream@,
                        ee_end,
                        cert_end,
                        cv_end,
                    )
                    implies false
                by {
                    assert(spec_tls_u24_be(hs_stream@, off as int + 1) == body_len as int);
                }
            }
            return Ok(false);
        }
        if stage == 0 {
            if hs_type != TLS_HS_ENCRYPTED_EXTENSIONS {
                return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
            }
            let ee_start = off + 4;
            let ee_end = off + msg_len;
            if ee_start > ee_end || ee_end > total {
                return Err(HS_FLIGHT_ERR_BAD_EE);
            }
            if !validate_encrypted_extensions_body(&hs_stream[ee_start..ee_end]) {
                proof {
                    assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                        #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                            && hs_stream@.len() <= full.len()
                            && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                        implies false
                    by {
                        assert(spec_tls_u24_be(full, 1) == body_len as int);
                        assert(f_ee == ee_end as int);
                        assert(hs_stream@.subrange(ee_start as int, ee_end as int)
                            =~= full.subrange(4, f_ee));
                    }
                }
                return Err(HS_FLIGHT_ERR_BAD_EE);
            }
            proof {
                assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                        && hs_stream@.len() <= full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies (off + msg_len) as int == f_ee
                by {
                    assert(spec_tls_u24_be(full, 1) == body_len as int);
                }
                g_ee_end = (off + msg_len) as int;
            }
            off = off + msg_len;
            stage = 1;
        } else if stage == 1 {
            if hs_type != TLS_HS_CERTIFICATE {
                return Err(HS_FLIGHT_ERR_MISSING_CERT);
            }
            if body_len < 4 {
                proof {
                    assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                        #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                            && hs_stream@.len() <= full.len()
                            && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                        implies false
                    by {
                        assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                    }
                }
                return Err(HS_FLIGHT_ERR_SHORT_CERT);
            }
            if hs_stream[off + 4] != 0 {
                return Err(HS_FLIGHT_ERR_BAD_CERT);
            }
            proof {
                assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                        && hs_stream@.len() <= full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies (off + msg_len) as int == f_cert
                by {
                    assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                }
                g_cert_end = (off + msg_len) as int;
            }
            off = off + msg_len;
            stage = 2;
        } else if stage == 2 {
            if hs_type != TLS_HS_CERTIFICATE_VERIFY {
                return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
            }
            if body_len < 4 {
                proof {
                    assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                        #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                            && hs_stream@.len() <= full.len()
                            && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                        implies false
                    by {
                        assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                    }
                }
                return Err(HS_FLIGHT_ERR_SHORT_CV);
            }
            if body_len > 1024 {
                proof {
                    assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                        #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                            && hs_stream@.len() <= full.len()
                            && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                        implies false
                    by {
                        assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                    }
                }
                return Err(HS_FLIGHT_ERR_MSG_TOO_LARGE);
            }
            proof {
                assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                        && hs_stream@.len() <= full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies (off + msg_len) as int == f_cv
                by {
                    assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                }
                g_cv_end = (off + msg_len) as int;
            }
            off = off + msg_len;
            stage = 3;
        } else {
            if hs_type != TLS_HS_FINISHED || body_len != 32 || off + 36 != total {
                proof {
                    assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                        #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                            && hs_stream@.len() <= full.len()
                            && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                        implies false
                    by {
                        assert(spec_tls_u24_be(full, off as int + 1) == body_len as int);
                    }
                }
                return Err(HS_FLIGHT_ERR_BAD_FINISHED);
            }
            proof {
                assert(spec_tls13_server_flight_framing_split(
                    hs_stream@,
                    g_ee_end,
                    g_cert_end,
                    g_cv_end,
                ));
                assert forall|full: Seq<u8>, f_ee: int, f_cert: int, f_cv: int|
                    #[trigger] spec_tls13_server_flight_framing_split(full, f_ee, f_cert, f_cv)
                        && hs_stream@.len() < full.len()
                        && hs_stream@ == full.subrange(0, hs_stream@.len() as int)
                    implies false
                by {
                    assert(f_cv + 36 == full.len());
                }
            }
            return Ok(true);
        }
    }
    proof {
        assert forall|ee_end: int, cert_end: int, cv_end: int|
            #[trigger] spec_tls13_server_flight_framing_split(hs_stream@, ee_end, cert_end, cv_end)
            implies false
        by {
            if stage == 0 {
                assert(4 <= ee_end && cv_end + 36 == hs_stream@.len());
            } else if stage == 1 {
                assert(ee_end + 8 <= cert_end && cv_end + 36 == hs_stream@.len());
            } else if stage == 2 {
                assert(cert_end + 8 <= cv_end && cv_end + 36 == hs_stream@.len());
            } else {
                assert(cv_end + 36 == hs_stream@.len());
            }
        }
    }
    Ok(false)
}

#[inline(never)]
fn read_u24_opt(buf: &[u8], off: usize) -> (res: Option<usize>)
    ensures
        res matches Some(v) ==> (
            off + 3 <= buf@.len()
                && v <= 0xff_ffff
                && v == spec_tls_u24_be(buf@, off as int)
        ),
        res is None ==> off + 3 > buf@.len(),
{
    let n = buf.len();
    if off > n || n - off < 3 {
        return None;
    }
    let b0 = buf[off] as usize;
    let b1 = buf[off + 1] as usize;
    let b2 = buf[off + 2] as usize;
    assert(((b0 << 16) | (b1 << 8) | b2) <= 0xff_ffffusize
        && ((b0 << 16) | (b1 << 8) | b2) == add(add(mul(b0, 65536usize), mul(b1, 256usize)), b2))
        by (bit_vector)
        requires
            b0 <= 255usize,
            b1 <= 255usize,
            b2 <= 255usize,
    ;
    Some((b0 << 16) | (b1 << 8) | b2)
}

#[inline(never)]
fn parse_server_flight_bounds(hs_stream: &[u8]) -> (res: Result<(usize, usize, usize), u8>)
    ensures
        res matches Ok((ee_end, cert_end, cv_end)) ==> (
            spec_tls13_server_flight_framing_split(
                hs_stream@,
                ee_end as int,
                cert_end as int,
                cv_end as int,
            )
            && 4 <= ee_end
            && ee_end + 8 <= cert_end
            && cert_end + 8 <= cv_end
            && cv_end + 36 == hs_stream@.len()
            && hs_stream@.len() <= 12288
        ),
{
    let total = hs_stream.len();
    if total > 12288 {
        return Err(HS_FLIGHT_ERR_STREAM_OVERFLOW);
    }
    if total < 4 {
        return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
    }
    if hs_stream[0] != TLS_HS_ENCRYPTED_EXTENSIONS {
        return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
    }
    let ee_body_len = match read_u24_opt(hs_stream, 1) {
        Some(v) => v,
        None => return Err(HS_FLIGHT_ERR_BAD_EE),
    };
    if ee_body_len > total - 4 {
        return Err(HS_FLIGHT_ERR_BAD_EE);
    }
    let ee_end = 4 + ee_body_len;
    if !validate_encrypted_extensions_body(&hs_stream[4..ee_end]) {
        return Err(HS_FLIGHT_ERR_BAD_EE);
    }

    if total - ee_end < 4 {
        return Err(HS_FLIGHT_ERR_MISSING_CERT);
    }
    if hs_stream[ee_end] != TLS_HS_CERTIFICATE {
        return Err(HS_FLIGHT_ERR_MISSING_CERT);
    }
    let cert_body_len = match read_u24_opt(hs_stream, ee_end + 1) {
        Some(v) => v,
        None => return Err(HS_FLIGHT_ERR_BAD_CERT),
    };
    if cert_body_len < 4 {
        return Err(HS_FLIGHT_ERR_SHORT_CERT);
    }
    if cert_body_len > total - ee_end - 4 {
        return Err(HS_FLIGHT_ERR_BAD_CERT);
    }
    let cert_end = ee_end + 4 + cert_body_len;
    if hs_stream[ee_end + 4] != 0 {
        return Err(HS_FLIGHT_ERR_BAD_CERT);
    }

    if total - cert_end < 4 {
        return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
    }
    if hs_stream[cert_end] != TLS_HS_CERTIFICATE_VERIFY {
        return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
    }
    let cv_body_len = match read_u24_opt(hs_stream, cert_end + 1) {
        Some(v) => v,
        None => return Err(HS_FLIGHT_ERR_MSG_TOO_LARGE),
    };
    if cv_body_len < 4 {
        return Err(HS_FLIGHT_ERR_SHORT_CV);
    }
    if cv_body_len > 1024 || cv_body_len > total - cert_end - 4 {
        return Err(HS_FLIGHT_ERR_MSG_TOO_LARGE);
    }
    let cv_end = cert_end + 4 + cv_body_len;

    if total - cv_end != 36 {
        return Err(HS_FLIGHT_ERR_BAD_FINISHED);
    }
    if hs_stream[cv_end] != TLS_HS_FINISHED {
        return Err(HS_FLIGHT_ERR_BAD_FINISHED);
    }
    let fin_len = match read_u24_opt(hs_stream, cv_end + 1) {
        Some(v) => v,
        None => return Err(HS_FLIGHT_ERR_BAD_FINISHED),
    };
    if fin_len != 32 {
        return Err(HS_FLIGHT_ERR_BAD_FINISHED);
    }
    Ok((ee_end, cert_end, cv_end))
}

/// Parse, validate, and cryptographically authenticate a complete TLS 1.3 server handshake flight
/// (`EncryptedExtensions -> Certificate -> CertificateVerify -> Finished`).
///
/// On `Ok((c_fin_len, c_ap_keys, s_ap_keys))`, proves:
/// - `hs_stream` decomposes strictly into `EncryptedExtensions || Certificate ||
///   CertificateVerify || Finished` with valid extension TLVs, empty `certificate_request_context`,
///   32-byte `Finished`, and zero trailing bytes;
/// - `verify_tls13_server_cert_and_cv_policy` succeeded for `expected_host` at `now_unix` over the
///   exact transcript `SHA-256(ch_hs || sh_hs || EE || Certificate)`;
/// - `verify_server_finished_and_derive_app_keys` verified the server `Finished` HMAC over the
///   exact transcript `SHA-256(ch_hs || sh_hs || EE || Certificate || CertificateVerify)`;
/// - `c_ap_keys` and `s_ap_keys` are the exact derived application traffic keys over
///   `SHA-256(ch_hs || sh_hs || hs_stream)`.
#[inline(never)]
fn copy_bytes_to_scratch(src: &[u8], dst: &mut [u8; 12288])
    requires
        src@.len() <= 1024,
    ensures
        final(dst)@.subrange(0, src@.len() as int) == src@,
{
    let n = src.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
            n <= 1024,
            dst@.len() == 12288,
            forall|k: int| 0 <= k < i ==> #[trigger] dst@[k] == src@[k],
        decreases n - i,
    {
        dst[i] = src[i];
        i += 1;
    }
    proof {
        assert(dst@.subrange(0, n as int) =~= src@);
    }
}

#[inline(never)]
fn copy_32_from_slice(src: &[u8]) -> (out: [u8; 32])
    requires
        src@.len() == 32,
    ensures
        out@ == src@,
{
    let mut out = [0u8; 32];
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
            src@.len() == 32,
            forall|k: int| 0 <= k < j ==> #[trigger] out@[k] == src@[k],
        decreases 32 - j,
    {
        out[j] = src[j];
        j += 1;
    }
    proof {
        assert(out@ =~= src@);
    }
    out
}

#[inline(always)]
fn sha256_update_and_digest(
    t: &mut Sha256,
    chunk: &[u8],
    Ghost(prev): Ghost<Seq<u8>>,
) -> (digest: [u8; 32])
    requires
        old(t).wf(),
        crate::sha256::spec_sha256_ctx_matches(old(t), prev),
    ensures
        final(t).wf(),
        crate::sha256::spec_sha256_ctx_matches(final(t), prev + chunk@),
        digest@ == spec_sha256(prev + chunk@),
{
    t.update(chunk);
    t.finalize()
}

proof fn lemma_mk_server_flight_auth(
    ch_hs: Seq<u8>,
    sh_hs: Seq<u8>,
    hs_stream: Seq<u8>,
    hs_keys: ClientHandshakeKeys,
    expected_host: Seq<u8>,
    now_unix: u64,
    allow_p256: bool,
    ee_end: int,
    cert_end: int,
    cv_end: int,
)
    requires
        spec_tls13_server_flight_framing_split(hs_stream, ee_end, cert_end, cv_end),
        spec_tls13_cert_chain_and_cv_sound_policy(
            hs_stream.subrange(ee_end + 4, cert_end),
            hs_stream.subrange(cert_end + 4, cv_end),
            spec_sha256(ch_hs + sh_hs + hs_stream.subrange(0, cert_end)),
            expected_host,
            now_unix,
            allow_p256,
        ),
        hs_keys.valid_shared_secret,
        hs_stream.subrange(cv_end + 4, cv_end + 36)
            == spec_tls13_finished_verify_data(
                hs_keys.s_hs_traffic@,
                spec_sha256(ch_hs + sh_hs + hs_stream.subrange(0, cv_end)),
            ),
    ensures
        spec_tls13_server_flight_auth(
            ch_hs,
            sh_hs,
            hs_stream,
            hs_keys,
            expected_host,
            now_unix,
            allow_p256,
        ),
{
    assert(spec_tls13_server_flight_split_valid(
        ch_hs,
        sh_hs,
        hs_stream,
        hs_keys,
        expected_host,
        now_unix,
        allow_p256,
        ee_end,
        cert_end,
        cv_end,
    ));
}

#[inline(never)]
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn verify_tls13_server_flight(
    ch_hs: &[u8],
    sh_hs: &[u8],
    hs_stream: &[u8],
    hs_keys: &ClientHandshakeKeys,
    expected_host: &[u8],
    now_unix: u64,
    allow_p256: bool,
    cv_scratch: &mut [u8; 12288],
    out_client_finished_rec: &mut [u8; 64],
) -> (res: Result<(usize, TrafficKeys, TrafficKeys), u8>)
    ensures
        res matches Ok((c_fin_len, c_ap_keys, s_ap_keys)) ==> ({
            let th_after = spec_sha256(ch_hs@ + sh_hs@ + hs_stream@);
            let ms = spec_tls13_master_secret(hs_keys.handshake_secret@);
            let c_ap = spec_tls13_c_ap_traffic(ms, th_after);
            let s_ap = spec_tls13_s_ap_traffic(ms, th_after);
            &&& spec_tls13_server_flight_auth(
                ch_hs@,
                sh_hs@,
                hs_stream@,
                *hs_keys,
                expected_host@,
                now_unix,
                allow_p256,
            )
            &&& c_fin_len == 58
            &&& c_ap_keys.cipher_suite == hs_keys.cipher_suite
            &&& c_ap_keys.key@ == spec_derive_traffic_key_bytes(hs_keys.cipher_suite, c_ap)
            &&& c_ap_keys.iv@ == spec_derive_traffic_iv(c_ap)
            &&& s_ap_keys.cipher_suite == hs_keys.cipher_suite
            &&& s_ap_keys.key@ == spec_derive_traffic_key_bytes(hs_keys.cipher_suite, s_ap)
            &&& s_ap_keys.iv@ == spec_derive_traffic_iv(s_ap)
        }),
{
    let (ee_end, cert_end, cv_end) = match parse_server_flight_bounds(hs_stream) {
        Ok(b) => b,
        Err(code) => return Err(code),
    };
    let total = hs_stream.len();
    if ee_end > cert_end
        || cert_end > cv_end
        || cv_end > total
        || cert_end - ee_end < 4
        || cv_end - cert_end < 4
        || total - cv_end < 36
    {
        return Err(HS_FLIGHT_ERR_UNEXPECTED_MSG);
    }

    let mut transcript = Sha256::new();
    let _ = sha256_update_and_digest(&mut transcript, ch_hs, Ghost(Seq::empty()));
    let ghost m1 = ch_hs@;
    proof {
        assert(Seq::<u8>::empty() + ch_hs@ =~= m1);
    }
    let _ = sha256_update_and_digest(&mut transcript, sh_hs, Ghost(m1));
    let ghost m2 = m1 + sh_hs@;
    let cert_prefix = &hs_stream[..cert_end];
    let th_cert = sha256_update_and_digest(&mut transcript, cert_prefix, Ghost(m2));
    let ghost msg_cert = ch_hs@ + sh_hs@ + hs_stream@.subrange(0, cert_end as int);
    proof {
        assert(m2 + cert_prefix@ =~= msg_cert);
    }

    let cv_start = cert_end + 4;
    let cv_body_len = cv_end - cv_start;
    let cv_src = &hs_stream[cv_start..cv_end];
    copy_bytes_to_scratch(cv_src, cv_scratch);
    let cv_slice = &cv_scratch[..cv_body_len];
    let cert_body = &hs_stream[ee_end + 4..cert_end];
    if cert_body.len() < 4 || cert_body.len() > 16384 || cv_slice.len() < 4 || cv_slice.len() > 16384
    {
        return Err(HS_FLIGHT_ERR_SHORT_CV);
    }
    proof {
        assert(cv_slice@ == hs_stream@.subrange(cv_start as int, cv_end as int));
        assert(cert_body@ == hs_stream@.subrange(ee_end as int + 4, cert_end as int));
    }

    if !verify_tls13_server_cert_and_cv_policy(
        cert_body,
        expected_host,
        &th_cert,
        cv_slice,
        now_unix,
        allow_p256,
    ) {
        return Err(HS_FLIGHT_ERR_X509_OR_CV);
    }

    let cv_msg = &hs_stream[cert_end..cv_end];
    let th_before = sha256_update_and_digest(&mut transcript, cv_msg, Ghost(msg_cert));
    let ghost msg_before = ch_hs@ + sh_hs@ + hs_stream@.subrange(0, cv_end as int);
    proof {
        assert(msg_cert + cv_msg@ =~= msg_before);
    }

    let vd_src = &hs_stream[cv_end + 4..cv_end + 36];
    let s_vd = copy_32_from_slice(vd_src);
    let fin_msg = &hs_stream[cv_end..cv_end + 36];
    let th_after = sha256_update_and_digest(&mut transcript, fin_msg, Ghost(msg_before));
    let ghost msg_after = ch_hs@ + sh_hs@ + hs_stream@;
    proof {
        assert(s_vd@ == hs_stream@.subrange(cv_end as int + 4, cv_end as int + 36));
        assert(msg_before + fin_msg@ =~= msg_after);
    }

    match verify_server_finished_and_derive_app_keys(
        hs_keys,
        &th_before,
        &s_vd,
        &th_after,
        out_client_finished_rec,
    ) {
        Some((c_fin_len, c_ap_keys, s_ap_keys)) => {
            proof {
                lemma_mk_server_flight_auth(
                    ch_hs@,
                    sh_hs@,
                    hs_stream@,
                    *hs_keys,
                    expected_host@,
                    now_unix,
                    allow_p256,
                    ee_end as int,
                    cert_end as int,
                    cv_end as int,
                );
            }
            Ok((c_fin_len, c_ap_keys, s_ap_keys))
        }
        None => Err(HS_FLIGHT_ERR_FINISHED_MAC),
    }
}

} // verus!
