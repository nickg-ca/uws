//! TLS 1.3 record layer encryption, decryption, and traffic key derivation.

use vstd::prelude::*;

use crate::aead::{
    TLS_AES_128_GCM_SHA256, aes128_gcm_decrypt, aes128_gcm_encrypt, chacha20_poly1305_decrypt,
    chacha20_poly1305_encrypt, ct_barrier_u8, ct_barrier_u64, ct_release_bool, ct_release_usize,
    tls13_record_nonce, zeroize_12, zeroize_16, zeroize_32, zeroize_slice,
};
use crate::sha256::hkdf_expand_label;
use crate::*;

verus! {

#[cfg(verus_only)]
use crate::aead::{
    spec_aes128_ctr_stream_byte, spec_aes128_expand_key, spec_aes128_gcm_tag,
    spec_chacha20_poly1305_tag, spec_chacha20_stream_byte, spec_rfc8439_chacha20_poly1305_tag,
    spec_tls13_record_nonce,
};
#[cfg(verus_only)]
use crate::sha256::{spec_hkdf_expand_label};

/// Traffic key and IV pair for TLS 1.3 record protection.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct TrafficKeys {
    pub key: [u8; 32],
    pub iv: [u8; 12],
    pub cipher_suite: u16,
}

#[cfg(not(verus_only))]
const _: () = {
    assert!(core::mem::size_of::<TrafficKeys>() == 46);
    assert!(core::mem::offset_of!(TrafficKeys, key) == 0);
    assert!(core::mem::offset_of!(TrafficKeys, iv) == 32);
    assert!(core::mem::offset_of!(TrafficKeys, cipher_suite) == 44);
};

impl TrafficKeys {
    /// Scrub traffic key, IV, and cipher suite via DCE-resistant constant-time writes.
    /// @ct_contract(id = TlsTrafficKeysZeroize, nonvol = smart(64))
    #[inline(never)]
    pub fn zeroize(&mut self)
        ensures
            final(self).cipher_suite == 0,
            forall|k: int| 0 <= k < 32 ==> final(self).key@[k] == 0u8,
            forall|k: int| 0 <= k < 12 ==> final(self).iv@[k] == 0u8,
    {
        self.cipher_suite = 0;
        zeroize_32(&mut self.key);
        zeroize_12(&mut self.iv);
    }
}

pub open spec fn spec_derive_traffic_key_len(cipher_suite: u16) -> nat {
    if cipher_suite == TLS_AES_128_GCM_SHA256 {
        16
    } else {
        32
    }
}

pub open spec fn spec_derive_traffic_key_bytes(cipher_suite: u16, traffic_secret: Seq<u8>) -> Seq<u8> {
    let label_key = seq![0x6bu8, 0x65, 0x79]; // "key"
    if cipher_suite == TLS_AES_128_GCM_SHA256 {
        spec_hkdf_expand_label(traffic_secret, label_key, Seq::empty(), 16)
            + Seq::new(16, |_i: int| 0u8)
    } else {
        spec_hkdf_expand_label(traffic_secret, label_key, Seq::empty(), 32)
    }
}

pub open spec fn spec_derive_traffic_iv(traffic_secret: Seq<u8>) -> Seq<u8> {
    spec_hkdf_expand_label(traffic_secret, seq![0x69u8, 0x76], Seq::empty(), 12) // "iv"
}

/// Derive a `TrafficKeys` pair (`key` and `iv`) from a 32-byte traffic secret.
/// @ct_contract(id = TlsDeriveTrafficKeys, m3_raw_reg(cipher_suite), secret(traffic_secret), nonvol = m3_param, exit_pub(sret, 44..2))
pub fn derive_traffic_keys(cipher_suite: u16, traffic_secret: &[u8; 32]) -> (tk: TrafficKeys)
    ensures
        tk.cipher_suite == cipher_suite,
        tk.key@ == spec_derive_traffic_key_bytes(cipher_suite, traffic_secret@),
        tk.iv@ == spec_derive_traffic_iv(traffic_secret@),
{
    let label_key: [u8; 3] = [0x6b, 0x65, 0x79]; // "key"
    let label_iv: [u8; 2] = [0x69, 0x76]; // "iv"
    let empty: [u8; 0] = [];
    proof {
        assert(label_key@ =~= seq![0x6bu8, 0x65, 0x79]);
        assert(label_iv@ =~= seq![0x69u8, 0x76]);
        assert(empty@ =~= Seq::<u8>::empty());
    }

    let mut key = [0u8; 32];
    if cipher_suite == TLS_AES_128_GCM_SHA256 {
        let mut k16 = [0u8; 16];
        hkdf_expand_label(traffic_secret, &label_key, &empty, &mut k16);
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                forall|m: int| 0 <= m < i ==> #[trigger] key@[m] == k16@[m],
                forall|m: int| 16 <= m < 32 ==> #[trigger] key@[m] == 0u8,
            decreases 16 - i,
        {
            key[i] = k16[i];
            i += 1;
        }
        proof {
            assert(key@ =~= k16@ + Seq::new(16, |_i: int| 0u8));
        }
        zeroize_16(&mut k16);
    } else {
        hkdf_expand_label(traffic_secret, &label_key, &empty, &mut key);
    }

    let mut iv = [0u8; 12];
    hkdf_expand_label(traffic_secret, &label_iv, &empty, &mut iv);
    TrafficKeys { cipher_suite, key, iv }
}

/// 5-byte TLS 1.3 `TLSCiphertext` record header / AAD: `0x17 0x03 0x03 u16_be(ct_len)`.
pub open spec fn spec_tls13_record_aad(ct_len: nat) -> Seq<u8> {
    seq![
        TLS_CONTENT_APPLICATION_DATA,
        0x03u8,
        0x03u8,
        ((ct_len / 256) % 256) as u8,
        (ct_len % 256) as u8,
    ]
}

/// Functional AEAD encryption relation for TLS 1.3 record protection (`AES-128-GCM` or `ChaCha20-Poly1305`).
pub open spec fn spec_tls13_aead_encrypt_matches(
    keys: TrafficKeys,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    inner: Seq<u8>,
    ct_and_tag: Seq<u8>,
) -> bool {
    let n = inner.len() as int;
    &&& ct_and_tag.len() == inner.len() + 16
    &&& if keys.cipher_suite == TLS_AES_128_GCM_SHA256 {
        let rk = spec_aes128_expand_key(keys.key@.subrange(0, 16));
        &&& forall|k: int|
            0 <= k < n
                ==> #[trigger] ct_and_tag[k]
                    == (inner[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2, k))
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_aes128_gcm_tag(rk, nonce, aad, ct_and_tag.subrange(0, n))
    } else {
        &&& forall|k: int|
            0 <= k < n
                ==> #[trigger] ct_and_tag[k]
                    == (inner[k] ^ spec_chacha20_stream_byte(keys.key@, 1, nonce, k))
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_chacha20_poly1305_tag(keys.key@, nonce, aad, ct_and_tag.subrange(0, n))
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_rfc8439_chacha20_poly1305_tag(keys.key@, nonce, aad, ct_and_tag.subrange(0, n))
    }
}

/// Functional AEAD authentication & decryption relation for TLS 1.3 record protection.
pub open spec fn spec_tls13_aead_decrypt_matches(
    keys: TrafficKeys,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ct_and_tag: Seq<u8>,
    inner: Seq<u8>,
) -> bool {
    let n = inner.len() as int;
    &&& ct_and_tag.len() == inner.len() + 16
    &&& if keys.cipher_suite == TLS_AES_128_GCM_SHA256 {
        let rk = spec_aes128_expand_key(keys.key@.subrange(0, 16));
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_aes128_gcm_tag(rk, nonce, aad, ct_and_tag.subrange(0, n))
        &&& forall|k: int|
            0 <= k < n
                ==> #[trigger] inner[k]
                    == (ct_and_tag[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2, k))
    } else {
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_chacha20_poly1305_tag(keys.key@, nonce, aad, ct_and_tag.subrange(0, n))
        &&& ct_and_tag.subrange(n, n + 16)
            == spec_rfc8439_chacha20_poly1305_tag(keys.key@, nonce, aad, ct_and_tag.subrange(0, n))
        &&& forall|k: int|
            0 <= k < n
                ==> #[trigger] inner[k]
                    == (ct_and_tag[k] ^ spec_chacha20_stream_byte(keys.key@, 1, nonce, k))
    }
}

/// RFC 8446 §5.2 `TLSInnerPlaintext` split: `content[..content_len] || content_type || 0x00*`.
pub open spec fn spec_tls13_inner_plaintext_split(
    inner: Seq<u8>,
    content_type: u8,
    content_len: nat,
) -> bool {
    &&& content_len < inner.len()
    &&& content_type != 0u8
    &&& inner[content_len as int] == content_type
    &&& forall|k: int| (content_len as int) < k < inner.len() ==> inner[k] == 0u8
}

/// Complete soundness predicate for an accepted decrypted TLS 1.3 `TLSCiphertext` record.
pub open spec fn spec_tls13_record_decrypt_valid(
    keys: TrafficKeys,
    seq: u64,
    record: Seq<u8>,
    content_type: u8,
    content_len: nat,
    out_plaintext: Seq<u8>,
) -> bool {
    let rec_len = (record[3] as int) * 256 + (record[4] as int);
    let inner_len = rec_len - 16;
    &&& record.len() >= 22
    &&& record[0] == TLS_CONTENT_APPLICATION_DATA
    &&& 16 < rec_len
    &&& 5 + rec_len <= record.len()
    &&& inner_len <= out_plaintext.len()
    &&& content_len <= 16384
    &&& spec_tls13_aead_decrypt_matches(
        keys,
        spec_tls13_record_nonce(keys.iv@, seq),
        record.subrange(0, 5),
        record.subrange(5, 5 + rec_len),
        out_plaintext.subrange(0, inner_len),
    )
    &&& spec_tls13_inner_plaintext_split(
        out_plaintext.subrange(0, inner_len),
        content_type,
        content_len,
    )
}

/// Encrypt a TLS 1.3 `TLSCiphertext` record (`0x17 0x03 0x03 <len16> <ciphertext+tag>`)
/// into `out_record[..plaintext.len() + 22]`.
pub fn encrypt_tls13_record(
    keys: &TrafficKeys,
    seq: u64,
    inner_content_type: u8,
    plaintext: &[u8],
    out_record: &mut [u8],
) -> (rec_total_len: usize)
    requires
        plaintext@.len() <= 16384,
        plaintext@.len() + 22 <= old(out_record)@.len(),
    ensures
        final(out_record)@.len() == old(out_record)@.len(),
        rec_total_len == plaintext@.len() + 22,
        final(out_record)@.subrange(0, 5)
            == spec_tls13_record_aad((plaintext@.len() + 17) as nat),
        spec_tls13_aead_encrypt_matches(
            *keys,
            spec_tls13_record_nonce(keys.iv@, seq),
            final(out_record)@.subrange(0, 5),
            plaintext@ + seq![inner_content_type],
            final(out_record)@.subrange(5, (plaintext@.len() + 22) as int),
        ),
        forall|k: int|
            (plaintext@.len() + 22) <= k < final(out_record)@.len()
                ==> final(out_record)@[k] == old(out_record)@[k],
{
    let plen = plaintext.len();
    let inner_len = plen + 1;
    let mut inner = [0u8; 16385];
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen,
            plen == plaintext@.len(),
            plen <= 16384,
            forall|k: int| 0 <= k < i ==> #[trigger] inner@[k] == plaintext@[k],
        decreases plen - i,
    {
        inner[i] = plaintext[i];
        i += 1;
    }
    inner[plen] = inner_content_type;
    let ghost inner_seq = plaintext@ + seq![inner_content_type];
    proof {
        assert(inner@.subrange(0, inner_len as int) =~= inner_seq);
    }

    let ct_len = inner_len + 16;
    let aad: [u8; 5] = [
        TLS_CONTENT_APPLICATION_DATA,
        0x03,
        0x03,
        (ct_len / 256) as u8,
        (ct_len % 256) as u8,
    ];
    out_record[0] = aad[0];
    out_record[1] = aad[1];
    out_record[2] = aad[2];
    out_record[3] = aad[3];
    out_record[4] = aad[4];
    proof {
        assert(aad@ =~= spec_tls13_record_aad(ct_len as nat));
        assert(out_record@.subrange(0, 5) =~= aad@);
    }
    let ghost out_after_hdr = out_record@;

    let nonce = tls13_record_nonce(&keys.iv, seq);
    if keys.cipher_suite == TLS_AES_128_GCM_SHA256 {
        let mut k16 = [0u8; 16];
        let mut j: usize = 0;
        while j < 16
            invariant
                0 <= j <= 16,
                forall|m: int| 0 <= m < j ==> #[trigger] k16@[m] == keys.key@[m],
            decreases 16 - j,
        {
            k16[j] = keys.key[j];
            j += 1;
        }
        proof {
            assert(k16@ =~= keys.key@.subrange(0, 16));
        }
        let _enc_len = aes128_gcm_encrypt(
            &k16,
            &nonce,
            &aad,
            &inner[..inner_len],
            &mut out_record[5..5 + ct_len],
        );
        proof {
            assert(_enc_len == ct_len);
            assert(out_record@.subrange(0, 5) =~= aad@);
            assert(spec_tls13_aead_encrypt_matches(
                *keys,
                spec_tls13_record_nonce(keys.iv@, seq),
                out_record@.subrange(0, 5),
                inner_seq,
                out_record@.subrange(5, (5 + ct_len) as int),
            ));
            assert(forall|k: int|
                (5 + ct_len) <= k < out_record@.len() ==> out_record@[k] == out_after_hdr[k]);
        }
        zeroize_16(&mut k16);
    } else {
        let _enc_len = chacha20_poly1305_encrypt(
            &keys.key,
            &nonce,
            &aad,
            &inner[..inner_len],
            &mut out_record[5..5 + ct_len],
        );
        proof {
            assert(_enc_len == ct_len);
            assert(out_record@.subrange(0, 5) =~= aad@);
            assert(spec_tls13_aead_encrypt_matches(
                *keys,
                spec_tls13_record_nonce(keys.iv@, seq),
                out_record@.subrange(0, 5),
                inner_seq,
                out_record@.subrange(5, (5 + ct_len) as int),
            ));
            assert(forall|k: int|
                (5 + ct_len) <= k < out_record@.len() ==> out_record@[k] == out_after_hdr[k]);
        }
    }
    zeroize_slice(&mut inner[..inner_len]);
    5 + ct_len
}

/// Zero-padding `#[repr(C)]` result for `decrypt_tls13_record_ct` (`RP-2(a)`):
/// exact 24 bytes with zero alignment padding so every `sret` byte `[%rcx..%rcx+24)`
/// is explicitly written on every return path.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlsDecryptResult {
    pub ok: u64,
    pub content_type: u64,
    pub content_len: u64,
}

#[cfg(not(verus_only))]
const _: () = assert!(core::mem::size_of::<TlsDecryptResult>() == 24);

/// Authenticate and decrypt a TLS 1.3 `TLSCiphertext` record (`record[..5 + rec_len]`).
/// Returns a zero-padding `TlsDecryptResult` with `ok == 1` on success (and decrypted payload
/// in `out_plaintext[..content_len]`) or `ok == 0` on failure.
#[inline(always)]
fn decrypt_tls13_record_ct_body(
    keys: &TrafficKeys,
    seq: u64,
    record: &[u8],
    out_plaintext: &mut [u8],
) -> (res: (u64, u64, u64))
    requires
        record@.len() <= 16645,
        record@.len() <= old(out_plaintext)@.len() + 21,
    ensures
        final(out_plaintext)@.len() == old(out_plaintext)@.len(),
        res.0 == 0u64 || res.0 == 1u64,
        res.0 == 1u64 ==> (res.1 <= 255u64
            && (res.2 as usize) <= final(out_plaintext)@.len()
            && (res.2 as usize) <= 16384
            && spec_tls13_record_decrypt_valid(
                *keys,
                seq,
                record@,
                res.1 as u8,
                res.2 as nat,
                final(out_plaintext)@,
            )),
{
    if record.len() < 22 {
        return (0, 0, 0);
    }
    if record[0] != TLS_CONTENT_APPLICATION_DATA {
        return (0, 0, 0);
    }
    let rec_len = read_u16_be(record, 3) as usize;
    if rec_len < 16 {
        return (0, 0, 0);
    }
    let nonce = tls13_record_nonce(&keys.iv, seq);
    // `requires` guarantees `record@.len() <= 16645`, so `5 + rec_len <= record.len()`
    // implies `rec_len <= 16640` without fusing a W32 wrapped range check with `or/cmp $1`;
    // `rec_len == 16` (`inner_len == 0`) runs 0 iterations of the CT padding scan and returns `ok == 0`.
    if 5 + rec_len > record.len() {
        return (0, 0, 0);
    }
    let aad = &record[..5];
    let ct_and_tag = &record[5..5 + rec_len];
    proof {
        assert(aad@ =~= record@.subrange(0, 5));
        assert(ct_and_tag@ =~= record@.subrange(5, (5 + rec_len) as int));
    }

    let dec_opt = if keys.cipher_suite == TLS_AES_128_GCM_SHA256 {
        let mut k16 = [0u8; 16];
        let mut j: usize = 0;
        while j < 16
            invariant
                0 <= j <= 16,
                forall|m: int| 0 <= m < j ==> #[trigger] k16@[m] == keys.key@[m],
            decreases 16 - j,
        {
            k16[j] = keys.key[j];
            j += 1;
        }
        proof {
            assert(k16@ =~= keys.key@.subrange(0, 16));
        }
        let r = aes128_gcm_decrypt(&k16, &nonce, aad, ct_and_tag, out_plaintext);
        zeroize_16(&mut k16);
        r
    } else {
        chacha20_poly1305_decrypt(&keys.key, &nonce, aad, ct_and_tag, out_plaintext)
    };

    let inner_len = match dec_opt {
        Some(n) => n,
        None => {
            return (0, 0, 0);
        }
    };
    proof {
        assert(inner_len + 16 == rec_len);
        assert(spec_tls13_aead_decrypt_matches(
            *keys,
            spec_tls13_record_nonce(keys.iv@, seq),
            record@.subrange(0, 5),
            record@.subrange(5, (5 + rec_len) as int),
            out_plaintext@.subrange(0, inner_len as int),
        ));
    }
    let ghost dec_pt = out_plaintext@;

    // Constant-time forward scan over `out_plaintext[..inner_len]` to locate the
    // last non-zero byte (`ContentType`) and its index (`content_len`) without
    // secret-dependent branches on padding or content bytes.
    let mut i: usize = 0;
    let mut found_u8: u8 = 0;
    let mut last_idx_u64: u64 = 0;
    let mut last_byte: u8 = 0;
    while i < inner_len
        invariant
            0 <= i <= inner_len,
            inner_len + 16 == rec_len,
            rec_len <= 16640,
            inner_len <= out_plaintext@.len(),
            out_plaintext@.len() == old(out_plaintext)@.len(),
            out_plaintext@ == dec_pt,
            found_u8 == 0u8 || found_u8 == 1u8,
            last_idx_u64 == 0u64 || (last_idx_u64 as int) < (inner_len as int),
            found_u8 == 0u8 ==> (forall|k: int| 0 <= k < i ==> out_plaintext@[k] == 0u8),
            found_u8 == 1u8 ==> (
                inner_len > 0
                && (last_idx_u64 as int) < (i as int)
                && last_byte != 0u8
                && out_plaintext@[last_idx_u64 as int] == last_byte
                && (forall|k: int| (last_idx_u64 as int) < k < (i as int) ==> out_plaintext@[k] == 0u8)
            ),
        decreases inner_len - i,
    {
        let b = out_plaintext[i];
        let b_neg = 0u8.wrapping_sub(b);
        let raw_nz: u8 = ((b | b_neg) >> 7) & 1u8;
        proof {
            assert(((((b | b_neg) >> 7) & 1u8) == 0u8 || (((b | b_neg) >> 7) & 1u8) == 1u8)
                && (((((b | b_neg) >> 7) & 1u8) == 0u8) <==> (b == 0u8))
                && (((((b | b_neg) >> 7) & 1u8) == 1u8) <==> (b != 0u8))) by (bit_vector)
                requires
                    b_neg == 0u8.wrapping_sub(b);
        }
        // CT: prevent secret-dependent branch or compiler folding.
        let nz_u8 = ct_barrier_u8(raw_nz);
        let mask_u8 = 0u8.wrapping_sub(nz_u8);
        let nz_u64 = nz_u8 as u64;
        let mask_u64 = 0u64.wrapping_sub(nz_u64);
        let i_u64 = i as u64;
        let _inner_u64 = inner_len as u64;
        proof {
            assert(nz_u64 == 0u64 || nz_u64 == 1u64);
            assert(mask_u64 == 0u64 || mask_u64 == 0xffff_ffff_ffff_ffffu64);
            assert(last_idx_u64 < _inner_u64);
            assert(((last_idx_u64 & !mask_u64) | (i_u64 & mask_u64)) < _inner_u64) by (bit_vector)
                requires
                    last_idx_u64 < _inner_u64,
                    i_u64 < _inner_u64,
                    mask_u64 == 0u64 || mask_u64 == 0xffff_ffff_ffff_ffffu64;
            assert((found_u8 | nz_u8) == 0u8 || (found_u8 | nz_u8) == 1u8) by (bit_vector)
                requires
                    found_u8 == 0u8 || found_u8 == 1u8,
                    nz_u8 == 0u8 || nz_u8 == 1u8;
            if nz_u8 == 1u8 {
                assert(mask_u8 == 0xffu8 && mask_u64 == 0xffff_ffff_ffff_ffffu64);
                assert(((last_idx_u64 & !mask_u64) | (i_u64 & mask_u64)) == i_u64) by (bit_vector)
                    requires mask_u64 == 0xffff_ffff_ffff_ffffu64;
                assert(((last_byte & !mask_u8) | (b & mask_u8)) == b) by (bit_vector)
                    requires mask_u8 == 0xffu8;
                assert((found_u8 | 1u8) == 1u8) by (bit_vector)
                    requires found_u8 == 0u8 || found_u8 == 1u8;
            } else {
                assert(mask_u8 == 0u8 && mask_u64 == 0u64);
                assert(((last_idx_u64 & !mask_u64) | (i_u64 & mask_u64)) == last_idx_u64) by (bit_vector)
                    requires mask_u64 == 0u64;
                assert(((last_byte & !mask_u8) | (b & mask_u8)) == last_byte) by (bit_vector)
                    requires mask_u8 == 0u8;
            }
        }
        let ghost prev_found = found_u8;
        let ghost prev_idx = last_idx_u64;
        let ghost prev_byte = last_byte;
        // CT: prevent secret-dependent branch or compiler folding.
        found_u8 = ct_barrier_u8(found_u8 | nz_u8);
        last_idx_u64 = (last_idx_u64 & !mask_u64) | (i_u64 & mask_u64);
        last_byte = (last_byte & !mask_u8) | (b & mask_u8);
        proof {
            if nz_u8 == 1u8 {
                assert(b != 0u8);
                assert(found_u8 == 1u8);
                assert(last_idx_u64 == i_u64);
                assert(last_byte == b);
                assert(out_plaintext@[last_idx_u64 as int] == last_byte);
            } else {
                assert(b == 0u8);
                assert((prev_found | 0u8) == prev_found) by (bit_vector);
                assert(found_u8 == prev_found);
                assert(last_idx_u64 == prev_idx);
                assert(last_byte == prev_byte);
                if found_u8 == 0u8 {
                    assert forall|k: int| 0 <= k < (i as int) + 1 implies out_plaintext@[k] == 0u8 by {
                        if k == i as int {
                            assert(out_plaintext@[k] == b);
                        }
                    };
                } else {
                    assert forall|k: int| (last_idx_u64 as int) < k < (i as int) + 1 implies out_plaintext@[k] == 0u8 by {
                        if k == i as int {
                            assert(out_plaintext@[k] == b);
                        }
                    };
                }
            }
        }
        i += 1;
    }
    if ct_release_bool(found_u8 != 0) {
        if inner_len == 0 {
            return (0, 0, 0);
        }
        let raw_len = ct_release_usize(last_idx_u64 as usize);
        let max_idx = inner_len - 1;
        let content_len = if raw_len <= max_idx { raw_len } else { max_idx };
        if content_len > 16384 {
            zeroize_slice(&mut out_plaintext[..inner_len]);
            return (0, 0, 0);
        }
        proof {
            assert(content_len == last_idx_u64 as usize);
            assert(content_len < inner_len);
            assert(last_byte != 0u8);
            assert(spec_tls13_inner_plaintext_split(
                out_plaintext@.subrange(0, inner_len as int),
                last_byte,
                content_len as nat,
            ));
            assert(spec_tls13_record_decrypt_valid(
                *keys,
                seq,
                record@,
                last_byte,
                content_len as nat,
                out_plaintext@,
            ));
        }
        (1, last_byte as u64, content_len as u64)
    } else {
        (0, 0, 0)
    }
}

#[inline(never)]
pub fn decrypt_tls13_record_ct(
    keys: &TrafficKeys,
    seq: u64,
    record: &[u8],
    out_plaintext: &mut [u8],
) -> (res: TlsDecryptResult)
    requires
        record@.len() <= 16645,
        record@.len() <= old(out_plaintext)@.len() + 21,
    ensures
        final(out_plaintext)@.len() == old(out_plaintext)@.len(),
        res.ok == 0u64 || res.ok == 1u64,
        res.ok == 1u64 ==> (res.content_type <= 255u64
            && (res.content_len as usize) <= final(out_plaintext)@.len()
            && (res.content_len as usize) <= 16384
            && spec_tls13_record_decrypt_valid(
                *keys,
                seq,
                record@,
                res.content_type as u8,
                res.content_len as nat,
                final(out_plaintext)@,
            )),
{
    let (ok, content_type, content_len) =
        decrypt_tls13_record_ct_body(keys, seq, record, out_plaintext);
    TlsDecryptResult {
        ok: ct_barrier_u64(ok),
        content_type: ct_barrier_u64(content_type),
        content_len: ct_barrier_u64(content_len),
    }
}

/// Authenticate and decrypt a TLS 1.3 `TLSCiphertext` record (`record[..5 + rec_len]`).
/// Returns `Some((inner_content_type, content_len))` with decrypted payload in `out_plaintext[..content_len]`.
#[inline(always)]
pub fn decrypt_tls13_record(
    keys: &TrafficKeys,
    seq: u64,
    record: &[u8],
    out_plaintext: &mut [u8],
) -> (r: Option<(u8, usize)>)
    requires
        record@.len() <= 16645,
        record@.len() <= old(out_plaintext)@.len() + 21,
    ensures
        final(out_plaintext)@.len() == old(out_plaintext)@.len(),
        r matches Some((ctype, clen)) ==> (
            clen <= final(out_plaintext)@.len()
            && clen <= 16384
            && spec_tls13_record_decrypt_valid(
                *keys,
                seq,
                record@,
                ctype,
                clen as nat,
                final(out_plaintext)@,
            )
        ),
{
    let res = decrypt_tls13_record_ct(keys, seq, record, out_plaintext);
    if res.ok != 0 {
        Some((res.content_type as u8, res.content_len as usize))
    } else {
        None
    }
}

pub(crate) proof fn lemma_or_xor_eq_zero(d: u8, a: u8, b: u8)
    ensures
        ((d | (a ^ b)) == 0u8) <==> (d == 0u8 && a == b),
{
    assert(((d | (a ^ b)) == 0u8) <==> (d == 0u8 && a == b)) by (bit_vector);
}


} // verus!
