//! `UWSTLS02` P-384 Secret Manager bundle codec, CT header validator, and staging-CA guard.

use vstd::prelude::*;

use crate::ct::{copy_slice, ct_and1, ct_eq_u8, ct_eq_usize, ct_lt_usize};
use crate::gcp_http::contains_ascii_case_insensitive;
#[cfg(verus_only)]
use crate::gcp_http::spec_contains_ascii_case_insensitive;

verus! {

fn u64_byte_be(v: u64, sh: u64) -> (b: u8)
    requires
        sh < 64u64,
    ensures
        (b as u64) == ((v >> sh) & 0xffu64),
{
    let w: u64 = (v >> sh) & 0xffu64;
    assert(w <= 255u64) by (bit_vector)
        requires w == ((v >> sh) & 0xffu64);
    w as u8
}

/// Encode a `UWSTLS01` binary bundle into `out`.
/// Proves statically that secret key scalars sit exclusively at `[8..72]` while
/// `[0..8]` and `[72..total_len]` depend only on public inputs.
#[inline(never)]
pub fn validate_tls_secret_bundle_hdr_v2_ct(buf: &[u8; 8192], secret_len: usize) -> (ok: bool)
    requires
        secret_len <= 8192usize,
    ensures
        ok <==> (secret_len >= 115usize
            && buf@[0] == 0x55u8
            && buf@[1] == 0x57u8
            && buf@[2] == 0x53u8
            && buf@[3] == 0x54u8
            && buf@[4] == 0x4cu8
            && buf@[5] == 0x53u8
            && buf@[6] == 0x30u8
            && buf@[7] == 0x32u8
            && {
                let clen = ((buf@[112] as int) * 256) + (buf@[113] as int);
                1 <= clen && clen <= 6144 && 114 + clen == (secret_len as int)
            }),
{
    let m0 = ct_eq_u8(buf[0], 0x55u8);
    let m1 = ct_eq_u8(buf[1], 0x57u8);
    let m2 = ct_eq_u8(buf[2], 0x53u8);
    let m3 = ct_eq_u8(buf[3], 0x54u8);
    let m4 = ct_eq_u8(buf[4], 0x4cu8);
    let m5 = ct_eq_u8(buf[5], 0x53u8);
    let m6 = ct_eq_u8(buf[6], 0x30u8);
    let m7 = ct_eq_u8(buf[7], 0x32u8);
    let m01 = ct_and1(m0, m1);
    let m23 = ct_and1(m2, m3);
    let m45 = ct_and1(m4, m5);
    let m67 = ct_and1(m6, m7);
    let m03 = ct_and1(m01, m23);
    let m47 = ct_and1(m45, m67);
    let magic_ok = ct_and1(m03, m47);

    let len_ge_115 = ct_lt_usize(114usize, secret_len);
    let clen: usize = ((buf[112] as usize) * 256usize) + (buf[113] as usize);
    let clen_ge_1 = ct_lt_usize(0usize, clen);
    let clen_le_6144 = ct_lt_usize(clen, 6145usize);
    let expected_len: usize = 114usize + clen;
    let len_exact = ct_eq_usize(expected_len, secret_len);

    let c_ok1 = ct_and1(len_ge_115, clen_ge_1);
    let c_ok2 = ct_and1(clen_le_6144, len_exact);
    let bounds_ok = ct_and1(c_ok1, c_ok2);
    // CT: prevent short-circuit branch in constant-time comparison.
    let all_ok = uws_tls::aead::ct_barrier_u8(ct_and1(magic_ok, bounds_ok));
    all_ok == 1u8
}

/// Return the two RP-9 public byte ranges of a validated `UWSTLS02` bundle of length `len`:
/// `((104, 112), (114, len))` covering `not_after_unix_secs` and the X.509 certificate chain.
///
/// Verus proves both ranges start at `>= 104` (strictly disjoint from the private scalars
/// at `[8..104)`), end at `<= len`, and respect the RP-9 maximum lengths (`8 B` and `<= 6144 B`).
#[inline(always)]
pub fn sm_bundle_v2_public_ranges(len: usize) -> (ranges: ((usize, usize), (usize, usize)))
    requires
        115 <= len <= 6258,
    ensures
        ranges.0.0 >= 104,
        ranges.0.0 <= ranges.0.1,
        ranges.0.1 <= len,
        ranges.0.1 - ranges.0.0 <= 8,
        ranges.1.0 >= 104,
        ranges.1.0 <= ranges.1.1,
        ranges.1.1 <= len,
        ranges.1.1 - ranges.1.0 <= 6144,
        ranges == ((104usize, 112usize), (114usize, len)),
{
    ((104usize, 112usize), (114usize, len))
}

/// Parse and validate a `UWSTLS01` binary bundle in `buf`.
/// Disjoint layout (`[0..8]` magic, `[8..40]` cert key, `[40..72]` acct key,
/// `[72..80]` notAfter, `[80..82]` len, `[82..82+len]` cert chain) guarantees
/// the certificate chain never overlaps private scalar regions.
pub struct TlsSecretBundleHeaderV2 {
    pub cert_priv_scalar: [u8; 48],
    pub acct_priv_scalar: [u8; 48],
    pub not_after_unix_secs: u64,
    pub cert_chain_offset: usize,
    pub cert_chain_len: usize,
}

impl TlsSecretBundleHeaderV2 {
    pub open spec fn wf(&self, buf_len: int) -> bool {
        &&& self.cert_chain_offset == 114
        &&& 1 <= self.cert_chain_len <= 6144
        &&& self.cert_chain_offset + self.cert_chain_len <= buf_len
    }
}

/// Encode a `UWSTLS02` (P-384) binary bundle into `out`.
/// Proves statically that secret key scalars sit exclusively at `[8..104]` while
/// `[0..8]` and `[104..total_len]` depend only on public inputs.
#[inline(never)]
pub fn encode_tls_secret_bundle_v2(
    cert_priv_scalar: &[u8; 48],
    acct_priv_scalar: &[u8; 48],
    not_after_unix_secs: u64,
    cert_chain_entries: &[u8],
    out: &mut [u8; 6258],
) -> (res: Option<usize>)
    ensures
        res matches Some(n) ==> {
            &&& 115 <= n <= 6258
            &&& n == 114 + cert_chain_entries@.len()
            &&& final(out)@.subrange(0, 8) =~= seq![0x55u8, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32]
            &&& final(out)@.subrange(8, 56) =~= cert_priv_scalar@
            &&& final(out)@.subrange(56, 104) =~= acct_priv_scalar@
            &&& (final(out)@[104] as u64) == ((not_after_unix_secs >> 56u64) & 0xffu64)
            &&& (final(out)@[105] as u64) == ((not_after_unix_secs >> 48u64) & 0xffu64)
            &&& (final(out)@[106] as u64) == ((not_after_unix_secs >> 40u64) & 0xffu64)
            &&& (final(out)@[107] as u64) == ((not_after_unix_secs >> 32u64) & 0xffu64)
            &&& (final(out)@[108] as u64) == ((not_after_unix_secs >> 24u64) & 0xffu64)
            &&& (final(out)@[109] as u64) == ((not_after_unix_secs >> 16u64) & 0xffu64)
            &&& (final(out)@[110] as u64) == ((not_after_unix_secs >> 8u64) & 0xffu64)
            &&& (final(out)@[111] as u64) == (not_after_unix_secs & 0xffu64)
            &&& (final(out)@[112] as int) == (cert_chain_entries@.len() as int) / 256
            &&& (final(out)@[113] as int) == (cert_chain_entries@.len() as int) % 256
            &&& final(out)@.subrange(114, n as int) =~= cert_chain_entries@
        },
{
    let clen = cert_chain_entries.len();
    if clen == 0 || clen > 6144 {
        return None;
    }
    let magic: [u8; 8] = [0x55, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32]; // "UWSTLS02"
    let p = copy_slice(out, 0, &magic);
    let p2 = copy_slice(out, p, cert_priv_scalar);
    let p3 = copy_slice(out, p2, acct_priv_scalar);
    let b104 = u64_byte_be(not_after_unix_secs, 56u64);
    let b105 = u64_byte_be(not_after_unix_secs, 48u64);
    let b106 = u64_byte_be(not_after_unix_secs, 40u64);
    let b107 = u64_byte_be(not_after_unix_secs, 32u64);
    let b108 = u64_byte_be(not_after_unix_secs, 24u64);
    let b109 = u64_byte_be(not_after_unix_secs, 16u64);
    let b110 = u64_byte_be(not_after_unix_secs, 8u64);
    let b111 = u64_byte_be(not_after_unix_secs, 0u64);
    out[p3] = b104;
    out[p3 + 1] = b105;
    out[p3 + 2] = b106;
    out[p3 + 3] = b107;
    out[p3 + 4] = b108;
    out[p3 + 5] = b109;
    out[p3 + 6] = b110;
    out[p3 + 7] = b111;
    out[112] = (clen / 256) as u8;
    out[113] = (clen % 256) as u8;
    proof {
        assert(magic@ =~= seq![0x55u8, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32]);
        assert(out@.subrange(0, 8) =~= seq![0x55u8, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32]);
        assert(out@.subrange(8, 56) =~= cert_priv_scalar@);
        assert(out@.subrange(56, 104) =~= acct_priv_scalar@);
    }
    let mut ci: usize = 0;
    while ci < clen
        invariant
            0 <= ci <= clen,
            clen == cert_chain_entries@.len(),
            1 <= clen <= 6144,
            out@.len() == 6258,
            out@.subrange(0, 8) =~= seq![0x55u8, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32],
            out@.subrange(8, 56) =~= cert_priv_scalar@,
            out@.subrange(56, 104) =~= acct_priv_scalar@,
            out@[104] == b104,
            out@[105] == b105,
            out@[106] == b106,
            out@[107] == b107,
            out@[108] == b108,
            out@[109] == b109,
            out@[110] == b110,
            out@[111] == b111,
            out@[112] == (clen / 256) as u8,
            out@[113] == (clen % 256) as u8,
            forall|k: int| 0 <= k < ci ==> (#[trigger] out@[114 + k]) == cert_chain_entries@[k],
        decreases clen - ci,
    {
        out[114 + ci] = cert_chain_entries[ci];
        ci += 1;
    }
    let total = 114 + clen;
    proof {
        assert(out@.subrange(0, 8) =~= seq![0x55u8, 0x57, 0x53, 0x54, 0x4c, 0x53, 0x30, 0x32]);
        assert(out@.subrange(8, 56) =~= cert_priv_scalar@);
        assert(out@.subrange(56, 104) =~= acct_priv_scalar@);
        assert((out@[104] as u64) == ((not_after_unix_secs >> 56u64) & 0xffu64));
        assert((out@[105] as u64) == ((not_after_unix_secs >> 48u64) & 0xffu64));
        assert((out@[106] as u64) == ((not_after_unix_secs >> 40u64) & 0xffu64));
        assert((out@[107] as u64) == ((not_after_unix_secs >> 32u64) & 0xffu64));
        assert((out@[108] as u64) == ((not_after_unix_secs >> 24u64) & 0xffu64));
        assert((out@[109] as u64) == ((not_after_unix_secs >> 16u64) & 0xffu64));
        assert((out@[110] as u64) == ((not_after_unix_secs >> 8u64) & 0xffu64));
        assert(((not_after_unix_secs >> 0u64) & 0xffu64) == (not_after_unix_secs & 0xffu64)) by (bit_vector);
        assert((out@[111] as u64) == (not_after_unix_secs & 0xffu64));
        assert((out@[112] as int) == (clen as int) / 256);
        assert((out@[113] as int) == (clen as int) % 256);
        assert forall|k: int| 0 <= k < clen implies out@.subrange(114, total as int)[k] == cert_chain_entries@[k] by {
            assert(out@[114 + k] == cert_chain_entries@[k]);
        };
        assert(out@.subrange(114, total as int) =~= cert_chain_entries@);
    }
    Some(total)
}

/// Parse and validate a `UWSTLS02` (P-384) binary bundle in `buf`.
/// Disjoint layout (`[0..8]` magic, `[8..56]` cert key, `[56..104]` acct key,
/// `[104..112]` notAfter, `[112..114]` len, `[114..114+len]` cert chain) guarantees
/// the certificate chain never overlaps private scalar regions.
#[inline(never)]
pub fn parse_tls_secret_bundle_v2(buf: &[u8]) -> (res: Option<TlsSecretBundleHeaderV2>)
    ensures
        res matches Some(hdr) ==> hdr.wf(buf@.len() as int) && hdr.cert_chain_offset >= 114,
{
    // CT: prevent secret-dependent branch or compiler folding.
    if (uws_tls::aead::ct_barrier_u64(buf.len() as u64) as usize) < 115 {
        return None;
    }
    if buf[0] != 0x55
        || buf[1] != 0x57
        || buf[2] != 0x53
        || buf[3] != 0x54
        || buf[4] != 0x4c
        || buf[5] != 0x53
        || buf[6] != 0x30
        || buf[7] != 0x32
    {
        return None;
    }
    let clen = ((buf[112] as usize) * 256) + (buf[113] as usize);
    if clen == 0 || clen > 6144 || 114 + clen > buf.len() {
        return None;
    }
    let mut cert_priv = [0u8; 48];
    let mut acct_priv = [0u8; 48];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            buf@.len() >= 115,
        decreases 48 - i,
    {
        cert_priv[i] = buf[8 + i];
        acct_priv[i] = buf[56 + i];
        i += 1;
    }
    let not_after = ((buf[104] as u64) << 56)
        | ((buf[105] as u64) << 48)
        | ((buf[106] as u64) << 40)
        | ((buf[107] as u64) << 32)
        | ((buf[108] as u64) << 24)
        | ((buf[109] as u64) << 16)
        | ((buf[110] as u64) << 8)
        | (buf[111] as u64);

    Some(TlsSecretBundleHeaderV2 {
        cert_priv_scalar: cert_priv,
        acct_priv_scalar: acct_priv,
        not_after_unix_secs: not_after,
        cert_chain_offset: 114,
        cert_chain_len: clen,
    })
}

pub open spec fn spec_staging_tag() -> Seq<u8> {
    seq![0x28u8, 0x73, 0x74, 0x61, 0x67, 0x69, 0x6e, 0x67, 0x29] // "(staging)"
}

pub open spec fn spec_fake_le_tag() -> Seq<u8> {
    seq![0x66u8, 0x61, 0x6b, 0x65, 0x20, 0x6c, 0x65] // "fake le"
}

pub open spec fn spec_cert_entries_contain_staging_ca(entries: Seq<u8>) -> bool {
    spec_contains_ascii_case_insensitive(entries, spec_staging_tag())
        || spec_contains_ascii_case_insensitive(entries, spec_fake_le_tag())
}

/// Detect whether packed TLS 1.3 `CertificateEntry` DER bytes contain a Let's Encrypt
/// Staging CA subject/issuer marker (`"(STAGING)"` or `"Fake LE"`), enabling runtime
/// defense-in-depth rejection before writing to a production Secret Manager secret.
#[inline(never)]
pub fn cert_entries_contain_staging_ca(entries: &[u8]) -> (is_staging: bool)
    ensures
        is_staging <==> spec_cert_entries_contain_staging_ca(entries@),
{
    let staging_tag: [u8; 9] = [0x28, 0x73, 0x74, 0x61, 0x67, 0x69, 0x6e, 0x67, 0x29]; // "(staging)"
    let fake_le_tag: [u8; 7] = [0x66, 0x61, 0x6b, 0x65, 0x20, 0x6c, 0x65]; // "fake le"
    proof {
        assert(staging_tag@ =~= spec_staging_tag());
        assert(fake_le_tag@ =~= spec_fake_le_tag());
    }
    contains_ascii_case_insensitive(entries, &staging_tag)
        || contains_ascii_case_insensitive(entries, &fake_le_tag)
}

} // verus!
