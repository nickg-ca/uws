//! Hostname matching, pinned root anchors, and TLS 1.3 Certificate/CertificateVerify verifier.

use vstd::prelude::*;

use crate::p256::p256_ecdsa_verify_der;
use crate::read_u16_be;
use crate::read_u24_be;
use crate::sha256::sha256;

use super::der::*;
use super::rsa::*;
use crate::p384::verify_ecdsa::*;
use crate::sha384::*;

verus! {

#[cfg(verus_only)]
use crate::p256::{spec_ecdsa_p256_verify_der};
#[cfg(verus_only)]
use crate::sha256::{spec_sha256};

#[inline]
pub fn ascii_lower(b: u8) -> (r: u8)
    ensures
        r == spec_ascii_lower(b),
{
    if b >= b'A' && b <= b'Z' {
        b + 32
    } else {
        b
    }
}

/// Match a DNS SAN pattern (`exact.example.com` or `*.example.com`) against `host` (RFC 6125 §6.4.3).
#[inline(never)]
/// @ct_contract(id = X509DnsNameMatches, rdata_alt(host), len(pattern = 0..=16384, host = 1..=16384), ret = bool_u8_m3)
pub fn dns_name_matches(pattern: &[u8], host: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_dns_name_matches(pattern@, host@),
{
    let plen = pattern.len();
    let hlen = host.len();
    if plen == 0 || hlen == 0 {
        return false;
    }
    if pattern[0] == b'*' {
        if plen < 5
            || pattern[1] != b'.'
            || pattern[2] == b'.'
            || pattern[plen - 1] == b'.'
        {
            return false;
        }
        let mut p_idx: usize = 3;
        let mut has_inner_dot = false;
        while p_idx < plen - 1
            invariant_except_break
                !has_inner_dot,
            invariant
                3 <= p_idx <= plen - 1,
                plen == pattern@.len(),
                plen >= 5,
                forall|d: int| 2 < d < (p_idx as int) ==> #[trigger] pattern@[d] != 0x2eu8,
            ensures
                has_inner_dot ==> (2 < (p_idx as int) < plen - 1 && pattern@[p_idx as int] == 0x2eu8),
                !has_inner_dot ==> p_idx == plen - 1,
            decreases plen - 1 - p_idx,
        {
            if pattern[p_idx] == b'.' {
                has_inner_dot = true;
                break;
            }
            p_idx += 1;
        }
        if !has_inner_dot {
            return false;
        }
        let suffix_len = plen - 1;
        let mut dot_pos: usize = 0;
        let mut found_dot = false;
        while dot_pos < hlen
            invariant_except_break
                !found_dot,
            invariant
                0 <= dot_pos <= hlen,
                plen == pattern@.len(),
                hlen == host@.len(),
                plen >= 5,
                pattern@[0] == 0x2au8,
                suffix_len == plen - 1,
                forall|k: int|
                    0 <= k < (dot_pos as int) ==> (#[trigger] host@[k] != 0x2eu8 && host@[k] != 0x2au8),
            ensures
                found_dot ==> (dot_pos < hlen && host@[dot_pos as int] == 0x2eu8),
                !found_dot ==> dot_pos == hlen,
            decreases hlen - dot_pos,
        {
            if host[dot_pos] == b'*' {
                proof {
                    let d: int = (hlen as int) - (suffix_len as int);
                    if d >= 1
                        && host@[d] == 0x2eu8
                        && (forall|k: int|
                            0 <= k < d ==> (#[trigger] host@[k] != 0x2eu8 && host@[k] != 0x2au8))
                    {
                        if d < (dot_pos as int) {
                            assert(host@[d] != 0x2eu8);
                        }
                        assert((dot_pos as int) < d);
                        assert(host@[dot_pos as int] == 0x2au8);
                    }
                }
                return false;
            }
            if host[dot_pos] == b'.' {
                found_dot = true;
                break;
            }
            dot_pos += 1;
        }
        if !found_dot || dot_pos == 0 || hlen - dot_pos != suffix_len {
            proof {
                let d: int = (hlen as int) - (suffix_len as int);
                if d >= 1 {
                    if !found_dot {
                        assert(host@[d] != 0x2eu8);
                    } else if dot_pos == 0 {
                        assert(host@[0] == 0x2eu8);
                    } else if (dot_pos as int) < d {
                        assert(host@[dot_pos as int] == 0x2eu8);
                    } else {
                        assert(host@[d] != 0x2eu8);
                    }
                }
            }
            return false;
        }
        let mut j: usize = 0;
        while j < suffix_len
            invariant
                0 <= j <= suffix_len,
                suffix_len == plen - 1,
                dot_pos > 0,
                dot_pos + suffix_len == hlen,
                plen == pattern@.len(),
                hlen == host@.len(),
                host@[dot_pos as int] == 0x2eu8,
                forall|k: int|
                    0 <= k < (dot_pos as int) ==> (#[trigger] host@[k] != 0x2eu8 && host@[k] != 0x2au8),
                forall|k: int|
                    0 <= k < (j as int)
                        ==> spec_ascii_lower(#[trigger] pattern@.subrange(1, plen as int)[k])
                            == spec_ascii_lower(host@.subrange(dot_pos as int, hlen as int)[k]),
            decreases suffix_len - j,
        {
            if ascii_lower(pattern[1 + j]) != ascii_lower(host[dot_pos + j]) {
                proof {
                    let ps = pattern@.subrange(1, plen as int);
                    let hs = host@.subrange(dot_pos as int, hlen as int);
                    assert(ps[j as int] == pattern@[(1 + j) as int]);
                    assert(hs[j as int] == host@[(dot_pos + j) as int]);
                }
                return false;
            }
            proof {
                let ps = pattern@.subrange(1, plen as int);
                let hs = host@.subrange(dot_pos as int, hlen as int);
                assert(ps[j as int] == pattern@[(1 + j) as int]);
                assert(hs[j as int] == host@[(dot_pos + j) as int]);
            }
            j += 1;
        }
        return true;
    }
    if plen == hlen {
        let mut i: usize = 0;
        while i < plen
            invariant
                0 <= i <= plen,
                plen == pattern@.len(),
                plen == host@.len(),
                plen > 0,
                pattern@[0] != 0x2au8,
                forall|k: int|
                    0 <= k < (i as int)
                        ==> spec_ascii_lower(#[trigger] pattern@[k]) == spec_ascii_lower(host@[k]),
            decreases plen - i,
        {
            if ascii_lower(pattern[i]) != ascii_lower(host[i]) {
                proof {
                    assert(spec_ascii_lower(pattern@[i as int]) != spec_ascii_lower(host@[i as int]));
                }
                return false;
            }
            i += 1;
        }
        return true;
    }
    false
}

#[verifier::opaque]
pub open spec fn spec_san_matches_hostname_from(
    san_seq: Seq<u8>,
    cur: int,
    sni_host: Seq<u8>,
    matched: bool,
) -> bool
    decreases (if cur <= san_seq.len() { san_seq.len() - cur } else { 0 }),
{
    if cur == san_seq.len() {
        matched
    } else if cur < 0 || cur > san_seq.len() {
        false
    } else {
        match spec_der_read_tl(san_seq, cur) {
            None => false,
            Some((gn_tag, vstart, vend)) =>
                if vstart <= cur || vend < vstart || vend > san_seq.len() {
                    false
                } else {
                    let hit = matched
                        || (gn_tag == 0x82u8
                            && spec_dns_name_matches(san_seq.subrange(vstart, vend), sni_host));
                    spec_san_matches_hostname_from(san_seq, vend, sni_host, hit)
                },
        }
    }
}

pub open spec fn spec_san_matches_hostname(san_seq: Seq<u8>, sni_host: Seq<u8>) -> bool {
    spec_san_matches_hostname_from(san_seq, 0, sni_host, false)
}

/// Verify that `cert` is valid for `sni_host` strictly via X.509v3 `[3] Extensions`
/// `SubjectAltName` (`dNSName`, `[2] IMPLICIT IA5String`). Never scans `Subject` `CN` or raw `TBSCertificate`.
#[inline(never)]
/// @ct_contract(id = X509VerifyHostname, rdata_alt(sni_host), len(der = 0..=16384, sni_host = 1..=16384), ret = bool_u8_m3)
pub fn x509_verify_hostname(der: &[u8], cert: &X509CertParsed, sni_host: &[u8]) -> (ok: bool)
    requires
        cert.wf(der@.len() as int),
    ensures
        ok <==> (cert.has_san
            && sni_host@.len() > 0
            && spec_san_matches_hostname(
                der@.subrange(cert.san_start as int, cert.san_end as int),
                sni_host@,
            )),
{
    proof {
        reveal_with_fuel(spec_san_matches_hostname_from, 2);
    }
    if !cert.has_san || sni_host.len() == 0 {
        return false;
    }
    if cert.san_start > cert.san_end || cert.san_end > der.len() {
        return false;
    }
    let san_seq = &der[cert.san_start..cert.san_end];
    let n = san_seq.len();
    let mut cur: usize = 0;
    let mut matched = false;
    while cur < n
        invariant
            0 <= cur <= n,
            n == san_seq@.len(),
            cert.has_san,
            sni_host@.len() > 0,
            san_seq@ == der@.subrange(cert.san_start as int, cert.san_end as int),
            spec_san_matches_hostname(san_seq@, sni_host@)
                <==> spec_san_matches_hostname_from(san_seq@, cur as int, sni_host@, matched),
        decreases n - cur,
    {
        proof {
            reveal(spec_san_matches_hostname_from);
        }
        let (gn_tag, gn_len, gn_body) = match der_read_tl(san_seq, cur) {
            Some(t) => t,
            None => return false,
        };
        if gn_body + gn_len > n {
            return false;
        }
        if gn_tag == 0x82 && dns_name_matches(&san_seq[gn_body..gn_body + gn_len], sni_host) {
            matched = true;
        }
        cur = gn_body + gn_len;
    }
    proof {
        reveal(spec_san_matches_hostname_from);
    }
    matched
}

proof fn lemma_san_matches_hostname_from_exists(
    san_seq: Seq<u8>,
    cur: int,
    sni_host: Seq<u8>,
)
    requires
        0 <= cur <= san_seq.len(),
        spec_san_matches_hostname_from(san_seq, cur, sni_host, false),
    ensures
        exists|pos: int, vstart: int, vend: int|
            #![trigger spec_der_read_tl(san_seq, pos), san_seq.subrange(vstart, vend)]
            cur <= pos < vstart
                && vstart <= vend <= san_seq.len()
                && spec_der_read_tl(san_seq, pos) == Some((0x82u8, vstart, vend))
                && spec_dns_name_matches(san_seq.subrange(vstart, vend), sni_host),
    decreases san_seq.len() - cur,
{
    reveal(spec_san_matches_hostname_from);
    if cur < san_seq.len() {
        match spec_der_read_tl(san_seq, cur) {
            None => {},
            Some((gn_tag, vstart, vend)) => {
                if gn_tag == 0x82u8 && spec_dns_name_matches(san_seq.subrange(vstart, vend), sni_host)
                {
                    assert(spec_der_read_tl(san_seq, cur) == Some((0x82u8, vstart, vend)));
                    let _ = san_seq.subrange(vstart, vend);
                } else {
                    lemma_san_matches_hostname_from_exists(san_seq, vend, sni_host);
                }
            },
        }
    }
}

/// Soundness of `x509_verify_hostname`: acceptance implies `cert.has_san`, `sni_host.len() > 0`,
/// and existence of a valid ASN.1 `[2] dNSName` (`tag == 0x82`) TLV in `der[cert.san_start..cert.san_end]`
/// whose `IA5String` value matches `sni_host` under `spec_dns_name_matches`.
pub proof fn lemma_x509_verify_hostname_sound(
    der: Seq<u8>,
    cert: X509CertParsed,
    sni_host: Seq<u8>,
)
    requires
        cert.wf(der.len() as int),
        cert.has_san
            && sni_host.len() > 0
            && spec_san_matches_hostname(
                der.subrange(cert.san_start as int, cert.san_end as int),
                sni_host,
            ),
    ensures
        cert.has_san,
        sni_host.len() > 0,
        exists|pos: int, vstart: int, vend: int|
            #![trigger
                spec_der_read_tl(der.subrange(cert.san_start as int, cert.san_end as int), pos),
                der.subrange((cert.san_start as int) + vstart, (cert.san_start as int) + vend)
            ]
            0 <= pos < vstart
                && vstart <= vend <= (cert.san_end - cert.san_start) as int
                && spec_der_read_tl(
                    der.subrange(cert.san_start as int, cert.san_end as int),
                    pos,
                ) == Some((0x82u8, vstart, vend))
                && spec_dns_name_matches(
                    der.subrange(
                        (cert.san_start as int) + vstart,
                        (cert.san_start as int) + vend,
                    ),
                    sni_host,
                ),
{
    let san_seq = der.subrange(cert.san_start as int, cert.san_end as int);
    lemma_san_matches_hostname_from_exists(san_seq, 0, sni_host);
    let (pos, vstart, vend) = choose|pos: int, vstart: int, vend: int|
        #![trigger spec_der_read_tl(san_seq, pos), san_seq.subrange(vstart, vend)]
        0 <= pos < vstart
            && vstart <= vend <= san_seq.len()
            && spec_der_read_tl(san_seq, pos) == Some((0x82u8, vstart, vend))
            && spec_dns_name_matches(san_seq.subrange(vstart, vend), sni_host);
    assert(san_seq.subrange(vstart, vend)
        =~= der.subrange((cert.san_start as int) + vstart, (cert.san_start as int) + vend));
}

/// Non-CN theorem: `x509_verify_hostname` depends strictly on `cert.has_san` and
/// `der[cert.san_start..cert.san_end]` (the `SubjectAltName` extension) and is completely
/// invariant under arbitrary changes to `Subject` (`der[cert.subject_start..cert.subject_end]`).
pub proof fn lemma_x509_verify_hostname_ignores_subject(
    der1: Seq<u8>,
    der2: Seq<u8>,
    cert1: X509CertParsed,
    cert2: X509CertParsed,
    sni_host: Seq<u8>,
)
    requires
        cert1.wf(der1.len() as int),
        cert2.wf(der2.len() as int),
        cert1.has_san == cert2.has_san,
        der1.subrange(cert1.san_start as int, cert1.san_end as int)
            == der2.subrange(cert2.san_start as int, cert2.san_end as int),
    ensures
        (cert1.has_san
            && sni_host.len() > 0
            && spec_san_matches_hostname(
                der1.subrange(cert1.san_start as int, cert1.san_end as int),
                sni_host,
            ))
            <==> (cert2.has_san
                && sni_host.len() > 0
                && spec_san_matches_hostname(
                    der2.subrange(cert2.san_start as int, cert2.san_end as int),
                    sni_host,
                )),
        !cert1.has_san
            ==> !(cert1.has_san
                && sni_host.len() > 0
                && spec_san_matches_hostname(
                    der1.subrange(cert1.san_start as int, cert1.san_end as int),
                    sni_host,
                )),
{
}

/// Specification for cryptographic verification of `cert`'s `signatureValue` over
/// `cert_der[cert.tbs_start..cert.tbs_end]` under `issuer_pk`, bound directly to
/// `spec_sha256` and `spec_sha384`.
pub open spec fn spec_x509_verify_cert_sig(
    cert_der: Seq<u8>,
    cert: X509CertParsed,
    issuer_pk: X509PubKey,
) -> bool {
    let tbs = cert_der.subrange(cert.tbs_start as int, cert.tbs_end as int);
    let sig = cert_der.subrange(cert.sig_start as int, cert.sig_end as int);
    if cert.sig_alg == X509_SIG_ECDSA_SHA256 && issuer_pk.alg == X509_KEY_EC_P256 {
        spec_ecdsa_p256_verify_der(issuer_pk.p256@, spec_sha256(tbs), sig)
    } else if cert.sig_alg == X509_SIG_ECDSA_SHA384 && issuer_pk.alg == X509_KEY_EC_P384 {
        spec_ecdsa_p384_verify_der(issuer_pk.p384@, spec_sha384(tbs), sig)
    } else if cert.sig_alg == X509_SIG_RSA_PKCS1_SHA256 && issuer_pk.alg == X509_KEY_RSA {
        spec_rsa_pkcs1_v15_verify_sha256(
            issuer_pk.rsa_mod@.subrange(0, issuer_pk.rsa_mod_len as int),
            spec_sha256(tbs),
            sig,
        )
    } else if cert.sig_alg == X509_SIG_RSA_PKCS1_SHA384 && issuer_pk.alg == X509_KEY_RSA {
        spec_rsa_pkcs1_v15_verify_sha384(
            issuer_pk.rsa_mod@.subrange(0, issuer_pk.rsa_mod_len as int),
            spec_sha384(tbs),
            sig,
        )
    } else {
        false
    }
}

/// Verify the cryptographic signature on `child` using `issuer_key`.
pub fn x509_verify_cert_sig(
    child_der: &[u8],
    child: &X509CertParsed,
    issuer_key: &X509PubKey,
) -> (ok: bool)
    requires
        child.wf(child_der@.len() as int),
        issuer_key.wf(),
    ensures
        ok <==> spec_x509_verify_cert_sig(child_der@, *child, *issuer_key),
{
    if child.tbs_start > child.tbs_end
        || child.tbs_end > child_der.len()
        || child.sig_start > child.sig_end
        || child.sig_end > child_der.len()
    {
        return false;
    }
    let tbs = &child_der[child.tbs_start..child.tbs_end];
    let sig = &child_der[child.sig_start..child.sig_end];
    if child.sig_alg == X509_SIG_ECDSA_SHA256 && issuer_key.alg == X509_KEY_EC_P256 {
        let h = sha256(tbs);
        p256_ecdsa_verify_der(&issuer_key.p256, &h, sig)
    } else if child.sig_alg == X509_SIG_ECDSA_SHA384 && issuer_key.alg == X509_KEY_EC_P384 {
        let h = sha384(tbs);
        p384_ecdsa_verify_der(&issuer_key.p384, &h, sig)
    } else if child.sig_alg == X509_SIG_RSA_PKCS1_SHA256 && issuer_key.alg == X509_KEY_RSA {
        if issuer_key.rsa_mod_len > issuer_key.rsa_mod.len() {
            return false;
        }
        let h = sha256(tbs);
        rsa_pkcs1_v15_verify_sha256(&issuer_key.rsa_mod[..issuer_key.rsa_mod_len], &h, sig)
    } else if child.sig_alg == X509_SIG_RSA_PKCS1_SHA384 && issuer_key.alg == X509_KEY_RSA {
        if issuer_key.rsa_mod_len > issuer_key.rsa_mod.len() {
            return false;
        }
        let h = sha384(tbs);
        rsa_pkcs1_v15_verify_sha384(&issuer_key.rsa_mod[..issuer_key.rsa_mod_len], &h, sig)
    } else {
        false
    }
}

#[verifier::opaque]
pub open spec fn spec_gts_root_r1_subject_der() -> Seq<u8> {
    seq![
        0x30u8, 0x47, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x22, 0x30, 0x20, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x19, 0x47, 0x6f, 0x6f, 0x67,
        0x6c, 0x65, 0x20, 0x54, 0x72, 0x75, 0x73, 0x74, 0x20, 0x53, 0x65, 0x72, 0x76, 0x69, 0x63,
        0x65, 0x73, 0x20, 0x4c, 0x4c, 0x43, 0x31, 0x14, 0x30, 0x12, 0x06, 0x03, 0x55, 0x04, 0x03,
        0x13, 0x0b, 0x47, 0x54, 0x53, 0x20, 0x52, 0x6f, 0x6f, 0x74, 0x20, 0x52, 0x31,
    ]
}

/// Canonical ASN.1 DER `Subject` `Name` of Google Trust Services `GTS Root R1` (73 bytes).
pub fn gts_root_r1_subject_der() -> (out: [u8; 73])
    ensures
        out@ =~= spec_gts_root_r1_subject_der(),
        out@ == spec_gts_root_r1_subject_der(),
{
    proof {
        reveal(spec_gts_root_r1_subject_der);
    }
    [
        0x30, 0x47, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x22, 0x30, 0x20, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x19, 0x47, 0x6f, 0x6f, 0x67,
        0x6c, 0x65, 0x20, 0x54, 0x72, 0x75, 0x73, 0x74, 0x20, 0x53, 0x65, 0x72, 0x76, 0x69, 0x63,
        0x65, 0x73, 0x20, 0x4c, 0x4c, 0x43, 0x31, 0x14, 0x30, 0x12, 0x06, 0x03, 0x55, 0x04, 0x03,
        0x13, 0x0b, 0x47, 0x54, 0x53, 0x20, 0x52, 0x6f, 0x6f, 0x74, 0x20, 0x52, 0x31,
    ]
}

#[verifier::opaque]
pub open spec fn spec_zeros_65() -> [u8; 65] {
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0,
    ]
}

#[verifier::opaque]
pub open spec fn spec_zeros_97() -> [u8; 97] {
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0,
    ]
}

#[verifier::opaque]
pub open spec fn spec_zeros_512() -> [u8; 512] {
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]
}

proof fn lemma_zeros_65_eq()
    ensures
        forall|a: [u8; 65]|
            (forall|i: int| 0 <= i < 65 ==> a@[i] == 0u8)
                ==> (#[trigger] a@) == spec_zeros_65()@ && a == spec_zeros_65(),
{
    reveal(spec_zeros_65);
    assert forall|a: [u8; 65]| (forall|i: int| 0 <= i < 65 ==> a@[i] == 0u8) implies
        (#[trigger] a@) == spec_zeros_65()@ && a == spec_zeros_65()
    by {
        assert(a@ =~= spec_zeros_65()@);
        assert(a =~= spec_zeros_65());
    }
}

proof fn lemma_zeros_97_eq()
    ensures
        forall|a: [u8; 97]|
            (forall|i: int| 0 <= i < 97 ==> a@[i] == 0u8)
                ==> (#[trigger] a@) == spec_zeros_97()@ && a == spec_zeros_97(),
{
    reveal(spec_zeros_97);
    assert forall|a: [u8; 97]| (forall|i: int| 0 <= i < 97 ==> a@[i] == 0u8) implies
        (#[trigger] a@) == spec_zeros_97()@ && a == spec_zeros_97()
    by {
        assert(a@ =~= spec_zeros_97()@);
        assert(a =~= spec_zeros_97());
    }
}

#[verifier::rlimit(30)]
proof fn lemma_zeros_512_eq()
    ensures
        forall|a: [u8; 512]|
            (forall|i: int| 0 <= i < 512 ==> a@[i] == 0u8)
                ==> (#[trigger] a@) == spec_zeros_512()@ && a == spec_zeros_512(),
{
    reveal(spec_zeros_512);
    assert forall|a: [u8; 512]| (forall|i: int| 0 <= i < 512 ==> a@[i] == 0u8) implies
        (#[trigger] a@) == spec_zeros_512()@ && a == spec_zeros_512()
    by {
        assert(a@ =~= spec_zeros_512()@);
        assert(a =~= spec_zeros_512());
    }
}

proof fn lemma_arr_97_match(sp: [u8; 97])
    ensures
        forall|a: [u8; 97]|
            (forall|i: int| 0 <= i < 97 ==> a@[i] == sp@[i])
                ==> (#[trigger] a@) == sp@ && a == sp,
{
    assert forall|a: [u8; 97]| (forall|i: int| 0 <= i < 97 ==> a@[i] == sp@[i]) implies
        (#[trigger] a@) == sp@ && a == sp
    by {
        assert(a@ =~= sp@);
        assert(a =~= sp);
    }
}

proof fn lemma_arr_512_match(sp: [u8; 512])
    ensures
        forall|a: [u8; 512]|
            (forall|i: int| 0 <= i < 512 ==> a@[i] == sp@[i])
                ==> (#[trigger] a@) == sp@ && a == sp,
{
    assert forall|a: [u8; 512]| (forall|i: int| 0 <= i < 512 ==> a@[i] == sp@[i]) implies
        (#[trigger] a@) == sp@ && a == sp
    by {
        assert(a@ =~= sp@);
        assert(a =~= sp);
    }
}

proof fn lemma_view_eq_implies_arr_eq()
    ensures
        forall|a: [u8; 65], b: [u8; 65]| (#[trigger] a@) == (#[trigger] b@) ==> a == b,
        forall|a: [u8; 97], b: [u8; 97]| (#[trigger] a@) == (#[trigger] b@) ==> a == b,
        forall|a: [u8; 512], b: [u8; 512]| (#[trigger] a@) == (#[trigger] b@) ==> a == b,
{
    assert forall|a: [u8; 65], b: [u8; 65]| (#[trigger] a@) == (#[trigger] b@) implies a == b by {
        assert(a =~= b);
    }
    assert forall|a: [u8; 97], b: [u8; 97]| (#[trigger] a@) == (#[trigger] b@) implies a == b by {
        assert(a =~= b);
    }
    assert forall|a: [u8; 512], b: [u8; 512]| (#[trigger] a@) == (#[trigger] b@) implies a == b by {
        assert(a =~= b);
    }
}

#[verifier::opaque]
pub open spec fn spec_gts_root_r1_pubkey() -> X509PubKey {
    X509PubKey {
        alg: X509_KEY_RSA,
        p256: spec_zeros_65(),
        p384: spec_zeros_97(),
        rsa_mod_len: 512,
        rsa_mod: [
            0xb6, 0x11, 0x02, 0x8b, 0x1e, 0xe3, 0xa1, 0x77, 0x9b, 0x3b, 0xdc, 0xbf, 0x94, 0x3e, 0xb7, 0x95,
            0xa7, 0x40, 0x3c, 0xa1, 0xfd, 0x82, 0xf9, 0x7d, 0x32, 0x06, 0x82, 0x71, 0xf6, 0xf6, 0x8c, 0x7f,
            0xfb, 0xe8, 0xdb, 0xbc, 0x6a, 0x2e, 0x97, 0x97, 0xa3, 0x8c, 0x4b, 0xf9, 0x2b, 0xf6, 0xb1, 0xf9,
            0xce, 0x84, 0x1d, 0xb1, 0xf9, 0xc5, 0x97, 0xde, 0xef, 0xb9, 0xf2, 0xa3, 0xe9, 0xbc, 0x12, 0x89,
            0x5e, 0xa7, 0xaa, 0x52, 0xab, 0xf8, 0x23, 0x27, 0xcb, 0xa4, 0xb1, 0x9c, 0x63, 0xdb, 0xd7, 0x99,
            0x7e, 0xf0, 0x0a, 0x5e, 0xeb, 0x68, 0xa6, 0xf4, 0xc6, 0x5a, 0x47, 0x0d, 0x4d, 0x10, 0x33, 0xe3,
            0x4e, 0xb1, 0x13, 0xa3, 0xc8, 0x18, 0x6c, 0x4b, 0xec, 0xfc, 0x09, 0x90, 0xdf, 0x9d, 0x64, 0x29,
            0x25, 0x23, 0x07, 0xa1, 0xb4, 0xd2, 0x3d, 0x2e, 0x60, 0xe0, 0xcf, 0xd2, 0x09, 0x87, 0xbb, 0xcd,
            0x48, 0xf0, 0x4d, 0xc2, 0xc2, 0x7a, 0x88, 0x8a, 0xbb, 0xba, 0xcf, 0x59, 0x19, 0xd6, 0xaf, 0x8f,
            0xb0, 0x07, 0xb0, 0x9e, 0x31, 0xf1, 0x82, 0xc1, 0xc0, 0xdf, 0x2e, 0xa6, 0x6d, 0x6c, 0x19, 0x0e,
            0xb5, 0xd8, 0x7e, 0x26, 0x1a, 0x45, 0x03, 0x3d, 0xb0, 0x79, 0xa4, 0x94, 0x28, 0xad, 0x0f, 0x7f,
            0x26, 0xe5, 0xa8, 0x08, 0xfe, 0x96, 0xe8, 0x3c, 0x68, 0x94, 0x53, 0xee, 0x83, 0x3a, 0x88, 0x2b,
            0x15, 0x96, 0x09, 0xb2, 0xe0, 0x7a, 0x8c, 0x2e, 0x75, 0xd6, 0x9c, 0xeb, 0xa7, 0x56, 0x64, 0x8f,
            0x96, 0x4f, 0x68, 0xae, 0x3d, 0x97, 0xc2, 0x84, 0x8f, 0xc0, 0xbc, 0x40, 0xc0, 0x0b, 0x5c, 0xbd,
            0xf6, 0x87, 0xb3, 0x35, 0x6c, 0xac, 0x18, 0x50, 0x7f, 0x84, 0xe0, 0x4c, 0xcd, 0x92, 0xd3, 0x20,
            0xe9, 0x33, 0xbc, 0x52, 0x99, 0xaf, 0x32, 0xb5, 0x29, 0xb3, 0x25, 0x2a, 0xb4, 0x48, 0xf9, 0x72,
            0xe1, 0xca, 0x64, 0xf7, 0xe6, 0x82, 0x10, 0x8d, 0xe8, 0x9d, 0xc2, 0x8a, 0x88, 0xfa, 0x38, 0x66,
            0x8a, 0xfc, 0x63, 0xf9, 0x01, 0xf9, 0x78, 0xfd, 0x7b, 0x5c, 0x77, 0xfa, 0x76, 0x87, 0xfa, 0xec,
            0xdf, 0xb1, 0x0e, 0x79, 0x95, 0x57, 0xb4, 0xbd, 0x26, 0xef, 0xd6, 0x01, 0xd1, 0xeb, 0x16, 0x0a,
            0xbb, 0x8e, 0x0b, 0xb5, 0xc5, 0xc5, 0x8a, 0x55, 0xab, 0xd3, 0xac, 0xea, 0x91, 0x4b, 0x29, 0xcc,
            0x19, 0xa4, 0x32, 0x25, 0x4e, 0x2a, 0xf1, 0x65, 0x44, 0xd0, 0x02, 0xce, 0xaa, 0xce, 0x49, 0xb4,
            0xea, 0x9f, 0x7c, 0x83, 0xb0, 0x40, 0x7b, 0xe7, 0x43, 0xab, 0xa7, 0x6c, 0xa3, 0x8f, 0x7d, 0x89,
            0x81, 0xfa, 0x4c, 0xa5, 0xff, 0xd5, 0x8e, 0xc3, 0xce, 0x4b, 0xe0, 0xb5, 0xd8, 0xb3, 0x8e, 0x45,
            0xcf, 0x76, 0xc0, 0xed, 0x40, 0x2b, 0xfd, 0x53, 0x0f, 0xb0, 0xa7, 0xd5, 0x3b, 0x0d, 0xb1, 0x8a,
            0xa2, 0x03, 0xde, 0x31, 0xad, 0xcc, 0x77, 0xea, 0x6f, 0x7b, 0x3e, 0xd6, 0xdf, 0x91, 0x22, 0x12,
            0xe6, 0xbe, 0xfa, 0xd8, 0x32, 0xfc, 0x10, 0x63, 0x14, 0x51, 0x72, 0xde, 0x5d, 0xd6, 0x16, 0x93,
            0xbd, 0x29, 0x68, 0x33, 0xef, 0x3a, 0x66, 0xec, 0x07, 0x8a, 0x26, 0xdf, 0x13, 0xd7, 0x57, 0x65,
            0x78, 0x27, 0xde, 0x5e, 0x49, 0x14, 0x00, 0xa2, 0x00, 0x7f, 0x9a, 0xa8, 0x21, 0xb6, 0xa9, 0xb1,
            0x95, 0xb0, 0xa5, 0xb9, 0x0d, 0x16, 0x11, 0xda, 0xc7, 0x6c, 0x48, 0x3c, 0x40, 0xe0, 0x7e, 0x0d,
            0x5a, 0xcd, 0x56, 0x3c, 0xd1, 0x97, 0x05, 0xb9, 0xcb, 0x4b, 0xed, 0x39, 0x4b, 0x9c, 0xc4, 0x3f,
            0xd2, 0x55, 0x13, 0x6e, 0x24, 0xb0, 0xd6, 0x71, 0xfa, 0xf4, 0xc1, 0xba, 0xcc, 0xed, 0x1b, 0xf5,
            0xfe, 0x81, 0x41, 0xd8, 0x00, 0x98, 0x3d, 0x3a, 0xc8, 0xae, 0x7a, 0x98, 0x37, 0x18, 0x05, 0x95,
        ],
        _pad: [0u8, 0, 0, 0, 0],
    }
}

/// Pinned Google Trust Services `GTS Root R1` RSA-4096 (`e = 65537`) public key.
#[verifier::rlimit(40)]
pub fn gts_root_r1_pubkey() -> (pk: X509PubKey)
    ensures
        pk.wf(),
        pk.p256@ == spec_gts_root_r1_pubkey().p256@,
        pk.p384@ == spec_gts_root_r1_pubkey().p384@,
        pk.rsa_mod@ == spec_gts_root_r1_pubkey().rsa_mod@,
        (pk.p256@ == spec_gts_root_r1_pubkey().p256@
            && pk.p384@ == spec_gts_root_r1_pubkey().p384@
            && pk.rsa_mod@ == spec_gts_root_r1_pubkey().rsa_mod@)
            ==> pk == spec_gts_root_r1_pubkey(),
{
    proof {
        reveal(spec_gts_root_r1_pubkey);
        lemma_zeros_65_eq();
        lemma_zeros_97_eq();
        lemma_arr_512_match(spec_gts_root_r1_pubkey().rsa_mod);
        lemma_view_eq_implies_arr_eq();
    }
    let pk = X509PubKey {
        alg: X509_KEY_RSA,
        p256: [0u8; 65],
        p384: [0u8; 97],
        rsa_mod_len: 512,
        rsa_mod: [
            0xb6, 0x11, 0x02, 0x8b, 0x1e, 0xe3, 0xa1, 0x77, 0x9b, 0x3b, 0xdc, 0xbf, 0x94, 0x3e, 0xb7, 0x95,
            0xa7, 0x40, 0x3c, 0xa1, 0xfd, 0x82, 0xf9, 0x7d, 0x32, 0x06, 0x82, 0x71, 0xf6, 0xf6, 0x8c, 0x7f,
            0xfb, 0xe8, 0xdb, 0xbc, 0x6a, 0x2e, 0x97, 0x97, 0xa3, 0x8c, 0x4b, 0xf9, 0x2b, 0xf6, 0xb1, 0xf9,
            0xce, 0x84, 0x1d, 0xb1, 0xf9, 0xc5, 0x97, 0xde, 0xef, 0xb9, 0xf2, 0xa3, 0xe9, 0xbc, 0x12, 0x89,
            0x5e, 0xa7, 0xaa, 0x52, 0xab, 0xf8, 0x23, 0x27, 0xcb, 0xa4, 0xb1, 0x9c, 0x63, 0xdb, 0xd7, 0x99,
            0x7e, 0xf0, 0x0a, 0x5e, 0xeb, 0x68, 0xa6, 0xf4, 0xc6, 0x5a, 0x47, 0x0d, 0x4d, 0x10, 0x33, 0xe3,
            0x4e, 0xb1, 0x13, 0xa3, 0xc8, 0x18, 0x6c, 0x4b, 0xec, 0xfc, 0x09, 0x90, 0xdf, 0x9d, 0x64, 0x29,
            0x25, 0x23, 0x07, 0xa1, 0xb4, 0xd2, 0x3d, 0x2e, 0x60, 0xe0, 0xcf, 0xd2, 0x09, 0x87, 0xbb, 0xcd,
            0x48, 0xf0, 0x4d, 0xc2, 0xc2, 0x7a, 0x88, 0x8a, 0xbb, 0xba, 0xcf, 0x59, 0x19, 0xd6, 0xaf, 0x8f,
            0xb0, 0x07, 0xb0, 0x9e, 0x31, 0xf1, 0x82, 0xc1, 0xc0, 0xdf, 0x2e, 0xa6, 0x6d, 0x6c, 0x19, 0x0e,
            0xb5, 0xd8, 0x7e, 0x26, 0x1a, 0x45, 0x03, 0x3d, 0xb0, 0x79, 0xa4, 0x94, 0x28, 0xad, 0x0f, 0x7f,
            0x26, 0xe5, 0xa8, 0x08, 0xfe, 0x96, 0xe8, 0x3c, 0x68, 0x94, 0x53, 0xee, 0x83, 0x3a, 0x88, 0x2b,
            0x15, 0x96, 0x09, 0xb2, 0xe0, 0x7a, 0x8c, 0x2e, 0x75, 0xd6, 0x9c, 0xeb, 0xa7, 0x56, 0x64, 0x8f,
            0x96, 0x4f, 0x68, 0xae, 0x3d, 0x97, 0xc2, 0x84, 0x8f, 0xc0, 0xbc, 0x40, 0xc0, 0x0b, 0x5c, 0xbd,
            0xf6, 0x87, 0xb3, 0x35, 0x6c, 0xac, 0x18, 0x50, 0x7f, 0x84, 0xe0, 0x4c, 0xcd, 0x92, 0xd3, 0x20,
            0xe9, 0x33, 0xbc, 0x52, 0x99, 0xaf, 0x32, 0xb5, 0x29, 0xb3, 0x25, 0x2a, 0xb4, 0x48, 0xf9, 0x72,
            0xe1, 0xca, 0x64, 0xf7, 0xe6, 0x82, 0x10, 0x8d, 0xe8, 0x9d, 0xc2, 0x8a, 0x88, 0xfa, 0x38, 0x66,
            0x8a, 0xfc, 0x63, 0xf9, 0x01, 0xf9, 0x78, 0xfd, 0x7b, 0x5c, 0x77, 0xfa, 0x76, 0x87, 0xfa, 0xec,
            0xdf, 0xb1, 0x0e, 0x79, 0x95, 0x57, 0xb4, 0xbd, 0x26, 0xef, 0xd6, 0x01, 0xd1, 0xeb, 0x16, 0x0a,
            0xbb, 0x8e, 0x0b, 0xb5, 0xc5, 0xc5, 0x8a, 0x55, 0xab, 0xd3, 0xac, 0xea, 0x91, 0x4b, 0x29, 0xcc,
            0x19, 0xa4, 0x32, 0x25, 0x4e, 0x2a, 0xf1, 0x65, 0x44, 0xd0, 0x02, 0xce, 0xaa, 0xce, 0x49, 0xb4,
            0xea, 0x9f, 0x7c, 0x83, 0xb0, 0x40, 0x7b, 0xe7, 0x43, 0xab, 0xa7, 0x6c, 0xa3, 0x8f, 0x7d, 0x89,
            0x81, 0xfa, 0x4c, 0xa5, 0xff, 0xd5, 0x8e, 0xc3, 0xce, 0x4b, 0xe0, 0xb5, 0xd8, 0xb3, 0x8e, 0x45,
            0xcf, 0x76, 0xc0, 0xed, 0x40, 0x2b, 0xfd, 0x53, 0x0f, 0xb0, 0xa7, 0xd5, 0x3b, 0x0d, 0xb1, 0x8a,
            0xa2, 0x03, 0xde, 0x31, 0xad, 0xcc, 0x77, 0xea, 0x6f, 0x7b, 0x3e, 0xd6, 0xdf, 0x91, 0x22, 0x12,
            0xe6, 0xbe, 0xfa, 0xd8, 0x32, 0xfc, 0x10, 0x63, 0x14, 0x51, 0x72, 0xde, 0x5d, 0xd6, 0x16, 0x93,
            0xbd, 0x29, 0x68, 0x33, 0xef, 0x3a, 0x66, 0xec, 0x07, 0x8a, 0x26, 0xdf, 0x13, 0xd7, 0x57, 0x65,
            0x78, 0x27, 0xde, 0x5e, 0x49, 0x14, 0x00, 0xa2, 0x00, 0x7f, 0x9a, 0xa8, 0x21, 0xb6, 0xa9, 0xb1,
            0x95, 0xb0, 0xa5, 0xb9, 0x0d, 0x16, 0x11, 0xda, 0xc7, 0x6c, 0x48, 0x3c, 0x40, 0xe0, 0x7e, 0x0d,
            0x5a, 0xcd, 0x56, 0x3c, 0xd1, 0x97, 0x05, 0xb9, 0xcb, 0x4b, 0xed, 0x39, 0x4b, 0x9c, 0xc4, 0x3f,
            0xd2, 0x55, 0x13, 0x6e, 0x24, 0xb0, 0xd6, 0x71, 0xfa, 0xf4, 0xc1, 0xba, 0xcc, 0xed, 0x1b, 0xf5,
            0xfe, 0x81, 0x41, 0xd8, 0x00, 0x98, 0x3d, 0x3a, 0xc8, 0xae, 0x7a, 0x98, 0x37, 0x18, 0x05, 0x95,
        ],
        _pad: [0u8, 0, 0, 0, 0],
    };
    pk
}

#[verifier::opaque]
pub open spec fn spec_gts_root_r4_subject_der() -> Seq<u8> {
    seq![
        0x30u8, 0x47, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x22, 0x30, 0x20, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x19, 0x47, 0x6f, 0x6f, 0x67,
        0x6c, 0x65, 0x20, 0x54, 0x72, 0x75, 0x73, 0x74, 0x20, 0x53, 0x65, 0x72, 0x76, 0x69, 0x63,
        0x65, 0x73, 0x20, 0x4c, 0x4c, 0x43, 0x31, 0x14, 0x30, 0x12, 0x06, 0x03, 0x55, 0x04, 0x03,
        0x13, 0x0b, 0x47, 0x54, 0x53, 0x20, 0x52, 0x6f, 0x6f, 0x74, 0x20, 0x52, 0x34,
    ]
}

/// Canonical ASN.1 DER `Subject` `Name` of Google Trust Services `GTS Root R4` (73 bytes).
pub fn gts_root_r4_subject_der() -> (out: [u8; 73])
    ensures
        out@ =~= spec_gts_root_r4_subject_der(),
        out@ == spec_gts_root_r4_subject_der(),
{
    proof {
        reveal(spec_gts_root_r4_subject_der);
    }
    [
        0x30, 0x47, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x22, 0x30, 0x20, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x19, 0x47, 0x6f, 0x6f, 0x67,
        0x6c, 0x65, 0x20, 0x54, 0x72, 0x75, 0x73, 0x74, 0x20, 0x53, 0x65, 0x72, 0x76, 0x69, 0x63,
        0x65, 0x73, 0x20, 0x4c, 0x4c, 0x43, 0x31, 0x14, 0x30, 0x12, 0x06, 0x03, 0x55, 0x04, 0x03,
        0x13, 0x0b, 0x47, 0x54, 0x53, 0x20, 0x52, 0x6f, 0x6f, 0x74, 0x20, 0x52, 0x34,
    ]
}

#[verifier::opaque]
pub open spec fn spec_gts_root_r4_pubkey() -> X509PubKey {
    X509PubKey {
        alg: X509_KEY_EC_P384,
        p256: spec_zeros_65(),
        p384: [
            0x04, 0xf3, 0x74, 0x73, 0xa7, 0x68, 0x8b, 0x60, 0xae, 0x43, 0xb8, 0x35, 0xc5, 0x81,
            0x30, 0x7b, 0x4b, 0x49, 0x9d, 0xfb, 0xc1, 0x61, 0xce, 0xe6, 0xde, 0x46, 0xbd, 0x6b,
            0xd5, 0x61, 0x18, 0x35, 0xae, 0x40, 0xdd, 0x73, 0xf7, 0x89, 0x91, 0x30, 0x5a, 0xeb,
            0x3c, 0xee, 0x85, 0x7c, 0xa2, 0x40, 0x76, 0x3b, 0xa9, 0xc6, 0xb8, 0x47, 0xd8, 0x2a,
            0xe7, 0x92, 0x91, 0x6a, 0x73, 0xe9, 0xb1, 0x72, 0x39, 0x9f, 0x29, 0x9f, 0xa2, 0x98,
            0xd3, 0x5f, 0x5e, 0x58, 0x86, 0x65, 0x0f, 0xa1, 0x84, 0x65, 0x06, 0xd1, 0xdc, 0x8b,
            0xc9, 0xc7, 0x73, 0xc8, 0x8c, 0x6a, 0x2f, 0xe5, 0xc4, 0xab, 0xd1, 0x1d, 0x8a,
        ],
        rsa_mod_len: 0,
        rsa_mod: spec_zeros_512(),
        _pad: [0u8, 0, 0, 0, 0],
    }
}

/// Pinned Google Trust Services `GTS Root R4` P-384 public key (`0x04 || X || Y`, 97 bytes).
#[verifier::rlimit(40)]
pub fn gts_root_r4_pubkey() -> (pk: X509PubKey)
    ensures
        pk.wf(),
        pk.p256@ == spec_gts_root_r4_pubkey().p256@,
        pk.p384@ == spec_gts_root_r4_pubkey().p384@,
        pk.rsa_mod@ == spec_gts_root_r4_pubkey().rsa_mod@,
        (pk.p256@ == spec_gts_root_r4_pubkey().p256@
            && pk.p384@ == spec_gts_root_r4_pubkey().p384@
            && pk.rsa_mod@ == spec_gts_root_r4_pubkey().rsa_mod@)
            ==> pk == spec_gts_root_r4_pubkey(),
{
    proof {
        reveal(spec_gts_root_r4_pubkey);
        lemma_zeros_65_eq();
        lemma_zeros_512_eq();
        lemma_arr_97_match(spec_gts_root_r4_pubkey().p384);
        lemma_view_eq_implies_arr_eq();
    }
    let pk = X509PubKey {
        alg: X509_KEY_EC_P384,
        p256: [0u8; 65],
        p384: [
            0x04, 0xf3, 0x74, 0x73, 0xa7, 0x68, 0x8b, 0x60, 0xae, 0x43, 0xb8, 0x35, 0xc5, 0x81,
            0x30, 0x7b, 0x4b, 0x49, 0x9d, 0xfb, 0xc1, 0x61, 0xce, 0xe6, 0xde, 0x46, 0xbd, 0x6b,
            0xd5, 0x61, 0x18, 0x35, 0xae, 0x40, 0xdd, 0x73, 0xf7, 0x89, 0x91, 0x30, 0x5a, 0xeb,
            0x3c, 0xee, 0x85, 0x7c, 0xa2, 0x40, 0x76, 0x3b, 0xa9, 0xc6, 0xb8, 0x47, 0xd8, 0x2a,
            0xe7, 0x92, 0x91, 0x6a, 0x73, 0xe9, 0xb1, 0x72, 0x39, 0x9f, 0x29, 0x9f, 0xa2, 0x98,
            0xd3, 0x5f, 0x5e, 0x58, 0x86, 0x65, 0x0f, 0xa1, 0x84, 0x65, 0x06, 0xd1, 0xdc, 0x8b,
            0xc9, 0xc7, 0x73, 0xc8, 0x8c, 0x6a, 0x2f, 0xe5, 0xc4, 0xab, 0xd1, 0x1d, 0x8a,
        ],
        rsa_mod_len: 0,
        rsa_mod: [0u8; 512],
        _pad: [0u8, 0, 0, 0, 0],
    };
    pk
}

#[verifier::opaque]
pub open spec fn spec_isrg_root_x1_subject_der() -> Seq<u8> {
    seq![
        0x30u8, 0x4f, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x29, 0x30, 0x27, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x20, 0x49, 0x6e, 0x74, 0x65,
        0x72, 0x6e, 0x65, 0x74, 0x20, 0x53, 0x65, 0x63, 0x75, 0x72, 0x69, 0x74, 0x79, 0x20, 0x52,
        0x65, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x31, 0x15,
        0x30, 0x13, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0c, 0x49, 0x53, 0x52, 0x47, 0x20, 0x52,
        0x6f, 0x6f, 0x74, 0x20, 0x58, 0x31,
    ]
}

/// Canonical ASN.1 DER `Subject` `Name` of Let's Encrypt `ISRG Root X1` (81 bytes).
pub fn isrg_root_x1_subject_der() -> (out: [u8; 81])
    ensures
        out@ =~= spec_isrg_root_x1_subject_der(),
        out@ == spec_isrg_root_x1_subject_der(),
{
    proof {
        reveal(spec_isrg_root_x1_subject_der);
    }
    [
        0x30, 0x4f, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x29, 0x30, 0x27, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x20, 0x49, 0x6e, 0x74, 0x65,
        0x72, 0x6e, 0x65, 0x74, 0x20, 0x53, 0x65, 0x63, 0x75, 0x72, 0x69, 0x74, 0x79, 0x20, 0x52,
        0x65, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x31, 0x15,
        0x30, 0x13, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0c, 0x49, 0x53, 0x52, 0x47, 0x20, 0x52,
        0x6f, 0x6f, 0x74, 0x20, 0x58, 0x31,
    ]
}

#[verifier::opaque]
pub open spec fn spec_isrg_root_x1_pubkey() -> X509PubKey {
    X509PubKey {
        alg: X509_KEY_RSA,
        p256: spec_zeros_65(),
        p384: spec_zeros_97(),
        rsa_mod_len: 512,
        rsa_mod: [
            0xad, 0xe8, 0x24, 0x73, 0xf4, 0x14, 0x37, 0xf3, 0x9b, 0x9e, 0x2b, 0x57, 0x28, 0x1c, 0x87, 0xbe,
            0xdc, 0xb7, 0xdf, 0x38, 0x90, 0x8c, 0x6e, 0x3c, 0xe6, 0x57, 0xa0, 0x78, 0xf7, 0x75, 0xc2, 0xa2,
            0xfe, 0xf5, 0x6a, 0x6e, 0xf6, 0x00, 0x4f, 0x28, 0xdb, 0xde, 0x68, 0x86, 0x6c, 0x44, 0x93, 0xb6,
            0xb1, 0x63, 0xfd, 0x14, 0x12, 0x6b, 0xbf, 0x1f, 0xd2, 0xea, 0x31, 0x9b, 0x21, 0x7e, 0xd1, 0x33,
            0x3c, 0xba, 0x48, 0xf5, 0xdd, 0x79, 0xdf, 0xb3, 0xb8, 0xff, 0x12, 0xf1, 0x21, 0x9a, 0x4b, 0xc1,
            0x8a, 0x86, 0x71, 0x69, 0x4a, 0x66, 0x66, 0x6c, 0x8f, 0x7e, 0x3c, 0x70, 0xbf, 0xad, 0x29, 0x22,
            0x06, 0xf3, 0xe4, 0xc0, 0xe6, 0x80, 0xae, 0xe2, 0x4b, 0x8f, 0xb7, 0x99, 0x7e, 0x94, 0x03, 0x9f,
            0xd3, 0x47, 0x97, 0x7c, 0x99, 0x48, 0x23, 0x53, 0xe8, 0x38, 0xae, 0x4f, 0x0a, 0x6f, 0x83, 0x2e,
            0xd1, 0x49, 0x57, 0x8c, 0x80, 0x74, 0xb6, 0xda, 0x2f, 0xd0, 0x38, 0x8d, 0x7b, 0x03, 0x70, 0x21,
            0x1b, 0x75, 0xf2, 0x30, 0x3c, 0xfa, 0x8f, 0xae, 0xdd, 0xda, 0x63, 0xab, 0xeb, 0x16, 0x4f, 0xc2,
            0x8e, 0x11, 0x4b, 0x7e, 0xcf, 0x0b, 0xe8, 0xff, 0xb5, 0x77, 0x2e, 0xf4, 0xb2, 0x7b, 0x4a, 0xe0,
            0x4c, 0x12, 0x25, 0x0c, 0x70, 0x8d, 0x03, 0x29, 0xa0, 0xe1, 0x53, 0x24, 0xec, 0x13, 0xd9, 0xee,
            0x19, 0xbf, 0x10, 0xb3, 0x4a, 0x8c, 0x3f, 0x89, 0xa3, 0x61, 0x51, 0xde, 0xac, 0x87, 0x07, 0x94,
            0xf4, 0x63, 0x71, 0xec, 0x2e, 0xe2, 0x6f, 0x5b, 0x98, 0x81, 0xe1, 0x89, 0x5c, 0x34, 0x79, 0x6c,
            0x76, 0xef, 0x3b, 0x90, 0x62, 0x79, 0xe6, 0xdb, 0xa4, 0x9a, 0x2f, 0x26, 0xc5, 0xd0, 0x10, 0xe1,
            0x0e, 0xde, 0xd9, 0x10, 0x8e, 0x16, 0xfb, 0xb7, 0xf7, 0xa8, 0xf7, 0xc7, 0xe5, 0x02, 0x07, 0x98,
            0x8f, 0x36, 0x08, 0x95, 0xe7, 0xe2, 0x37, 0x96, 0x0d, 0x36, 0x75, 0x9e, 0xfb, 0x0e, 0x72, 0xb1,
            0x1d, 0x9b, 0xbc, 0x03, 0xf9, 0x49, 0x05, 0xd8, 0x81, 0xdd, 0x05, 0xb4, 0x2a, 0xd6, 0x41, 0xe9,
            0xac, 0x01, 0x76, 0x95, 0x0a, 0x0f, 0xd8, 0xdf, 0xd5, 0xbd, 0x12, 0x1f, 0x35, 0x2f, 0x28, 0x17,
            0x6c, 0xd2, 0x98, 0xc1, 0xa8, 0x09, 0x64, 0x77, 0x6e, 0x47, 0x37, 0xba, 0xce, 0xac, 0x59, 0x5e,
            0x68, 0x9d, 0x7f, 0x72, 0xd6, 0x89, 0xc5, 0x06, 0x41, 0x29, 0x3e, 0x59, 0x3e, 0xdd, 0x26, 0xf5,
            0x24, 0xc9, 0x11, 0xa7, 0x5a, 0xa3, 0x4c, 0x40, 0x1f, 0x46, 0xa1, 0x99, 0xb5, 0xa7, 0x3a, 0x51,
            0x6e, 0x86, 0x3b, 0x9e, 0x7d, 0x72, 0xa7, 0x12, 0x05, 0x78, 0x59, 0xed, 0x3e, 0x51, 0x78, 0x15,
            0x0b, 0x03, 0x8f, 0x8d, 0xd0, 0x2f, 0x05, 0xb2, 0x3e, 0x7b, 0x4a, 0x1c, 0x4b, 0x73, 0x05, 0x12,
            0xfc, 0xc6, 0xea, 0xe0, 0x50, 0x13, 0x7c, 0x43, 0x93, 0x74, 0xb3, 0xca, 0x74, 0xe7, 0x8e, 0x1f,
            0x01, 0x08, 0xd0, 0x30, 0xd4, 0x5b, 0x71, 0x36, 0xb4, 0x07, 0xba, 0xc1, 0x30, 0x30, 0x5c, 0x48,
            0xb7, 0x82, 0x3b, 0x98, 0xa6, 0x7d, 0x60, 0x8a, 0xa2, 0xa3, 0x29, 0x82, 0xcc, 0xba, 0xbd, 0x83,
            0x04, 0x1b, 0xa2, 0x83, 0x03, 0x41, 0xa1, 0xd6, 0x05, 0xf1, 0x1b, 0xc2, 0xb6, 0xf0, 0xa8, 0x7c,
            0x86, 0x3b, 0x46, 0xa8, 0x48, 0x2a, 0x88, 0xdc, 0x76, 0x9a, 0x76, 0xbf, 0x1f, 0x6a, 0xa5, 0x3d,
            0x19, 0x8f, 0xeb, 0x38, 0xf3, 0x64, 0xde, 0xc8, 0x2b, 0x0d, 0x0a, 0x28, 0xff, 0xf7, 0xdb, 0xe2,
            0x15, 0x42, 0xd4, 0x22, 0xd0, 0x27, 0x5d, 0xe1, 0x79, 0xfe, 0x18, 0xe7, 0x70, 0x88, 0xad, 0x4e,
            0xe6, 0xd9, 0x8b, 0x3a, 0xc6, 0xdd, 0x27, 0x51, 0x6e, 0xff, 0xbc, 0x64, 0xf5, 0x33, 0x43, 0x4f,
        ],
        _pad: [0u8, 0, 0, 0, 0],
    }
}

/// Pinned Let's Encrypt `ISRG Root X1` RSA-4096 (`e = 65537`) public key.
#[verifier::rlimit(40)]
pub fn isrg_root_x1_pubkey() -> (pk: X509PubKey)
    ensures
        pk.wf(),
        pk.p256@ == spec_isrg_root_x1_pubkey().p256@,
        pk.p384@ == spec_isrg_root_x1_pubkey().p384@,
        pk.rsa_mod@ == spec_isrg_root_x1_pubkey().rsa_mod@,
        (pk.p256@ == spec_isrg_root_x1_pubkey().p256@
            && pk.p384@ == spec_isrg_root_x1_pubkey().p384@
            && pk.rsa_mod@ == spec_isrg_root_x1_pubkey().rsa_mod@)
            ==> pk == spec_isrg_root_x1_pubkey(),
{
    proof {
        reveal(spec_isrg_root_x1_pubkey);
        lemma_zeros_65_eq();
        lemma_zeros_97_eq();
        lemma_arr_512_match(spec_isrg_root_x1_pubkey().rsa_mod);
        lemma_view_eq_implies_arr_eq();
    }
    let pk = X509PubKey {
        alg: X509_KEY_RSA,
        p256: [0u8; 65],
        p384: [0u8; 97],
        rsa_mod_len: 512,
        rsa_mod: [
            0xad, 0xe8, 0x24, 0x73, 0xf4, 0x14, 0x37, 0xf3, 0x9b, 0x9e, 0x2b, 0x57, 0x28, 0x1c, 0x87, 0xbe,
            0xdc, 0xb7, 0xdf, 0x38, 0x90, 0x8c, 0x6e, 0x3c, 0xe6, 0x57, 0xa0, 0x78, 0xf7, 0x75, 0xc2, 0xa2,
            0xfe, 0xf5, 0x6a, 0x6e, 0xf6, 0x00, 0x4f, 0x28, 0xdb, 0xde, 0x68, 0x86, 0x6c, 0x44, 0x93, 0xb6,
            0xb1, 0x63, 0xfd, 0x14, 0x12, 0x6b, 0xbf, 0x1f, 0xd2, 0xea, 0x31, 0x9b, 0x21, 0x7e, 0xd1, 0x33,
            0x3c, 0xba, 0x48, 0xf5, 0xdd, 0x79, 0xdf, 0xb3, 0xb8, 0xff, 0x12, 0xf1, 0x21, 0x9a, 0x4b, 0xc1,
            0x8a, 0x86, 0x71, 0x69, 0x4a, 0x66, 0x66, 0x6c, 0x8f, 0x7e, 0x3c, 0x70, 0xbf, 0xad, 0x29, 0x22,
            0x06, 0xf3, 0xe4, 0xc0, 0xe6, 0x80, 0xae, 0xe2, 0x4b, 0x8f, 0xb7, 0x99, 0x7e, 0x94, 0x03, 0x9f,
            0xd3, 0x47, 0x97, 0x7c, 0x99, 0x48, 0x23, 0x53, 0xe8, 0x38, 0xae, 0x4f, 0x0a, 0x6f, 0x83, 0x2e,
            0xd1, 0x49, 0x57, 0x8c, 0x80, 0x74, 0xb6, 0xda, 0x2f, 0xd0, 0x38, 0x8d, 0x7b, 0x03, 0x70, 0x21,
            0x1b, 0x75, 0xf2, 0x30, 0x3c, 0xfa, 0x8f, 0xae, 0xdd, 0xda, 0x63, 0xab, 0xeb, 0x16, 0x4f, 0xc2,
            0x8e, 0x11, 0x4b, 0x7e, 0xcf, 0x0b, 0xe8, 0xff, 0xb5, 0x77, 0x2e, 0xf4, 0xb2, 0x7b, 0x4a, 0xe0,
            0x4c, 0x12, 0x25, 0x0c, 0x70, 0x8d, 0x03, 0x29, 0xa0, 0xe1, 0x53, 0x24, 0xec, 0x13, 0xd9, 0xee,
            0x19, 0xbf, 0x10, 0xb3, 0x4a, 0x8c, 0x3f, 0x89, 0xa3, 0x61, 0x51, 0xde, 0xac, 0x87, 0x07, 0x94,
            0xf4, 0x63, 0x71, 0xec, 0x2e, 0xe2, 0x6f, 0x5b, 0x98, 0x81, 0xe1, 0x89, 0x5c, 0x34, 0x79, 0x6c,
            0x76, 0xef, 0x3b, 0x90, 0x62, 0x79, 0xe6, 0xdb, 0xa4, 0x9a, 0x2f, 0x26, 0xc5, 0xd0, 0x10, 0xe1,
            0x0e, 0xde, 0xd9, 0x10, 0x8e, 0x16, 0xfb, 0xb7, 0xf7, 0xa8, 0xf7, 0xc7, 0xe5, 0x02, 0x07, 0x98,
            0x8f, 0x36, 0x08, 0x95, 0xe7, 0xe2, 0x37, 0x96, 0x0d, 0x36, 0x75, 0x9e, 0xfb, 0x0e, 0x72, 0xb1,
            0x1d, 0x9b, 0xbc, 0x03, 0xf9, 0x49, 0x05, 0xd8, 0x81, 0xdd, 0x05, 0xb4, 0x2a, 0xd6, 0x41, 0xe9,
            0xac, 0x01, 0x76, 0x95, 0x0a, 0x0f, 0xd8, 0xdf, 0xd5, 0xbd, 0x12, 0x1f, 0x35, 0x2f, 0x28, 0x17,
            0x6c, 0xd2, 0x98, 0xc1, 0xa8, 0x09, 0x64, 0x77, 0x6e, 0x47, 0x37, 0xba, 0xce, 0xac, 0x59, 0x5e,
            0x68, 0x9d, 0x7f, 0x72, 0xd6, 0x89, 0xc5, 0x06, 0x41, 0x29, 0x3e, 0x59, 0x3e, 0xdd, 0x26, 0xf5,
            0x24, 0xc9, 0x11, 0xa7, 0x5a, 0xa3, 0x4c, 0x40, 0x1f, 0x46, 0xa1, 0x99, 0xb5, 0xa7, 0x3a, 0x51,
            0x6e, 0x86, 0x3b, 0x9e, 0x7d, 0x72, 0xa7, 0x12, 0x05, 0x78, 0x59, 0xed, 0x3e, 0x51, 0x78, 0x15,
            0x0b, 0x03, 0x8f, 0x8d, 0xd0, 0x2f, 0x05, 0xb2, 0x3e, 0x7b, 0x4a, 0x1c, 0x4b, 0x73, 0x05, 0x12,
            0xfc, 0xc6, 0xea, 0xe0, 0x50, 0x13, 0x7c, 0x43, 0x93, 0x74, 0xb3, 0xca, 0x74, 0xe7, 0x8e, 0x1f,
            0x01, 0x08, 0xd0, 0x30, 0xd4, 0x5b, 0x71, 0x36, 0xb4, 0x07, 0xba, 0xc1, 0x30, 0x30, 0x5c, 0x48,
            0xb7, 0x82, 0x3b, 0x98, 0xa6, 0x7d, 0x60, 0x8a, 0xa2, 0xa3, 0x29, 0x82, 0xcc, 0xba, 0xbd, 0x83,
            0x04, 0x1b, 0xa2, 0x83, 0x03, 0x41, 0xa1, 0xd6, 0x05, 0xf1, 0x1b, 0xc2, 0xb6, 0xf0, 0xa8, 0x7c,
            0x86, 0x3b, 0x46, 0xa8, 0x48, 0x2a, 0x88, 0xdc, 0x76, 0x9a, 0x76, 0xbf, 0x1f, 0x6a, 0xa5, 0x3d,
            0x19, 0x8f, 0xeb, 0x38, 0xf3, 0x64, 0xde, 0xc8, 0x2b, 0x0d, 0x0a, 0x28, 0xff, 0xf7, 0xdb, 0xe2,
            0x15, 0x42, 0xd4, 0x22, 0xd0, 0x27, 0x5d, 0xe1, 0x79, 0xfe, 0x18, 0xe7, 0x70, 0x88, 0xad, 0x4e,
            0xe6, 0xd9, 0x8b, 0x3a, 0xc6, 0xdd, 0x27, 0x51, 0x6e, 0xff, 0xbc, 0x64, 0xf5, 0x33, 0x43, 0x4f,
        ],
        _pad: [0u8, 0, 0, 0, 0],
    };
    pk
}

#[verifier::opaque]
pub open spec fn spec_isrg_root_x2_subject_der() -> Seq<u8> {
    seq![
        0x30u8, 0x4f, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x29, 0x30, 0x27, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x20, 0x49, 0x6e, 0x74, 0x65,
        0x72, 0x6e, 0x65, 0x74, 0x20, 0x53, 0x65, 0x63, 0x75, 0x72, 0x69, 0x74, 0x79, 0x20, 0x52,
        0x65, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x31, 0x15,
        0x30, 0x13, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0c, 0x49, 0x53, 0x52, 0x47, 0x20, 0x52,
        0x6f, 0x6f, 0x74, 0x20, 0x58, 0x32,
    ]
}

/// Canonical ASN.1 DER `Subject` `Name` of Let's Encrypt `ISRG Root X2` (81 bytes).
pub fn isrg_root_x2_subject_der() -> (out: [u8; 81])
    ensures
        out@ =~= spec_isrg_root_x2_subject_der(),
        out@ == spec_isrg_root_x2_subject_der(),
{
    proof {
        reveal(spec_isrg_root_x2_subject_der);
    }
    [
        0x30, 0x4f, 0x31, 0x0b, 0x30, 0x09, 0x06, 0x03, 0x55, 0x04, 0x06, 0x13, 0x02, 0x55, 0x53,
        0x31, 0x29, 0x30, 0x27, 0x06, 0x03, 0x55, 0x04, 0x0a, 0x13, 0x20, 0x49, 0x6e, 0x74, 0x65,
        0x72, 0x6e, 0x65, 0x74, 0x20, 0x53, 0x65, 0x63, 0x75, 0x72, 0x69, 0x74, 0x79, 0x20, 0x52,
        0x65, 0x73, 0x65, 0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x31, 0x15,
        0x30, 0x13, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0c, 0x49, 0x53, 0x52, 0x47, 0x20, 0x52,
        0x6f, 0x6f, 0x74, 0x20, 0x58, 0x32,
    ]
}

#[verifier::opaque]
pub open spec fn spec_isrg_root_x2_pubkey() -> X509PubKey {
    X509PubKey {
        alg: X509_KEY_EC_P384,
        p256: spec_zeros_65(),
        p384: [
            0x04, 0xcd, 0x9b, 0xd5, 0x9f, 0x80, 0x83, 0x0a, 0xec, 0x09, 0x4a, 0xf3, 0x16, 0x4a,
            0x3e, 0x5c, 0xcf, 0x77, 0xac, 0xde, 0x67, 0x05, 0x0d, 0x1d, 0x07, 0xb6, 0xdc, 0x16,
            0xfb, 0x5a, 0x8b, 0x14, 0xdb, 0xe2, 0x71, 0x60, 0xc4, 0xba, 0x45, 0x95, 0x11, 0x89,
            0x8e, 0xea, 0x06, 0xdf, 0xf7, 0x2a, 0x16, 0x1c, 0xa4, 0xb9, 0xc5, 0xc5, 0x32, 0xe0,
            0x03, 0xe0, 0x1e, 0x82, 0x18, 0x38, 0x8b, 0xd7, 0x45, 0xd8, 0x0a, 0x6a, 0x6e, 0xe6,
            0x00, 0x77, 0xfb, 0x02, 0x51, 0x7d, 0x22, 0xd8, 0x0a, 0x6e, 0x9a, 0x5b, 0x77, 0xdf,
            0xf0, 0xfa, 0x41, 0xec, 0x39, 0xdc, 0x75, 0xca, 0x68, 0x07, 0x0c, 0x1f, 0xea,
        ],
        rsa_mod_len: 0,
        rsa_mod: spec_zeros_512(),
        _pad: [0u8, 0, 0, 0, 0],
    }
}

/// Pinned Let's Encrypt `ISRG Root X2` P-384 public key (`0x04 || X || Y`, 97 bytes).
#[verifier::rlimit(40)]
pub fn isrg_root_x2_pubkey() -> (pk: X509PubKey)
    ensures
        pk.wf(),
        pk.p256@ == spec_isrg_root_x2_pubkey().p256@,
        pk.p384@ == spec_isrg_root_x2_pubkey().p384@,
        pk.rsa_mod@ == spec_isrg_root_x2_pubkey().rsa_mod@,
        (pk.p256@ == spec_isrg_root_x2_pubkey().p256@
            && pk.p384@ == spec_isrg_root_x2_pubkey().p384@
            && pk.rsa_mod@ == spec_isrg_root_x2_pubkey().rsa_mod@)
            ==> pk == spec_isrg_root_x2_pubkey(),
{
    proof {
        reveal(spec_isrg_root_x2_pubkey);
        lemma_zeros_65_eq();
        lemma_zeros_512_eq();
        lemma_arr_97_match(spec_isrg_root_x2_pubkey().p384);
        lemma_view_eq_implies_arr_eq();
    }
    let pk = X509PubKey {
        alg: X509_KEY_EC_P384,
        p256: [0u8; 65],
        p384: [
            0x04, 0xcd, 0x9b, 0xd5, 0x9f, 0x80, 0x83, 0x0a, 0xec, 0x09, 0x4a, 0xf3, 0x16, 0x4a,
            0x3e, 0x5c, 0xcf, 0x77, 0xac, 0xde, 0x67, 0x05, 0x0d, 0x1d, 0x07, 0xb6, 0xdc, 0x16,
            0xfb, 0x5a, 0x8b, 0x14, 0xdb, 0xe2, 0x71, 0x60, 0xc4, 0xba, 0x45, 0x95, 0x11, 0x89,
            0x8e, 0xea, 0x06, 0xdf, 0xf7, 0x2a, 0x16, 0x1c, 0xa4, 0xb9, 0xc5, 0xc5, 0x32, 0xe0,
            0x03, 0xe0, 0x1e, 0x82, 0x18, 0x38, 0x8b, 0xd7, 0x45, 0xd8, 0x0a, 0x6a, 0x6e, 0xe6,
            0x00, 0x77, 0xfb, 0x02, 0x51, 0x7d, 0x22, 0xd8, 0x0a, 0x6e, 0x9a, 0x5b, 0x77, 0xdf,
            0xf0, 0xfa, 0x41, 0xec, 0x39, 0xdc, 0x75, 0xca, 0x68, 0x07, 0x0c, 0x1f, 0xea,
        ],
        rsa_mod_len: 0,
        rsa_mod: [0u8; 512],
        _pad: [0u8, 0, 0, 0, 0],
    };
    pk
}

/// Trust-anchor policy specification: `cert` is issued and cryptographically signed by a
/// pinned Root CA (`GTS Root R1`, `GTS Root R4`, `ISRG Root X1`, `ISRG Root X2`).
/// Under `cfg(any(test, feature = "test-helpers"))`, a self-signed `uws.test` certificate is
/// additionally accepted strictly when `sni_host == b"uws.test"`.
pub open spec fn spec_x509_is_signed_by_pinned_root(
    cert_der: Seq<u8>,
    cert: X509CertParsed,
    sni_host: Seq<u8>,
) -> bool {
    let issuer = cert_der.subrange(cert.issuer_start as int, cert.issuer_end as int);
    #[cfg(any(test, feature = "test-helpers"))]
    let subject = cert_der.subrange(cert.subject_start as int, cert.subject_end as int);
    let pinned = (issuer == spec_gts_root_r1_subject_der()
        && spec_x509_verify_cert_sig(cert_der, cert, spec_gts_root_r1_pubkey()))
        || (issuer == spec_gts_root_r4_subject_der()
            && spec_x509_verify_cert_sig(cert_der, cert, spec_gts_root_r4_pubkey()))
        || (issuer == spec_isrg_root_x1_subject_der()
            && spec_x509_verify_cert_sig(cert_der, cert, spec_isrg_root_x1_pubkey()))
        || (issuer == spec_isrg_root_x2_subject_der()
            && spec_x509_verify_cert_sig(cert_der, cert, spec_isrg_root_x2_pubkey()));
    #[cfg(any(test, feature = "test-helpers"))]
    {
        pinned
            || (sni_host == seq![0x75u8, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74]
                && issuer == subject
                && spec_x509_verify_cert_sig(cert_der, cert, cert.pub_key))
    }
    #[cfg(not(any(test, feature = "test-helpers")))]
    {
        let _ = sni_host;
        pinned
    }
}

/// Check if `cert` (`der`) is directly issued (`cert.issuer == root.subject`) and cryptographically
/// signed by a pinned Root CA (`GTS Root R1`, `GTS Root R4`, `ISRG Root X1`, `ISRG Root X2`).
/// Under `cfg(any(test, feature = "test-helpers"))`, a self-signed `uws.test` certificate is
/// additionally accepted strictly when `sni_host == b"uws.test"`.
#[inline(never)]
#[verifier::rlimit(80)]
pub fn x509_is_signed_by_pinned_root(
    der: &[u8],
    cert: &X509CertParsed,
    sni_host: &[u8],
) -> (ok: bool)
    requires
        cert.wf(der@.len() as int),
    ensures
        ok <==> spec_x509_is_signed_by_pinned_root(der@, *cert, sni_host@),
{
    if cert.issuer_start > cert.issuer_end
        || cert.issuer_end > der.len()
        || cert.subject_start > cert.subject_end
        || cert.subject_end > der.len()
    {
        return false;
    }
    let issuer = &der[cert.issuer_start..cert.issuer_end];

    let gts_r4_sub = gts_root_r4_subject_der();
    if slices_eq(issuer, &gts_r4_sub) {
        let gts_r4 = gts_root_r4_pubkey();
        if x509_verify_cert_sig(der, cert, &gts_r4) {
            return true;
        }
    }

    let gts_r1_sub = gts_root_r1_subject_der();
    if slices_eq(issuer, &gts_r1_sub) {
        let gts_r1 = gts_root_r1_pubkey();
        if x509_verify_cert_sig(der, cert, &gts_r1) {
            return true;
        }
    }

    let isrg_x2_sub = isrg_root_x2_subject_der();
    if slices_eq(issuer, &isrg_x2_sub) {
        let isrg_x2 = isrg_root_x2_pubkey();
        if x509_verify_cert_sig(der, cert, &isrg_x2) {
            return true;
        }
    }

    let isrg_x1_sub = isrg_root_x1_subject_der();
    if slices_eq(issuer, &isrg_x1_sub) {
        let isrg_x1 = isrg_root_x1_pubkey();
        if x509_verify_cert_sig(der, cert, &isrg_x1) {
            return true;
        }
    }

    proof {
        assert(issuer@ =~= der@.subrange(cert.issuer_start as int, cert.issuer_end as int));
    }

    #[cfg(not(any(test, feature = "test-helpers")))]
    let _ = sni_host;

    #[cfg(any(test, feature = "test-helpers"))]
    {
        let uws_test_host: [u8; 8] = [0x75, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74];
        let _subject = &der[cert.subject_start..cert.subject_end];
        proof {
            assert(uws_test_host@ =~= seq![0x75u8, 0x77, 0x73, 0x2e, 0x74, 0x65, 0x73, 0x74]);
            if sni_host@.len() == 8 {
                assert(sni_host@.subrange(0, 8) =~= sni_host@);
            }
            assert(_subject@ =~= der@.subrange(cert.subject_start as int, cert.subject_end as int));
        }
        if sni_host.len() == 8
            && slice_eq_at(sni_host, 0, &uws_test_host)
            && cert.issuer_end - cert.issuer_start == cert.subject_end - cert.subject_start
            && slices_eq_in_buf(
                der,
                cert.issuer_start,
                cert.subject_start,
                cert.issuer_end - cert.issuer_start,
            )
        {
            if x509_verify_cert_sig(der, cert, &cert.pub_key) {
                return true;
            }
        }
    }

    false
}

/// RFC 8446 §4.4.3 TLS 1.3 server `CertificateVerify` 130-byte signed message:
/// `0x20^64 || "TLS 1.3, server CertificateVerify\0" || th_cert`.
pub open spec fn spec_tls13_server_cv_message(th_cert: Seq<u8>) -> Seq<u8> {
    Seq::new(64, |_i: int| 0x20u8)
        + seq![
            0x54u8, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65, 0x72, 0x76, 0x65,
            0x72, 0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x65, 0x56,
            0x65, 0x72, 0x69, 0x66, 0x79, 0x00,
        ]
        + th_cert
}

/// RFC 8446 §4.4.3 TLS 1.3 server `CertificateVerify` signature verification predicate
/// under `leaf_pk` over `spec_tls13_server_cv_message(th_cert)`.
pub open spec fn spec_tls13_server_cv_valid(
    leaf_pk: X509PubKey,
    th_cert: Seq<u8>,
    cv_hs_body: Seq<u8>,
) -> bool {
    if cv_hs_body.len() < 4 {
        false
    } else if 4 + ((cv_hs_body[2] as int) * 256 + (cv_hs_body[3] as int)) != cv_hs_body.len() {
        false
    } else {
        let scheme: u16 = ((cv_hs_body[0] as u16) << 8u16) | (cv_hs_body[1] as u16);
        let msg = spec_tls13_server_cv_message(th_cert);
        let sig = cv_hs_body.subrange(4, cv_hs_body.len() as int);
        if scheme == 0x0403u16 && leaf_pk.alg == X509_KEY_EC_P256 {
            spec_ecdsa_p256_verify_der(leaf_pk.p256@, spec_sha256(msg), sig)
        } else if scheme == 0x0503u16 && leaf_pk.alg == X509_KEY_EC_P384 {
            spec_ecdsa_p384_verify_der(leaf_pk.p384@, spec_sha384(msg), sig)
        } else if scheme == 0x0804u16 && leaf_pk.alg == X509_KEY_RSA {
            spec_rsa_pss_sha256_verify(
                leaf_pk.rsa_mod@.subrange(0, leaf_pk.rsa_mod_len as int),
                spec_sha256(msg),
                sig,
            )
        } else {
            false
        }
    }
}

pub open spec fn spec_is_subslice_within(
    full: Seq<u8>,
    lo: int,
    hi: int,
    sub: Seq<u8>,
    s: int,
    e: int,
) -> bool {
    lo <= s < e && e <= hi && sub == full.subrange(s, e)
}

/// Complete X.509v3 certificate-chain & TLS 1.3 `CertificateVerify` witness predicate.
pub open spec fn spec_tls13_chain_witness_valid(
    cert_hs_body: Seq<u8>,
    cv_hs_body: Seq<u8>,
    th_cert: Seq<u8>,
    sni_host: Seq<u8>,
    now_unix: u64,
    ders: Seq<Seq<u8>>,
    certs: Seq<X509CertParsed>,
    allow_p256: bool,
) -> bool {
    &&& now_unix > 0
    &&& sni_host.len() > 0
    &&& cert_hs_body.len() >= 4
    &&& {
        let ctx_len = cert_hs_body[0] as int;
        let list_pos = 1 + ctx_len;
        &&& list_pos + 3 <= cert_hs_body.len()
        &&& {
            let list_len = (cert_hs_body[list_pos] as int) * 65536
                + (cert_hs_body[list_pos + 1] as int) * 256
                + (cert_hs_body[list_pos + 2] as int);
            let entries_start = list_pos + 3;
            let entries_end = entries_start + list_len;
            &&& list_len > 0
            &&& entries_end <= cert_hs_body.len()
            &&& 1 <= ders.len() <= 6
            &&& certs.len() == ders.len()
            &&& !certs[0].is_ca
            // Every parsed certificate in the chain is non-empty, well-formed, structurally sound,
            // and valid at `now_unix`
            &&& (forall|i: int|
                0 <= i < ders.len() ==> ({
                    let d = #[trigger] ders[i];
                    let c = certs[i];
                    d.len() > 0
                        && (exists|s: int, e: int|
                            #[trigger] spec_is_subslice_within(
                                cert_hs_body,
                                entries_start,
                                entries_end,
                                d,
                                s,
                                e,
                            ))
                        && c.wf(d.len() as int)
                        && spec_x509_cert_parsed_sound(d, c)
                        && c.not_before <= now_unix <= c.not_after
                }))
            // Leaf `certs[0]` key usage, EKU, SAN `dNSName` match, and TLS 1.3 CertificateVerify
            &&& (certs[0].has_key_usage ==> certs[0].ku_digital_sig)
            &&& (certs[0].has_eku ==> certs[0].eku_server_auth)
            &&& certs[0].has_san
            &&& spec_san_matches_hostname(
                ders[0].subrange(certs[0].san_start as int, certs[0].san_end as int),
                sni_host,
            )
            &&& spec_tls13_server_cv_valid(certs[0].pub_key, th_cert, cv_hs_body)
            // Every intermediate `certs[j]` (`1 <= j < certs.len()`) satisfies CA, pathLenConstraint,
            // keyCertSign, EKU, validity window, Subject==child.Issuer, and signature over `child.tbs`
            &&& (forall|j: int|
                1 <= j < certs.len() ==> ({
                    let child_der = ders[j - 1];
                    let child = certs[j - 1];
                    let ca_der = ders[j];
                    let ca = #[trigger] certs[j];
                    ca.is_ca
                        && (!allow_p256 ==> ca.pub_key.alg != X509_KEY_EC_P256)
                        && (ca.has_path_len ==> (j - 1) <= (ca.path_len as int))
                        && (ca.has_key_usage ==> ca.ku_key_cert_sign)
                        && (ca.has_eku ==> ca.eku_server_auth)
                        && ca.not_before <= now_unix <= ca.not_after
                        && child_der.subrange(child.issuer_start as int, child.issuer_end as int)
                            == ca_der.subrange(ca.subject_start as int, ca.subject_end as int)
                        && spec_x509_verify_cert_sig(child_der, child, ca.pub_key)
                }))
            // Chain anchor `certs[certs.len() - 1]` is signed by a pinned Root CA (or `uws.test` self-signed)
            &&& spec_x509_is_signed_by_pinned_root(
                ders[ders.len() - 1],
                certs[certs.len() - 1],
                sni_host,
            )
        }
    }
}

/// End-to-end policy soundness specification for `verify_tls13_server_cert_and_cv`.
pub open spec fn spec_tls13_cert_chain_and_cv_sound(
    cert_hs_body: Seq<u8>,
    cv_hs_body: Seq<u8>,
    th_cert: Seq<u8>,
    sni_host: Seq<u8>,
    now_unix: u64,
) -> bool {
    exists|ders: Seq<Seq<u8>>, certs: Seq<X509CertParsed>|
        #[trigger] spec_tls13_chain_witness_valid(
            cert_hs_body,
            cv_hs_body,
            th_cert,
            sni_host,
            now_unix,
            ders,
            certs,
            true,
        )
}

proof fn lemma_cv_input_eq_spec_msg(cv_input: Seq<u8>, cv_ctx: Seq<u8>, th_cert: Seq<u8>)
    requires
        cv_input.len() == 130,
        th_cert.len() == 32,
        cv_ctx
            == seq![
                0x54u8, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65, 0x72, 0x76,
                0x65, 0x72, 0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74,
                0x65, 0x56, 0x65, 0x72, 0x69, 0x66, 0x79,
            ],
        forall|k: int| 0 <= k < 64 ==> #[trigger] cv_input[k] == 0x20u8,
        forall|k: int| 0 <= k < 33 ==> cv_input[64 + k] == #[trigger] cv_ctx[k],
        cv_input[97] == 0x00u8,
        forall|k: int| 0 <= k < 32 ==> cv_input[98 + k] == #[trigger] th_cert[k],
    ensures
        cv_input == spec_tls13_server_cv_message(th_cert),
{
    let expected = spec_tls13_server_cv_message(th_cert);
    assert forall|k: int| 0 <= k < 130 implies #[trigger] cv_input[k] == expected[k] by {
        if k < 64 {
            assert(expected[k] == 0x20u8);
        } else if k < 97 {
            assert(cv_input[k] == cv_ctx[k - 64]);
        } else if k == 97 {
            assert(expected[97] == 0x00u8);
        } else {
            assert(cv_input[k] == th_cert[k - 98]);
        }
    }
    assert(cv_input =~= expected);
}

#[allow(clippy::type_complexity)]
#[inline(never)]
#[verifier::rlimit(20)]
fn parse_tls13_cert_list(
    cert_hs_body: &[u8],
    c_starts: &mut [usize; 7],
    c_ends: &mut [usize; 7],
) -> (res: (usize, Ghost<(usize, usize, usize, usize, usize)>))
    ensures
        res.0 <= 6,
        res.0 > 0 ==> ({
            let (ctx_len, list_pos, list_len, entries_start, entries_end) = res.1@;
            let clen = cert_hs_body@.len();
            clen >= 4
                && ctx_len == 0
                && ctx_len == cert_hs_body@[0] as usize
                && list_pos == 1 + ctx_len
                && list_pos + 3 <= clen
                && list_len as int
                    == (cert_hs_body@[list_pos as int] as int) * 65536
                        + (cert_hs_body@[(list_pos + 1) as int] as int) * 256
                        + (cert_hs_body@[(list_pos + 2) as int] as int)
                && entries_start == list_pos + 3
                && entries_end == entries_start + list_len
                && list_len > 0
                && entries_end == clen
                && (forall|k: int|
                    0 <= k < res.0
                        ==> entries_start <= #[trigger] final(c_starts)@[k]
                            && final(c_starts)@[k] < final(c_ends)@[k]
                            && final(c_ends)@[k] <= entries_end)
        }),
{
    let clen = cert_hs_body.len();
    if clen < 4 {
        return (0, Ghost((0, 0, 0, 0, 0)));
    }
    let ctx_len = cert_hs_body[0] as usize;
    if ctx_len != 0 {
        return (0, Ghost((0, 0, 0, 0, 0)));
    }
    let list_pos = 1 + ctx_len;
    let list_len = read_u24_be(cert_hs_body, list_pos);
    let entries_start = list_pos + 3;
    let entries_end = entries_start + list_len;
    if list_len == 0 || entries_end != clen {
        return (0, Ghost((0, 0, 0, 0, 0)));
    }
    c_starts[0] = 0;

    let mut n_certs: usize = 0;
    let mut pos = entries_start;

    while pos < entries_end && n_certs < 6
        invariant
            entries_start <= pos <= entries_end,
            entries_end <= clen,
            entries_end <= 0x0100_0102usize,
            clen == cert_hs_body@.len(),
            0 <= n_certs <= 6,
            forall|k: int|
                0 <= k < n_certs
                    ==> entries_start <= #[trigger] c_starts@[k]
                        && c_starts@[k] < c_ends@[k]
                        && c_ends@[k] <= entries_end,
        decreases entries_end - pos,
    {
        if pos + 5 > entries_end || pos + 5 > clen {
            return (0, Ghost((0, 0, 0, 0, 0)));
        }
        let dlen = read_u24_be(cert_hs_body, pos);
        let dstart = pos + 3;
        if dlen == 0 || dstart + dlen > entries_end {
            return (0, Ghost((0, 0, 0, 0, 0)));
        }
        let dend = dstart + dlen;
        if dend + 2 > entries_end || dend + 2 > clen {
            return (0, Ghost((0, 0, 0, 0, 0)));
        }
        let ext_len = read_u16_be(cert_hs_body, dend) as usize;
        let next_pos = dend + 2;
        if next_pos + ext_len > entries_end {
            return (0, Ghost((0, 0, 0, 0, 0)));
        }
        c_starts[n_certs] = dstart;
        c_ends[n_certs] = dend;
        n_certs += 1;
        pos = next_pos + ext_len;
    }

    if pos != entries_end {
        return (0, Ghost((0, 0, 0, 0, 0)));
    }

    (n_certs, Ghost((ctx_len, list_pos, list_len, entries_start, entries_end)))
}

#[inline(never)]
#[verifier::rlimit(20)]
fn verify_tls13_server_cv(
    pub_key: &X509PubKey,
    th_cert: &[u8; 32],
    cv_hs_body: &[u8],
) -> (ok: bool)
    ensures
        ok ==> spec_tls13_server_cv_valid(*pub_key, th_cert@, cv_hs_body@),
{
    if cv_hs_body.len() < 4 {
        return false;
    }
    let sig_scheme = read_u16_be(cv_hs_body, 0);
    let sig_len = read_u16_be(cv_hs_body, 2) as usize;
    if 4 + sig_len != cv_hs_body.len() {
        return false;
    }
    let cv_sig = &cv_hs_body[4..4 + sig_len];

    let mut cv_input = [0x20u8; 130];
    let cv_ctx: [u8; 33] = [
        0x54, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72,
        0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x65, 0x56, 0x65, 0x72,
        0x69, 0x66, 0x79,
    ];
    let mut cx: usize = 0;
    while cx < 33
        invariant
            0 <= cx <= 33,
            cv_input@.len() == 130,
            forall|k: int| 0 <= k < 64 ==> #[trigger] cv_input@[k] == 0x20u8,
            forall|k: int| 0 <= k < (cx as int) ==> cv_input@[64 + k] == #[trigger] cv_ctx@[k],
        decreases 33 - cx,
    {
        let ghost prev_in = cv_input@;
        cv_input[64 + cx] = cv_ctx[cx];
        proof {
            assert forall|k: int| 0 <= k < 64 implies #[trigger] cv_input@[k] == 0x20u8 by {
                assert(cv_input@[k] == prev_in[k]);
            }
            assert forall|k: int| 0 <= k < (cx + 1) as int implies
                cv_input@[64 + k] == #[trigger] cv_ctx@[k]
            by {
                if k < cx as int {
                    assert(cv_input@[64 + k] == prev_in[64 + k]);
                }
            }
        }
        cx += 1;
    }
    let ghost before_sep = cv_input@;
    cv_input[97] = 0x00;
    proof {
        assert forall|k: int| 0 <= k < 64 implies #[trigger] cv_input@[k] == 0x20u8 by {
            assert(cv_input@[k] == before_sep[k]);
        }
        assert forall|k: int| 0 <= k < 33 implies cv_input@[64 + k] == #[trigger] cv_ctx@[k] by {
            assert(cv_input@[64 + k] == before_sep[64 + k]);
        }
    }
    let mut ct: usize = 0;
    while ct < 32
        invariant
            0 <= ct <= 32,
            cv_input@.len() == 130,
            th_cert@.len() == 32,
            forall|k: int| 0 <= k < 64 ==> #[trigger] cv_input@[k] == 0x20u8,
            forall|k: int| 0 <= k < 33 ==> cv_input@[64 + k] == #[trigger] cv_ctx@[k],
            cv_input@[97] == 0x00u8,
            forall|k: int| 0 <= k < (ct as int) ==> cv_input@[98 + k] == #[trigger] th_cert@[k],
        decreases 32 - ct,
    {
        let ghost prev_in = cv_input@;
        cv_input[98 + ct] = th_cert[ct];
        proof {
            assert forall|k: int| 0 <= k < 64 implies #[trigger] cv_input@[k] == 0x20u8 by {
                assert(cv_input@[k] == prev_in[k]);
            }
            assert forall|k: int| 0 <= k < 33 implies
                cv_input@[64 + k] == #[trigger] cv_ctx@[k]
            by {
                assert(cv_input@[64 + k] == prev_in[64 + k]);
            }
            assert forall|k: int| 0 <= k < (ct + 1) as int implies
                cv_input@[98 + k] == #[trigger] th_cert@[k]
            by {
                if k < ct as int {
                    assert(cv_input@[98 + k] == prev_in[98 + k]);
                }
            }
        }
        ct += 1;
    }
    proof {
        assert(cv_ctx@
            =~= seq![
                0x54u8, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65, 0x72, 0x76,
                0x65, 0x72, 0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74,
                0x65, 0x56, 0x65, 0x72, 0x69, 0x66, 0x79,
            ]);
        lemma_cv_input_eq_spec_msg(cv_input@, cv_ctx@, th_cert@);
    }

    let cv_ok = if sig_scheme == 0x0403 && pub_key.alg == X509_KEY_EC_P256 {
        let h = sha256(&cv_input);
        p256_ecdsa_verify_der(&pub_key.p256, &h, cv_sig)
    } else if sig_scheme == 0x0503 && pub_key.alg == X509_KEY_EC_P384 {
        let h = sha384(&cv_input);
        p384_ecdsa_verify_der(&pub_key.p384, &h, cv_sig)
    } else if sig_scheme == 0x0804 && pub_key.alg == X509_KEY_RSA {
        if pub_key.rsa_mod_len > pub_key.rsa_mod.len() {
            return false;
        }
        let h = sha256(&cv_input);
        rsa_pss_sha256_verify(&pub_key.rsa_mod[..pub_key.rsa_mod_len], &h, cv_sig)
    } else {
        false
    };
    if !cv_ok {
        return false;
    }
    proof {
        assert(cv_sig@ == cv_hs_body@.subrange(4, cv_hs_body@.len() as int));
        assert(spec_tls13_server_cv_valid(*pub_key, th_cert@, cv_hs_body@));
    }
    true
}

/// Monotonicity of `spec_tls13_chain_witness_valid` in `allow_p256`:
/// any chain accepted under `allow_p256` is also accepted under `true`.
proof fn lemma_chain_witness_weaken_p256(
    cert_hs_body: Seq<u8>,
    cv_hs_body: Seq<u8>,
    th_cert: Seq<u8>,
    sni_host: Seq<u8>,
    now_unix: u64,
    ders: Seq<Seq<u8>>,
    certs: Seq<X509CertParsed>,
    allow_p256: bool,
)
    requires
        spec_tls13_chain_witness_valid(
            cert_hs_body,
            cv_hs_body,
            th_cert,
            sni_host,
            now_unix,
            ders,
            certs,
            allow_p256,
        ),
    ensures
        spec_tls13_chain_witness_valid(
            cert_hs_body,
            cv_hs_body,
            th_cert,
            sni_host,
            now_unix,
            ders,
            certs,
            true,
        ),
{
}

#[inline(never)]
#[verifier::rlimit(80)]
fn verify_tls13_cert_chain(
    cert_hs_body: &[u8],
    c_starts: &[usize; 7],
    c_ends: &[usize; 7],
    n_certs: usize,
    c0: &X509CertParsed,
    sni_host: &[u8],
    now_unix: u64,
    allow_p256: bool,
    Ghost(cv_hs_body): Ghost<Seq<u8>>,
    Ghost(th_cert): Ghost<Seq<u8>>,
    Ghost(list_meta): Ghost<(usize, usize, usize, usize, usize)>,
    Ghost(c0_der): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        0 < n_certs <= 6,
        now_unix > 0,
        sni_host@.len() > 0,
        cert_hs_body@.len() >= 4,
        list_meta.0 == cert_hs_body@[0] as usize,
        list_meta.1 == 1 + list_meta.0,
        list_meta.1 + 3 <= cert_hs_body@.len(),
        list_meta.2 as int
            == (cert_hs_body@[list_meta.1 as int] as int) * 65536
                + (cert_hs_body@[(list_meta.1 + 1) as int] as int) * 256
                + (cert_hs_body@[(list_meta.1 + 2) as int] as int),
        list_meta.3 == list_meta.1 + 3,
        list_meta.4 == list_meta.3 + list_meta.2,
        list_meta.2 > 0,
        list_meta.4 <= cert_hs_body@.len(),
        forall|k: int|
            0 <= k < n_certs
                ==> list_meta.3 <= #[trigger] c_starts@[k]
                    && c_starts@[k] < c_ends@[k]
                    && c_ends@[k] <= list_meta.4,
        c0_der == cert_hs_body@.subrange(c_starts@[0] as int, c_ends@[0] as int),
        c0_der.len() > 0,
        c0.wf(c0_der.len() as int),
        spec_x509_cert_parsed_sound(c0_der, *c0),
        c0.not_before <= now_unix <= c0.not_after,
        !c0.is_ca,
        c0.has_key_usage ==> c0.ku_digital_sig,
        c0.has_eku ==> c0.eku_server_auth,
        c0.has_san,
        spec_san_matches_hostname(c0_der.subrange(c0.san_start as int, c0.san_end as int), sni_host@),
        spec_tls13_server_cv_valid_policy(c0.pub_key, th_cert, cv_hs_body, allow_p256),
    ensures
        ok ==> spec_tls13_cert_chain_and_cv_sound_policy(
            cert_hs_body@,
            cv_hs_body,
            th_cert,
            sni_host@,
            now_unix,
            allow_p256,
        ),
{
    let clen = cert_hs_body.len();
    if n_certs == 0 || n_certs > 6 || clen < 4 {
        return false;
    }
    let ghost (ctx_len, list_pos, list_len, entries_start, entries_end) = list_meta;
    let ghost mut g_ders: Seq<Seq<u8>> = seq![c0_der];
    let ghost mut g_certs: Seq<X509CertParsed> = seq![*c0];
    proof {
        assert(spec_is_subslice_within(
            cert_hs_body@,
            entries_start as int,
            entries_end as int,
            c0_der,
            c_starts@[0] as int,
            c_ends@[0] as int,
        ));
        assert forall|i: int| 0 <= i < g_ders.len() implies ({
            let d = #[trigger] g_ders[i];
            let c = g_certs[i];
            d.len() > 0
                && (exists|s: int, e: int|
                    #[trigger] spec_is_subslice_within(
                        cert_hs_body@,
                        entries_start as int,
                        entries_end as int,
                        d,
                        s,
                        e,
                    ))
                && c.wf(d.len() as int)
                && spec_x509_cert_parsed_sound(d, c)
                && c.not_before <= now_unix <= c.not_after
        }) by {
            assert(i == 0);
            assert(g_ders[0] == c0_der);
            assert(g_certs[0] == *c0);
            assert(spec_is_subslice_within(
                cert_hs_body@,
                entries_start as int,
                entries_end as int,
                c0_der,
                c_starts@[0] as int,
                c_ends@[0] as int,
            ));
        }
    }
    let mut idx: usize = 0;
    let mut cur_parsed = *c0;
    while idx < n_certs
        invariant
            0 <= idx < n_certs,
            n_certs <= 6,
            now_unix > 0,
            sni_host@.len() > 0,
            clen >= 4,
            clen == cert_hs_body@.len(),
            ctx_len == cert_hs_body@[0] as usize,
            list_pos == 1 + ctx_len,
            list_pos + 3 <= clen,
            list_len as int
                == (cert_hs_body@[list_pos as int] as int) * 65536
                    + (cert_hs_body@[(list_pos + 1) as int] as int) * 256
                    + (cert_hs_body@[(list_pos + 2) as int] as int),
            entries_start == list_pos + 3,
            entries_end == entries_start + list_len,
            list_len > 0,
            entries_end <= clen,
            forall|k: int|
                0 <= k < n_certs
                    ==> entries_start <= #[trigger] c_starts@[k]
                        && c_starts@[k] < c_ends@[k]
                        && c_ends@[k] <= entries_end,
            g_ders.len() == (idx + 1) as nat,
            g_certs.len() == (idx + 1) as nat,
            g_ders[0] == c0_der,
            g_certs[0] == *c0,
            g_ders[idx as int]
                == cert_hs_body@.subrange(c_starts@[idx as int] as int, c_ends@[idx as int] as int),
            g_certs[idx as int] == cur_parsed,
            cur_parsed.wf((c_ends@[idx as int] - c_starts@[idx as int]) as int),
            (c0.has_key_usage ==> c0.ku_digital_sig),
            !c0.is_ca,
            (c0.has_eku ==> c0.eku_server_auth),
            c0.has_san,
            spec_san_matches_hostname(
                c0_der.subrange(c0.san_start as int, c0.san_end as int),
                sni_host@,
            ),
            spec_tls13_server_cv_valid_policy(c0.pub_key, th_cert, cv_hs_body, allow_p256),
            forall|i: int|
                0 <= i < g_ders.len() ==> ({
                    let d = #[trigger] g_ders[i];
                    let c = g_certs[i];
                    d.len() > 0
                        && (exists|s: int, e: int|
                            #[trigger] spec_is_subslice_within(
                                cert_hs_body@,
                                entries_start as int,
                                entries_end as int,
                                d,
                                s,
                                e,
                            ))
                        && c.wf(d.len() as int)
                        && spec_x509_cert_parsed_sound(d, c)
                        && c.not_before <= now_unix <= c.not_after
                }),
            forall|j: int|
                1 <= j < g_certs.len() ==> ({
                    let child_der = g_ders[j - 1];
                    let child = g_certs[j - 1];
                    let ca_der = g_ders[j];
                    let ca = #[trigger] g_certs[j];
                    ca.is_ca
                        && (!allow_p256 ==> ca.pub_key.alg != X509_KEY_EC_P256)
                        && (ca.has_path_len ==> (j - 1) <= (ca.path_len as int))
                        && (ca.has_key_usage ==> ca.ku_key_cert_sign)
                        && (ca.has_eku ==> ca.eku_server_auth)
                        && ca.not_before <= now_unix <= ca.not_after
                        && child_der.subrange(child.issuer_start as int, child.issuer_end as int)
                            == ca_der.subrange(ca.subject_start as int, ca.subject_end as int)
                        && spec_x509_verify_cert_sig(child_der, child, ca.pub_key)
                }),
        decreases n_certs - idx,
    {
        if idx >= 6 {
            return false;
        }
        let cur_s = c_starts[idx];
        let cur_e = c_ends[idx];
        if cur_s > cur_e || cur_e > clen {
            return false;
        }
        let cur_der = &cert_hs_body[cur_s..cur_e];
        if x509_is_signed_by_pinned_root(cur_der, &cur_parsed, sni_host) {
            proof {
                assert(cur_der@ == g_ders[idx as int]);
                assert((g_ders.len() - 1) == idx as int);
                assert(spec_tls13_chain_witness_valid(
                    cert_hs_body@,
                    cv_hs_body,
                    th_cert,
                    sni_host@,
                    now_unix,
                    g_ders,
                    g_certs,
                    allow_p256,
                ));
                lemma_chain_witness_weaken_p256(
                    cert_hs_body@,
                    cv_hs_body,
                    th_cert,
                    sni_host@,
                    now_unix,
                    g_ders,
                    g_certs,
                    allow_p256,
                );
                assert(spec_tls13_server_cv_valid_policy(
                    g_certs[0].pub_key,
                    th_cert,
                    cv_hs_body,
                    allow_p256,
                ));
            }
            return true;
        }
        if idx + 1 >= n_certs || idx + 1 >= 6 {
            return false;
        }
        let next_s = c_starts[idx + 1];
        let next_e = c_ends[idx + 1];
        if next_s > next_e || next_e > clen {
            return false;
        }
        let next_der = &cert_hs_body[next_s..next_e];
        let next_parsed = match x509_parse_cert(next_der) {
            Some(c) => c,
            None => return false,
        };
        if now_unix < next_parsed.not_before || now_unix > next_parsed.not_after {
            return false;
        }
        if !next_parsed.is_ca {
            return false;
        }
        if !allow_p256 && next_parsed.pub_key.alg == X509_KEY_EC_P256 {
            return false;
        }
        if next_parsed.has_path_len && (idx as u8) > next_parsed.path_len {
            return false;
        }
        if next_parsed.has_key_usage && !next_parsed.ku_key_cert_sign {
            return false;
        }
        if next_parsed.has_eku && !next_parsed.eku_server_auth {
            return false;
        }
        if cur_parsed.issuer_start > cur_parsed.issuer_end
            || cur_parsed.issuer_end > cur_der.len()
            || next_parsed.subject_start > next_parsed.subject_end
            || next_parsed.subject_end > next_der.len()
        {
            return false;
        }
        let _cur_issuer = &cur_der[cur_parsed.issuer_start..cur_parsed.issuer_end];
        let _next_subject = &next_der[next_parsed.subject_start..next_parsed.subject_end];
        let cur_iss_len = cur_parsed.issuer_end - cur_parsed.issuer_start;
        let next_sub_len = next_parsed.subject_end - next_parsed.subject_start;
        if cur_iss_len != next_sub_len
            || !slices_eq_in_buf(
                cert_hs_body,
                c_starts[idx] + cur_parsed.issuer_start,
                c_starts[idx + 1] + next_parsed.subject_start,
                cur_iss_len,
            )
        {
            return false;
        }
        proof {
            assert(_cur_issuer@ =~= cert_hs_body@.subrange(
                (c_starts@[idx as int] + cur_parsed.issuer_start) as int,
                (c_starts@[idx as int] + cur_parsed.issuer_end) as int,
            ));
            assert(_next_subject@ =~= cert_hs_body@.subrange(
                (c_starts@[(idx + 1) as int] + next_parsed.subject_start) as int,
                (c_starts@[(idx + 1) as int] + next_parsed.subject_end) as int,
            ));
        }
        if !x509_verify_cert_sig(cur_der, &cur_parsed, &next_parsed.pub_key) {
            return false;
        }
        proof {
            assert(spec_is_subslice_within(
                cert_hs_body@,
                entries_start as int,
                entries_end as int,
                next_der@,
                c_starts@[(idx + 1) as int] as int,
                c_ends@[(idx + 1) as int] as int,
            ));
            let prev_ders = g_ders;
            let prev_certs = g_certs;
            g_ders = g_ders.push(next_der@);
            g_certs = g_certs.push(next_parsed);
            assert forall|i: int| 0 <= i < g_ders.len() implies ({
                let d = #[trigger] g_ders[i];
                let c = g_certs[i];
                d.len() > 0
                    && (exists|s: int, e: int|
                        #[trigger] spec_is_subslice_within(
                            cert_hs_body@,
                            entries_start as int,
                            entries_end as int,
                            d,
                            s,
                            e,
                        ))
                    && c.wf(d.len() as int)
                    && spec_x509_cert_parsed_sound(d, c)
                    && c.not_before <= now_unix <= c.not_after
            }) by {
                if i < prev_ders.len() {
                    assert(g_ders[i] == prev_ders[i]);
                    assert(g_certs[i] == prev_certs[i]);
                }
            }
            assert forall|j: int| 1 <= j < g_certs.len() implies ({
                let child_der = g_ders[j - 1];
                let child = g_certs[j - 1];
                let ca_der = g_ders[j];
                let ca = #[trigger] g_certs[j];
                ca.is_ca
                    && (!allow_p256 ==> ca.pub_key.alg != X509_KEY_EC_P256)
                    && (ca.has_path_len ==> (j - 1) <= (ca.path_len as int))
                    && (ca.has_key_usage ==> ca.ku_key_cert_sign)
                    && (ca.has_eku ==> ca.eku_server_auth)
                    && ca.not_before <= now_unix <= ca.not_after
                    && child_der.subrange(child.issuer_start as int, child.issuer_end as int)
                        == ca_der.subrange(ca.subject_start as int, ca.subject_end as int)
                    && spec_x509_verify_cert_sig(child_der, child, ca.pub_key)
            }) by {
                if j < prev_certs.len() {
                    assert(g_ders[j - 1] == prev_ders[j - 1]);
                    assert(g_certs[j - 1] == prev_certs[j - 1]);
                    assert(g_ders[j] == prev_ders[j]);
                    assert(g_certs[j] == prev_certs[j]);
                } else {
                    assert(j - 1 == idx as int);
                    assert(g_ders[j - 1] == cur_der@);
                    assert(g_certs[j - 1] == cur_parsed);
                }
            }
        }
        cur_parsed = next_parsed;
        idx += 1;
    }
    false
}

/// Verify a TLS 1.3 server `Certificate` message body (`cert_hs_body`) and `CertificateVerify`
/// message body (`cv_hs_body`) against `sni_host`, transcript hash `th_cert`, and UTC Unix
/// clock `now_unix`:
/// 1. Fails closed when `now_unix == 0` (missing/uninitialized clock), strictly parses `cert[0]`,
///    enforces `not_before <= now_unix <= not_after`, enforces `KeyUsage` (`digitalSignature`) /
///    `ExtendedKeyUsage` (`serverAuth`) when present, and verifies `SubjectAltName` (`dNSName`)
///    matches `sni_host`.
/// 2. Verifies TLS 1.3 `CertificateVerify` (`0x0403` P-256, `0x0503` P-384, or `0x0804` RSA-PSS SHA-256)
///    over RFC 8446 §4.4.3 server context + `th_cert` using `cert[0]`'s public key.
/// 3. Walks up to 6 certificates in the X.509 chain up to a pinned OS-verifiable Root CA
///    (`GTS Root R1`/`R4`, `ISRG Root X1`/`X2`), checking `not_before <= now_unix <= not_after`,
///    `child.issuer == parent.subject`, `BasicConstraints` (`cA == TRUE` and `pathLenConstraint`),
///    `KeyUsage` (`keyCertSign`), and cryptographic signatures.
/// Policy-aware `CertificateVerify` predicate: when `allow_p256 == false`,
/// rejects P-256 leaf keys and `ecdsa_secp256r1_sha256` (`0x0403`).
pub open spec fn spec_tls13_server_cv_valid_policy(
    leaf_pk: X509PubKey,
    th_cert: Seq<u8>,
    cv_hs_body: Seq<u8>,
    allow_p256: bool,
) -> bool {
    spec_tls13_server_cv_valid(leaf_pk, th_cert, cv_hs_body)
        && (!allow_p256 ==> (
            leaf_pk.alg != X509_KEY_EC_P256
                && (((cv_hs_body[0] as u16) << 8u16) | (cv_hs_body[1] as u16)) != 0x0403u16
        ))
}

/// Policy-aware end-to-end soundness specification for `verify_tls13_server_cert_and_cv_policy`.
pub open spec fn spec_tls13_cert_chain_and_cv_sound_policy(
    cert_hs_body: Seq<u8>,
    cv_hs_body: Seq<u8>,
    th_cert: Seq<u8>,
    sni_host: Seq<u8>,
    now_unix: u64,
    allow_p256: bool,
) -> bool {
    spec_tls13_cert_chain_and_cv_sound(
        cert_hs_body,
        cv_hs_body,
        th_cert,
        sni_host,
        now_unix,
    )
        && exists|ders: Seq<Seq<u8>>, certs: Seq<X509CertParsed>|
            #[trigger] spec_tls13_chain_witness_valid(
                cert_hs_body,
                cv_hs_body,
                th_cert,
                sni_host,
                now_unix,
                ders,
                certs,
                allow_p256,
            )
            && spec_tls13_server_cv_valid_policy(
                certs[0].pub_key,
                th_cert,
                cv_hs_body,
                allow_p256,
            )
}

#[inline(never)]
#[verifier::rlimit(20)]
/// @ct_contract(id = X509VerifyServerCert, stack_win = 0x38, len(cert_hs_body = 4..=16384, cv_hs_body = 4..=16384), dae(sni_host, now_unix, allow_p256), ret = bool)
pub fn verify_tls13_server_cert_and_cv_policy(
    cert_hs_body: &[u8],
    sni_host: &[u8],
    th_cert: &[u8; 32],
    cv_hs_body: &[u8],
    now_unix: u64,
    allow_p256: bool,
) -> (ok: bool)
    ensures
        ok ==> spec_tls13_cert_chain_and_cv_sound_policy(
            cert_hs_body@,
            cv_hs_body@,
            th_cert@,
            sni_host@,
            now_unix,
            allow_p256,
        ),
{
    if now_unix == 0 {
        return false;
    }
    let clen = cert_hs_body.len();
    if clen < 4 {
        return false;
    }
    let mut c_starts: [usize; 7] = [0; 7];
    let mut c_ends: [usize; 7] = [0; 7];
    let (n_certs, Ghost(list_meta)) = parse_tls13_cert_list(cert_hs_body, &mut c_starts, &mut c_ends);
    if n_certs == 0 || n_certs > 6 {
        return false;
    }

    // 1. Parse leaf certificate `cert[0]` and validate SAN, validity window, and key usage
    let c0_s = c_starts[0];
    let c0_e = c_ends[0];
    if c0_s > c0_e || c0_e > clen {
        return false;
    }
    let c0_der = &cert_hs_body[c0_s..c0_e];
    let c0 = match x509_parse_cert(c0_der) {
        Some(c) => c,
        None => return false,
    };
    if c0.is_ca {
        return false;
    }
    if !allow_p256 && c0.pub_key.alg == X509_KEY_EC_P256 {
        return false;
    }
    if now_unix < c0.not_before || now_unix > c0.not_after {
        return false;
    }
    if c0.has_key_usage && !c0.ku_digital_sig {
        return false;
    }
    if c0.has_eku && !c0.eku_server_auth {
        return false;
    }
    if !x509_verify_hostname(c0_der, &c0, sni_host) {
        return false;
    }

    // 2. Verify TLS 1.3 `CertificateVerify` (`cv_hs_body`) using `c0.pub_key`
    if !verify_tls13_server_cv(&c0.pub_key, th_cert, cv_hs_body) {
        return false;
    }
    if !allow_p256 && (cv_hs_body.len() < 4 || read_u16_be(cv_hs_body, 0) == 0x0403) {
        return false;
    }

    // 3. Walk the X.509 certificate chain up to a pinned trusted Root CA (gating P-256 CAs by `allow_p256`)
    verify_tls13_cert_chain(
        cert_hs_body,
        &c_starts,
        &c_ends,
        n_certs,
        &c0,
        sni_host,
        now_unix,
        allow_p256,
        Ghost(cv_hs_body@),
        Ghost(th_cert@),
        Ghost(list_meta),
        Ghost(c0_der@),
    )
}

#[inline(never)]
#[verifier::rlimit(20)]
pub fn verify_tls13_server_cert_and_cv(
    cert_hs_body: &[u8],
    sni_host: &[u8],
    th_cert: &[u8; 32],
    cv_hs_body: &[u8],
    now_unix: u64,
) -> (ok: bool)
    ensures
        ok ==> spec_tls13_cert_chain_and_cv_sound(
            cert_hs_body@,
            cv_hs_body@,
            th_cert@,
            sni_host@,
            now_unix,
        ),
{
    verify_tls13_server_cert_and_cv_policy(
        cert_hs_body,
        sni_host,
        th_cert,
        cv_hs_body,
        now_unix,
        true,
    )
}


} // verus!
