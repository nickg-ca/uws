//! Strict structural RFC 5280 ASN.1 DER X.509v3 parser and UTC validity verifier.

use vstd::prelude::*;

use crate::read_u16_be;

verus! {


// ===========================================================================
// 4. Strict Structural RFC 5280 ASN.1 DER X.509v3 & UTC Validity Verifier
// ===========================================================================

pub open spec fn spec_is_leap_year(year: int) -> bool {
    (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)
}

pub open spec fn spec_days_in_month(year: int, mon: int) -> int {
    if mon == 1 || mon == 3 || mon == 5 || mon == 7 || mon == 8 || mon == 10 || mon == 12 {
        31
    } else if mon == 4 || mon == 6 || mon == 9 || mon == 11 {
        30
    } else if mon == 2 {
        if spec_is_leap_year(year) { 29 } else { 28 }
    } else {
        0
    }
}

/// Cumulative days in `year` prior to `1`-indexed month `mon` (`1 <= mon <= 12`).
pub open spec fn spec_days_before_month(year: int, mon: int) -> int
    decreases if mon > 1 { mon } else { 0 },
{
    if mon <= 1 {
        0
    } else {
        spec_days_before_month(year, mon - 1) + spec_days_in_month(year, mon - 1)
    }
}

/// Number of Gregorian leap years strictly in `1..year`.
pub open spec fn spec_leap_years_before(year: int) -> int {
    let y1 = year - 1;
    y1 / 4 - y1 / 100 + y1 / 400
}

/// Inductive step confirming `spec_leap_years_before(year) - spec_leap_years_before(1970)`
/// counts exact Gregorian leap years in `[1970, year)`.
pub proof fn lemma_leap_years_before_step(year: int)
    requires
        year >= 1,
    ensures
        spec_leap_years_before(year + 1)
            == spec_leap_years_before(year) + (if spec_is_leap_year(year) { 1int } else { 0int }),
{
    let y1 = year - 1;
    assert(year / 4 == y1 / 4 + (if year % 4 == 0 { 1int } else { 0int })) by (nonlinear_arith)
        requires
            y1 == year - 1 && y1 >= 0,
    ;
    assert(year / 100 == y1 / 100 + (if year % 100 == 0 { 1int } else { 0int }))
        by (nonlinear_arith)
        requires
            y1 == year - 1 && y1 >= 0,
    ;
    assert(year / 400 == y1 / 400 + (if year % 400 == 0 { 1int } else { 0int }))
        by (nonlinear_arith)
        requires
            y1 == year - 1 && y1 >= 0,
    ;
    assert(year % 400 == 0 ==> (year % 100 == 0 && year % 4 == 0)) by (nonlinear_arith);
    assert(year % 100 == 0 ==> year % 4 == 0) by (nonlinear_arith);
}

/// Textbook Gregorian UTC `(year, mon, day, hr, min, sec)` (`1970 <= year <= 9999`) to Unix epoch seconds.
pub open spec fn spec_civil_to_unix_secs(
    year: int,
    mon: int,
    day: int,
    hr: int,
    min: int,
    sec: int,
) -> Option<u64> {
    if 1970 <= year <= 9999
        && 1 <= mon <= 12
        && 1 <= day <= spec_days_in_month(year, mon)
        && 0 <= hr <= 23
        && 0 <= min <= 59
        && 0 <= sec <= 59
    {
        let days = (year - 1970) * 365
            + (spec_leap_years_before(year) - spec_leap_years_before(1970))
            + spec_days_before_month(year, mon)
            + (day - 1);
        Some((days * 86400 + hr * 3600 + min * 60 + sec) as u64)
    } else {
        None
    }
}

proof fn lemma_hinnant_eq_gregorian_days(year: u32, mon: u32, day: u32)
    requires
        1970 <= year <= 9999,
        1 <= mon <= 12,
        1 <= day <= spec_days_in_month(year as int, mon as int),
    ensures
        ({
            let y: int = if mon <= 2 { (year - 1) as int } else { year as int };
            let era: int = y / 400;
            let yoe: int = y - era * 400;
            let m_adj: int = if mon > 2 { (mon - 3) as int } else { (mon + 9) as int };
            let doy: int = (153 * m_adj + 2) / 5 + (day as int) - 1;
            let doe: int = yoe * 365 + yoe / 4 - yoe / 100 + doy;
            let days_0000: int = era * 146097 + doe;
            let greg_days: int = ((year as int) - 1970) * 365
                + (spec_leap_years_before(year as int) - spec_leap_years_before(1970))
                + spec_days_before_month(year as int, mon as int)
                + ((day as int) - 1);
            &&& 0 <= era <= 25
            &&& 0 <= yoe < 400
            &&& 0 <= doy <= 365
            &&& yoe * 365 + yoe / 4 >= yoe / 100
            &&& 0 <= doe <= 146096
            &&& 719468 <= days_0000 <= 3652424
            &&& days_0000 - 719468 == greg_days
        }),
{
    reveal_with_fuel(spec_days_before_month, 13);
    let yr = year as int;
    let mn = mon as int;
    let dy = day as int;
    let y: int = if mon <= 2 { yr - 1 } else { yr };
    let era: int = y / 400;
    let yoe: int = y - era * 400;
    assert(0 <= era <= 25 && 0 <= yoe < 400 && y == era * 400 + yoe) by (nonlinear_arith)
        requires
            1969 <= y <= 9999,
            era == y / 400,
            yoe == y - era * 400,
    ;
    assert(y / 4 == era * 100 + yoe / 4) by (nonlinear_arith)
        requires
            y == era * 400 + yoe && 0 <= yoe < 400,
    ;
    assert(y / 100 == era * 4 + yoe / 100) by (nonlinear_arith)
        requires
            y == era * 400 + yoe && 0 <= yoe < 400,
    ;
    assert(yoe * 365 + yoe / 4 >= yoe / 100) by (nonlinear_arith)
        requires
            0 <= yoe < 400,
    ;
    assert(era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100)
        == y * 365 + spec_leap_years_before(y + 1));
    assert(spec_leap_years_before(1970) == 477);
    let y1 = yr - 1;
    assert((yr - 1970) * 365 + (y1 / 4 - y1 / 100 + y1 / 400 - 477) >= 0) by (nonlinear_arith)
        requires
            1970 <= yr <= 9999,
            y1 == yr - 1,
    ;
    if mon > 2 {
        lemma_leap_years_before_step(yr);
    }
    if mon == 1 {
        assert(spec_days_before_month(yr, 1) == 0);
    } else if mon == 2 {
        assert(spec_days_before_month(yr, 2) == 31);
    } else if mon == 3 {
        assert(spec_days_before_month(yr, 3) == 31 + spec_days_in_month(yr, 2));
    } else if mon == 4 {
        assert(spec_days_before_month(yr, 4) == 62 + spec_days_in_month(yr, 2));
    } else if mon == 5 {
        assert(spec_days_before_month(yr, 5) == 92 + spec_days_in_month(yr, 2));
    } else if mon == 6 {
        assert(spec_days_before_month(yr, 6) == 123 + spec_days_in_month(yr, 2));
    } else if mon == 7 {
        assert(spec_days_before_month(yr, 7) == 153 + spec_days_in_month(yr, 2));
    } else if mon == 8 {
        assert(spec_days_before_month(yr, 8) == 184 + spec_days_in_month(yr, 2));
    } else if mon == 9 {
        assert(spec_days_before_month(yr, 9) == 215 + spec_days_in_month(yr, 2));
    } else if mon == 10 {
        assert(spec_days_before_month(yr, 10) == 245 + spec_days_in_month(yr, 2));
    } else if mon == 11 {
        assert(spec_days_before_month(yr, 11) == 276 + spec_days_in_month(yr, 2));
    } else {
        assert(mon == 12);
        assert(spec_days_before_month(yr, 12) == 306 + spec_days_in_month(yr, 2));
    }
    let _ = mn;
    let _ = dy;
}

pub fn is_leap_year(year: u32) -> (res: bool)
    ensures
        res == spec_is_leap_year(year as int),
{
    (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)
}

pub fn days_in_month(year: u32, mon: u32) -> (res: u32)
    ensures
        res as int == spec_days_in_month(year as int, mon as int),
{
    if mon == 1 || mon == 3 || mon == 5 || mon == 7 || mon == 8 || mon == 10 || mon == 12 {
        31
    } else if mon == 4 || mon == 6 || mon == 9 || mon == 11 {
        30
    } else if mon == 2 {
        if is_leap_year(year) { 29 } else { 28 }
    } else {
        0
    }
}

/// Convert validated UTC `(year, mon, day, hr, min, sec)` (`1970 <= year <= 9999`) to Unix seconds.
pub fn civil_to_unix_secs(
    year: u32,
    mon: u32,
    day: u32,
    hr: u32,
    min: u32,
    sec: u32,
) -> (res: Option<u64>)
    ensures
        res == spec_civil_to_unix_secs(
            year as int,
            mon as int,
            day as int,
            hr as int,
            min as int,
            sec as int,
        ),
{
    if year < 1970 || year > 9999 || mon < 1 || mon > 12 {
        return None;
    }
    let dim = days_in_month(year, mon);
    if day < 1 || day > dim || hr > 23 || min > 59 || sec > 59 {
        return None;
    }
    proof {
        lemma_hinnant_eq_gregorian_days(year, mon, day);
    }
    let y: u64 = if mon <= 2 {
        (year - 1) as u64
    } else {
        year as u64
    };
    let era: u64 = y / 400;
    let yoe: u64 = y - era * 400;
    let m_adj: u64 = if mon > 2 {
        (mon - 3) as u64
    } else {
        (mon + 9) as u64
    };
    let doy: u64 = (153 * m_adj + 2) / 5 + (day as u64) - 1;
    let doe: u64 = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days_0000: u64 = era * 146097 + doe;
    if days_0000 < 719468 {
        return None;
    }
    let unix_days: u64 = days_0000 - 719468;
    Some(unix_days * 86400 + (hr as u64) * 3600 + (min as u64) * 60 + (sec as u64))
}

pub open spec fn spec_parse_2digits(buf: Seq<u8>, off: int) -> Option<u32> {
    if off < 0 || off + 2 > buf.len() {
        None
    } else {
        let d0 = buf[off];
        let d1 = buf[off + 1];
        if d0 < 0x30u8 || d0 > 0x39u8 || d1 < 0x30u8 || d1 > 0x39u8 {
            None
        } else {
            Some((((d0 - 0x30u8) as int) * 10 + ((d1 - 0x30u8) as int)) as u32)
        }
    }
}

#[inline]
pub fn parse_2digits(buf: &[u8], off: usize) -> (res: Option<u32>)
    requires
        off + 2 <= buf@.len(),
    ensures
        res == spec_parse_2digits(buf@, off as int),
        res matches Some(v) ==> v <= 99,
{
    if off > buf.len() || buf.len() - off < 2 {
        return None;
    }
    let d0 = buf[off];
    let d1 = buf[off + 1];
    if d0 < b'0' || d0 > b'9' || d1 < b'0' || d1 > b'9' {
        return None;
    }
    Some(((d0 - b'0') as u32) * 10 + ((d1 - b'0') as u32))
}

/// Specification for reading a definite-length ASN.1 DER `[tag][length]` header at `buf[pos..]`,
/// returning `Some((tag, val_start, val_end))` (short form `< 0x80`, minimal 1-byte `0x81`, or minimal 2-byte `0x82`).
#[verifier::opaque]
pub open spec fn spec_der_read_tl(buf: Seq<u8>, pos: int) -> Option<(u8, int, int)> {
    if pos < 0 || buf.len() - pos < 2 {
        None
    } else {
        let tag = buf[pos];
        let b1 = buf[pos + 1];
        if b1 < 0x80u8 {
            let len = b1 as int;
            let body_pos = pos + 2;
            if body_pos + len > buf.len() {
                None
            } else {
                Some((tag, body_pos, body_pos + len))
            }
        } else if b1 == 0x81u8 {
            if buf.len() - pos < 3 {
                None
            } else {
                let len = buf[pos + 2] as int;
                let body_pos = pos + 3;
                if len < 0x80 || body_pos + len > buf.len() {
                    None
                } else {
                    Some((tag, body_pos, body_pos + len))
                }
            }
        } else if b1 == 0x82u8 {
            if buf.len() - pos < 4 {
                None
            } else {
                let len = (buf[pos + 2] as int) * 256 + (buf[pos + 3] as int);
                let body_pos = pos + 4;
                if len < 0x100 || body_pos + len > buf.len() {
                    None
                } else {
                    Some((tag, body_pos, body_pos + len))
                }
            }
        } else {
            None
        }
    }
}

#[inline(never)]
/// @ct_contract(id = X509DerReadTlInner, len(buf = 0..=16384), nonvol = smart(64), ret = sret_none(0, 8, 0), exit_pub(sret, 0..17), exit_pub(sret, 24..8), alt_exit_pub(sret, 0..8))
fn der_read_tl_inner(buf: &[u8], pos: usize) -> (res: Option<(u8, usize, usize)>)
    requires
        pos <= buf@.len(),
    ensures
        res matches Some((tag, len, body_pos)) ==> (
            pos < body_pos
            && body_pos + len <= buf@.len()
            && spec_der_read_tl(buf@, pos as int)
                == Some((tag, body_pos as int, (body_pos + len) as int))
        ),
        res is None <==> spec_der_read_tl(buf@, pos as int) is None,
{
    proof {
        reveal(spec_der_read_tl);
    }
    let total = buf.len();
    if pos > total || total - pos < 2 {
        return None;
    }
    let tag = buf[pos];
    let b1 = buf[pos + 1];
    if b1 < 0x80 {
        let len = b1 as usize;
        let body_pos = pos + 2;
        if len > total - body_pos {
            return None;
        }
        Some((tag, len, body_pos))
    } else if b1 == 0x81 {
        if total - pos < 3 {
            return None;
        }
        let len = buf[pos + 2] as usize;
        let body_pos = pos + 3;
        if len < 0x80 || len > total - body_pos {
            return None;
        }
        Some((tag, len, body_pos))
    } else if b1 == 0x82 {
        if total - pos < 4 {
            return None;
        }
        let len = read_u16_be(buf, pos + 2) as usize;
        let body_pos = pos + 4;
        if len < 0x100 || len > total - body_pos {
            return None;
        }
        Some((tag, len, body_pos))
    } else {
        None
    }
}

/// Read an ASN.1 DER `[tag][length]` header at `buf[pos..]`, returning `Some((tag, len, body_pos))`.
#[inline(always)]
pub fn der_read_tl(buf: &[u8], pos: usize) -> (res: Option<(u8, usize, usize)>)
    requires
        pos <= buf@.len(),
    ensures
        res matches Some((tag, len, body_pos)) ==> (
            pos < body_pos
            && body_pos + len <= buf@.len()
            && spec_der_read_tl(buf@, pos as int)
                == Some((tag, body_pos as int, (body_pos + len) as int))
        ),
        res is None <==> spec_der_read_tl(buf@, pos as int) is None,
{
    let (tag, len, body_pos) = match der_read_tl_inner(buf, pos) {
        Some(t) => t,
        None => return None,
    };
    if body_pos <= pos || body_pos > buf.len() || len > buf.len() - body_pos {
        return None;
    }
    Some((tag, len, body_pos))
}

/// Specification for RFC 5280 §4.1.2.5 `Time` (`UTCTime` `0x17` `YYMMDDHHMMSSZ` or
/// `GeneralizedTime` `0x18` `YYYYMMDDHHMMSSZ`) over `der[pos..limit]`.
#[verifier::opaque]
pub open spec fn spec_x509_parse_time(der: Seq<u8>, pos: int, limit: int) -> Option<(u64, int)> {
    match spec_der_read_tl(der, pos) {
        Some((tag, body, next)) =>
            if next > limit {
                None
            } else if tag == 0x17u8 {
                if next - body != 13 || der[body + 12] != 0x5au8 {
                    None
                } else {
                    match (
                        spec_parse_2digits(der, body),
                        spec_parse_2digits(der, body + 2),
                        spec_parse_2digits(der, body + 4),
                        spec_parse_2digits(der, body + 6),
                        spec_parse_2digits(der, body + 8),
                        spec_parse_2digits(der, body + 10),
                    ) {
                        (Some(yy), Some(mon), Some(day), Some(hr), Some(min), Some(sec)) => {
                            let year: int = if yy >= 50 { 1900 + (yy as int) } else { 2000 + (yy as int) };
                            match spec_civil_to_unix_secs(
                                year,
                                mon as int,
                                day as int,
                                hr as int,
                                min as int,
                                sec as int,
                            ) {
                                Some(ts) => Some((ts, next)),
                                None => None,
                            }
                        },
                        _ => None,
                    }
                }
            } else if tag == 0x18u8 {
                if next - body != 15 || der[body + 14] != 0x5au8 {
                    None
                } else {
                    match (
                        spec_parse_2digits(der, body),
                        spec_parse_2digits(der, body + 2),
                        spec_parse_2digits(der, body + 4),
                        spec_parse_2digits(der, body + 6),
                        spec_parse_2digits(der, body + 8),
                        spec_parse_2digits(der, body + 10),
                        spec_parse_2digits(der, body + 12),
                    ) {
                        (Some(yh), Some(yl), Some(mon), Some(day), Some(hr), Some(min), Some(sec)) => {
                            let year: int = (yh as int) * 100 + (yl as int);
                            match spec_civil_to_unix_secs(
                                year,
                                mon as int,
                                day as int,
                                hr as int,
                                min as int,
                                sec as int,
                            ) {
                                Some(ts) => Some((ts, next)),
                                None => None,
                            }
                        },
                        _ => None,
                    }
                }
            } else {
                None
            },
        None => None,
    }
}

/// Parse an RFC 5280 §4.1.2.5 `Time` (`UTCTime` tag `0x17` or `GeneralizedTime` tag `0x18`).
pub fn x509_parse_time(der: &[u8], pos: usize, limit: usize) -> (res: Option<(u64, usize)>)
    requires
        pos <= limit,
        limit <= der@.len(),
    ensures
        res matches Some((ts, next)) ==> (
            pos < next
            && next <= limit
            && spec_x509_parse_time(der@, pos as int, limit as int) == Some((ts, next as int))
        ),
        res is None <==> spec_x509_parse_time(der@, pos as int, limit as int) is None,
{
    proof {
        reveal(spec_x509_parse_time);
    }
    let _total = der.len();
    if pos > limit || limit > _total {
        return None;
    }
    let (tag, len, body) = match der_read_tl(der, pos) {
        Some(t) => t,
        None => return None,
    };
    if body + len > limit {
        return None;
    }
    let next = body + len;
    if tag == 0x17 {
        if len != 13 || der[body + 12] != b'Z' {
            return None;
        }
        let yy = match parse_2digits(der, body) {
            Some(v) => v,
            None => return None,
        };
        let year: u32 = if yy >= 50 { 1900 + yy } else { 2000 + yy };
        let mon = match parse_2digits(der, body + 2) {
            Some(v) => v,
            None => return None,
        };
        let day = match parse_2digits(der, body + 4) {
            Some(v) => v,
            None => return None,
        };
        let hr = match parse_2digits(der, body + 6) {
            Some(v) => v,
            None => return None,
        };
        let min = match parse_2digits(der, body + 8) {
            Some(v) => v,
            None => return None,
        };
        let sec = match parse_2digits(der, body + 10) {
            Some(v) => v,
            None => return None,
        };
        let ts = match civil_to_unix_secs(year, mon, day, hr, min, sec) {
            Some(t) => t,
            None => return None,
        };
        Some((ts, next))
    } else if tag == 0x18 {
        if len != 15 || der[body + 14] != b'Z' {
            return None;
        }
        let yh = match parse_2digits(der, body) {
            Some(v) => v,
            None => return None,
        };
        let yl = match parse_2digits(der, body + 2) {
            Some(v) => v,
            None => return None,
        };
        let year: u32 = yh * 100 + yl;
        let mon = match parse_2digits(der, body + 4) {
            Some(v) => v,
            None => return None,
        };
        let day = match parse_2digits(der, body + 6) {
            Some(v) => v,
            None => return None,
        };
        let hr = match parse_2digits(der, body + 8) {
            Some(v) => v,
            None => return None,
        };
        let min = match parse_2digits(der, body + 10) {
            Some(v) => v,
            None => return None,
        };
        let sec = match parse_2digits(der, body + 12) {
            Some(v) => v,
            None => return None,
        };
        let ts = match civil_to_unix_secs(year, mon, day, hr, min, sec) {
            Some(t) => t,
            None => return None,
        };
        Some((ts, next))
    } else {
        None
    }
}

pub const X509_SIG_ECDSA_SHA256: u8 = 1;
pub const X509_SIG_ECDSA_SHA384: u8 = 2;
pub const X509_SIG_RSA_PKCS1_SHA256: u8 = 3;
pub const X509_SIG_RSA_PKCS1_SHA384: u8 = 4;

pub const X509_KEY_EC_P256: u8 = 1;
pub const X509_KEY_EC_P384: u8 = 2;
pub const X509_KEY_RSA: u8 = 3;

#[derive(Clone, Copy)]
pub struct X509PubKey {
    pub alg: u8,
    pub p256: [u8; 65],
    pub p384: [u8; 97],
    pub rsa_mod_len: usize,
    pub rsa_mod: [u8; 512],
    pub _pad: [u8; 5],
}

impl X509PubKey {
    pub open spec fn wf(&self) -> bool {
        &&& (self.alg == X509_KEY_EC_P256
            || self.alg == X509_KEY_EC_P384
            || self.alg == X509_KEY_RSA)
        &&& (self.alg == X509_KEY_RSA ==> (256 <= self.rsa_mod_len <= 512 && self.rsa_mod_len % 4 == 0))
    }
}

#[derive(Clone, Copy)]
pub struct X509CertParsed {
    pub tbs_start: usize,
    pub tbs_end: usize,
    pub sig_alg: u8,
    pub sig_start: usize,
    pub sig_end: usize,
    pub issuer_start: usize,
    pub issuer_end: usize,
    pub subject_start: usize,
    pub subject_end: usize,
    pub not_before: u64,
    pub not_after: u64,
    pub pub_key: X509PubKey,
    pub is_ca: bool,
    pub has_path_len: bool,
    pub path_len: u8,
    pub has_key_usage: bool,
    pub ku_digital_sig: bool,
    pub ku_key_cert_sign: bool,
    pub has_eku: bool,
    pub eku_server_auth: bool,
    pub has_san: bool,
    pub san_start: usize,
    pub san_end: usize,
    pub _pad: [u8; 6],
}

impl X509CertParsed {
    pub open spec fn wf(&self, der_len: int) -> bool {
        &&& self.tbs_start <= self.tbs_end && self.tbs_end <= der_len
        &&& self.sig_start <= self.sig_end && self.sig_end <= der_len
        &&& self.issuer_start <= self.issuer_end && self.issuer_end <= der_len
        &&& self.subject_start <= self.subject_end && self.subject_end <= der_len
        &&& self.san_start <= self.san_end && self.san_end <= der_len
        &&& self.not_before <= self.not_after
        &&& self.pub_key.wf()
        &&& (self.sig_alg == X509_SIG_ECDSA_SHA256
            || self.sig_alg == X509_SIG_ECDSA_SHA384
            || self.sig_alg == X509_SIG_RSA_PKCS1_SHA256
            || self.sig_alg == X509_SIG_RSA_PKCS1_SHA384)
    }
}

#[inline(never)]
/// @ct_contract(id = X509SliceEqAt, rdata_alt(needle), len(haystack = 0..=16384, needle = 1..=16384), nonvol = smart(0), ret = bool_u8_m3)
pub fn slice_eq_at(haystack: &[u8], off: usize, needle: &[u8]) -> (ok: bool)
    requires
        off + needle@.len() <= haystack@.len(),
    ensures
        ok <==> haystack@.subrange(off as int, (off + needle@.len()) as int) == needle@,
{
    let _hlen = haystack.len();
    let n = needle.len();
    if off > _hlen || n > _hlen - off {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == needle@.len(),
            _hlen == haystack@.len(),
            off + n <= _hlen,
            forall|k: int|
                0 <= k < (i as int) ==> haystack@[(off as int) + k] == #[trigger] needle@[k],
        decreases n - i,
    {
        if haystack[off + i] != needle[i] {
            proof {
                let sub = haystack@.subrange(off as int, (off + n) as int);
                assert(sub[i as int] == haystack@[(off + i) as int]);
                assert(sub != needle@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(haystack@.subrange(off as int, (off + n) as int) =~= needle@);
    }
    true
}

#[inline(never)]
/// @ct_contract(id = X509SlicesEq, len(a = 0..=16384, b = 1..=16384), ret = bool_u8_m3)
pub fn slices_eq(a: &[u8], b: &[u8]) -> (ok: bool)
    ensures
        ok <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    proof {
        assert(a@.subrange(0, b@.len() as int) =~= a@);
    }
    slice_eq_at(a, 0, b)
}

#[inline(never)]
/// @ct_contract(id = X509SlicesEqInBuf, len(buf = 0..=16384), ret = bool_u8_m3)
pub fn slices_eq_in_buf(buf: &[u8], off1: usize, off2: usize, len: usize) -> (ok: bool)
    ensures
        ok <==> (off1 + len <= buf@.len() && off2 + len <= buf@.len()
            && buf@.subrange(off1 as int, (off1 + len) as int)
                == buf@.subrange(off2 as int, (off2 + len) as int)),
{
    let blen = buf.len();
    if len > blen || off1 > blen - len || off2 > blen - len {
        return false;
    }
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            blen == buf@.len(),
            off1 + len <= blen,
            off2 + len <= blen,
            forall|j: int| 0 <= j < k ==>
                (#[trigger] buf@.subrange(off1 as int, (off1 + len) as int)[j])
                    == buf@.subrange(off2 as int, (off2 + len) as int)[j],
        decreases len - k,
    {
        if buf[off1 + k] != buf[off2 + k] {
            proof {
                assert(buf@.subrange(off1 as int, (off1 + len) as int)[k as int]
                    != buf@.subrange(off2 as int, (off2 + len) as int)[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(buf@.subrange(off1 as int, (off1 + len) as int)
            =~= buf@.subrange(off2 as int, (off2 + len) as int));
    }
    true
}

/// Well-formedness of an RSA-2048..4096 public modulus: 32-bit aligned `256..=512` bytes,
/// MSB set (`>= 2^(8*len - 1)`), and odd (`LSB == 1`).
pub open spec fn spec_rsa_valid_modulus(mod_be: Seq<u8>) -> bool {
    256 <= mod_be.len() <= 512
        && mod_be.len() % 4 == 0
        && (mod_be[0] & 0x80u8) != 0u8
        && (mod_be[mod_be.len() - 1] & 1u8) != 0u8
}

/// Active public-key byte view of an `X509PubKey`.
pub open spec fn spec_x509_pk_view(pk: X509PubKey) -> Seq<u8> {
    if pk.alg == X509_KEY_EC_P256 {
        pk.p256@
    } else if pk.alg == X509_KEY_EC_P384 {
        pk.p384@
    } else {
        pk.rsa_mod@.subrange(0, pk.rsa_mod_len as int)
    }
}

#[verifier::opaque]
pub open spec fn spec_spki_alg_ec_p256() -> Seq<u8> {
    seq![
        0x06u8, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48,
        0xce, 0x3d, 0x03, 0x01, 0x07,
    ]
}

#[verifier::opaque]
pub open spec fn spec_spki_alg_ec_p384() -> Seq<u8> {
    seq![
        0x06u8, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b, 0x81, 0x04,
        0x00, 0x22,
    ]
}

#[verifier::opaque]
pub open spec fn spec_spki_alg_rsa_null() -> Seq<u8> {
    seq![0x06u8, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00]
}

/// Specification for RFC 5280 `SubjectPublicKeyInfo` DER parsing (`EC P-256`, `EC P-384`,
/// or `RSA-2048..4096` `e = 65537`), returning `Some((alg_id, key_bytes))`.
#[verifier::opaque]
pub open spec fn spec_x509_parse_spki(spki: Seq<u8>) -> Option<(u8, Seq<u8>)> {
    let n = spki.len();
    match spec_der_read_tl(spki, 0) {
        Some((0x30u8, outer_body, outer_end)) =>
            if outer_end != n {
                None
            } else {
                match spec_der_read_tl(spki, outer_body) {
                    Some((0x30u8, alg_body, alg_end)) =>
                        match spec_der_read_tl(spki, alg_end) {
                            Some((0x03u8, bs_body, bs_end)) =>
                                if bs_end - bs_body < 2 || bs_end != n || spki[bs_body] != 0x00u8 {
                                    None
                                } else {
                                    let key_pos = bs_body + 1;
                                    let key_len = (bs_end - bs_body) - 1;
                                    let alg_slice = spki.subrange(alg_body, alg_end);
                                    if alg_slice == spec_spki_alg_ec_p256() {
                                        if key_len != 65 || spki[key_pos] != 0x04u8 {
                                            None
                                        } else {
                                            Some((
                                                X509_KEY_EC_P256,
                                                spki.subrange(key_pos, key_pos + 65),
                                            ))
                                        }
                                    } else if alg_slice == spec_spki_alg_ec_p384() {
                                        if key_len != 97 || spki[key_pos] != 0x04u8 {
                                            None
                                        } else {
                                            Some((
                                                X509_KEY_EC_P384,
                                                spki.subrange(key_pos, key_pos + 97),
                                            ))
                                        }
                                    } else if alg_slice == spec_spki_alg_rsa_null() {
                                        match spec_der_read_tl(spki, key_pos) {
                                            Some((0x30u8, rk_body, rk_end)) =>
                                                if rk_end != n {
                                                    None
                                                } else {
                                                    match spec_der_read_tl(spki, rk_body) {
                                                        Some((0x02u8, mod_int_body, mod_int_end)) =>
                                                            if mod_int_end - mod_int_body < 257
                                                                || mod_int_end > n
                                                                || spki[mod_int_body] != 0x00u8
                                                            {
                                                                None
                                                            } else {
                                                                let mod_start = mod_int_body + 1;
                                                                let mod_len =
                                                                    (mod_int_end - mod_int_body) - 1;
                                                                let mod_bytes = spki.subrange(
                                                                    mod_start,
                                                                    mod_start + mod_len,
                                                                );
                                                                if !spec_rsa_valid_modulus(mod_bytes)
                                                                {
                                                                    None
                                                                } else {
                                                                    match spec_der_read_tl(
                                                                        spki,
                                                                        mod_int_end,
                                                                    ) {
                                                                        Some((
                                                                            0x02u8,
                                                                            exp_body,
                                                                            exp_end,
                                                                        )) =>
                                                                            if exp_end - exp_body
                                                                                != 3
                                                                                || exp_end != n
                                                                                || spki[exp_body]
                                                                                    != 0x01u8
                                                                                || spki
                                                                                    [exp_body + 1]
                                                                                    != 0x00u8
                                                                                || spki
                                                                                    [exp_body + 2]
                                                                                    != 0x01u8
                                                                            {
                                                                                None
                                                                            } else {
                                                                                Some((
                                                                                    X509_KEY_RSA,
                                                                                    mod_bytes,
                                                                                ))
                                                                            },
                                                                        _ => None,
                                                                    }
                                                                }
                                                            },
                                                        _ => None,
                                                    }
                                                },
                                            _ => None,
                                        }
                                    } else {
                                        None
                                    }
                                },
                            _ => None,
                        },
                    _ => None,
                }
            },
        _ => None,
    }
}

/// Parse an X.509 `SubjectPublicKeyInfo` DER element (`EC P-256`, `EC P-384`, or `RSA 2048..4096 e=65537`).
/// @ct_contract(id = X509ParseSpki, len(spki = 0..=16384), ret = m3_sret_none(0, 8, 0), exit_pub(sret, 0..696), alt_exit_pub(sret, 0..8))
pub fn x509_parse_spki(spki: &[u8]) -> (res: Option<X509PubKey>)
    ensures
        res matches Some(pk) ==> (
            pk.wf()
            && (pk.alg == X509_KEY_RSA
                ==> spec_rsa_valid_modulus(pk.rsa_mod@.subrange(0, pk.rsa_mod_len as int)))
            && spec_x509_parse_spki(spki@) == Some((pk.alg, spec_x509_pk_view(pk)))
        ),
        res is None <==> spec_x509_parse_spki(spki@) is None,
{
    proof {
        reveal(spec_x509_parse_spki);
    }
    let n = spki.len();
    let (outer_tag, outer_len, outer_body) = match der_read_tl(spki, 0) {
        Some(t) => t,
        None => return None,
    };
    if outer_tag != 0x30 || outer_body + outer_len != n {
        return None;
    }

    let (alg_tag, alg_len, alg_body) = match der_read_tl(spki, outer_body) {
        Some(t) => t,
        None => return None,
    };
    if alg_tag != 0x30 {
        return None;
    }
    let alg_end = alg_body + alg_len;

    let (bs_tag, bs_len, bs_body) = match der_read_tl(spki, alg_end) {
        Some(t) => t,
        None => return None,
    };
    if bs_tag != 0x03 || bs_len < 2 || bs_body + bs_len != n || spki[bs_body] != 0x00 {
        return None;
    }
    let key_pos = bs_body + 1;
    let key_len = bs_len - 1;

    // EC P-256 AlgorithmIdentifier body: OID id-ecPublicKey + OID prime256v1 (19 bytes)
    let ec_p256_alg: [u8; 19] = [
        0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce,
        0x3d, 0x03, 0x01, 0x07,
    ];
    // EC P-384 AlgorithmIdentifier body: OID id-ecPublicKey + OID secp384r1 (16 bytes)
    let ec_p384_alg: [u8; 16] = [
        0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b, 0x81, 0x04, 0x00,
        0x22,
    ];
    // RSA AlgorithmIdentifier body: OID rsaEncryption + NULL (13 bytes)
    let rsa_alg_null: [u8; 13] = [
        0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00,
    ];

    proof {
        reveal(spec_spki_alg_ec_p256);
        reveal(spec_spki_alg_ec_p384);
        reveal(spec_spki_alg_rsa_null);
        assert(ec_p256_alg@ =~= spec_spki_alg_ec_p256());
        assert(ec_p384_alg@ =~= spec_spki_alg_ec_p384());
        assert(rsa_alg_null@ =~= spec_spki_alg_rsa_null());
    }

    if alg_len == 19 && slice_eq_at(spki, alg_body, &ec_p256_alg) {
        if key_len != 65 || spki[key_pos] != 0x04 {
            return None;
        }
        let ks = vstd::slice::slice_subrange(spki, key_pos, key_pos + 65);
        let mut p256 = [0u8; 65];
        let mut i: usize = 0;
        while i < 65
            invariant
                0 <= i <= 65,
                ks@.len() == 65,
                ks@ == spki@.subrange(key_pos as int, (key_pos + 65) as int),
                forall|k: int|
                    0 <= k < (i as int) ==> #[trigger] p256@[k] == ks@[k],
            decreases 65 - i,
        {
            p256[i] = ks[i];
            i += 1;
        }
        proof {
            assert(p256@ =~= spki@.subrange(key_pos as int, (key_pos + 65) as int));
        }
        return Some(X509PubKey {
            alg: X509_KEY_EC_P256,
            p256,
            p384: [0u8; 97],
            rsa_mod_len: 0,
            rsa_mod: [0u8; 512],
            _pad: [0u8; 5],
        });
    }

    if alg_len == 16 && slice_eq_at(spki, alg_body, &ec_p384_alg) {
        if key_len != 97 || spki[key_pos] != 0x04 {
            return None;
        }
        let ks = vstd::slice::slice_subrange(spki, key_pos, key_pos + 97);
        let mut p384 = [0u8; 97];
        let mut i: usize = 0;
        while i < 97
            invariant
                0 <= i <= 97,
                ks@.len() == 97,
                ks@ == spki@.subrange(key_pos as int, (key_pos + 97) as int),
                forall|k: int|
                    0 <= k < (i as int) ==> #[trigger] p384@[k] == ks@[k],
            decreases 97 - i,
        {
            p384[i] = ks[i];
            i += 1;
        }
        proof {
            assert(p384@ =~= spki@.subrange(key_pos as int, (key_pos + 97) as int));
        }
        return Some(X509PubKey {
            alg: X509_KEY_EC_P384,
            p256: [0u8; 65],
            p384,
            rsa_mod_len: 0,
            rsa_mod: [0u8; 512],
            _pad: [0u8; 5],
        });
    }

    if alg_len == 13 && slice_eq_at(spki, alg_body, &rsa_alg_null) {
        let (rk_tag, rk_len, rk_body) = match der_read_tl(spki, key_pos) {
            Some(t) => t,
            None => return None,
        };
        if rk_tag != 0x30 || rk_body + rk_len != n {
            return None;
        }
        let (mod_tag, mod_int_len, mod_int_body) = match der_read_tl(spki, rk_body) {
            Some(t) => t,
            None => return None,
        };
        if mod_tag != 0x02 || mod_int_len < 257 || mod_int_body + mod_int_len > n {
            return None;
        }
        if spki[mod_int_body] != 0x00 {
            return None;
        }
        let mod_start = mod_int_body + 1;
        let mod_len = mod_int_len - 1;
        if mod_len < 256 || mod_len > 512 || (mod_len % 4) != 0 {
            return None;
        }
        if (spki[mod_start] & 0x80) == 0 || (spki[mod_start + mod_len - 1] & 1) == 0 {
            proof {
                let mb = spki@.subrange(mod_start as int, (mod_start + mod_len) as int);
                assert(mb[0] == spki@[mod_start as int]);
                assert(mb[mb.len() - 1] == spki@[(mod_start + mod_len - 1) as int]);
            }
            return None;
        }
        proof {
            let mb = spki@.subrange(mod_start as int, (mod_start + mod_len) as int);
            assert(mb[0] == spki@[mod_start as int]);
            assert(mb[mb.len() - 1] == spki@[(mod_start + mod_len - 1) as int]);
            assert(spec_rsa_valid_modulus(mb));
        }
        let exp_pos = mod_int_body + mod_int_len;
        let (exp_tag, exp_len, exp_body) = match der_read_tl(spki, exp_pos) {
            Some(t) => t,
            None => return None,
        };
        if exp_tag != 0x02 || exp_len != 3 || exp_body + 3 != n {
            return None;
        }
        if spki[exp_body] != 0x01 || spki[exp_body + 1] != 0x00 || spki[exp_body + 2] != 0x01 {
            return None;
        }
        let mut rsa_mod = [0u8; 512];
        let mut i: usize = 0;
        while i < mod_len
            invariant
                0 <= i <= mod_len,
                256 <= mod_len <= 512,
                mod_start + mod_len <= n,
                n == spki@.len(),
                forall|k: int|
                    0 <= k < (i as int) ==> #[trigger] rsa_mod@[k] == spki@[(mod_start as int) + k],
            decreases mod_len - i,
        {
            rsa_mod[i] = spki[mod_start + i];
            i += 1;
        }
        proof {
            assert(rsa_mod@.subrange(0, mod_len as int)
                =~= spki@.subrange(mod_start as int, (mod_start + mod_len) as int));
        }
        return Some(X509PubKey {
            alg: X509_KEY_RSA,
            p256: [0u8; 65],
            p384: [0u8; 97],
            rsa_mod_len: mod_len,
            rsa_mod,
            _pad: [0u8; 5],
        });
    }

    proof {
        let alg_slice = spki@.subrange(alg_body as int, alg_end as int);
        assert(alg_slice != spec_spki_alg_ec_p256()
            && alg_slice != spec_spki_alg_ec_p384()
            && alg_slice != spec_spki_alg_rsa_null());
    }
    None
}

#[verifier::opaque]
pub open spec fn spec_sig_alg_ecdsa_sha256_tlv() -> Seq<u8> {
    seq![0x30u8, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]
}

#[verifier::opaque]
pub open spec fn spec_sig_alg_ecdsa_sha384_tlv() -> Seq<u8> {
    seq![0x30u8, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03]
}

#[verifier::opaque]
pub open spec fn spec_sig_alg_rsa_sha256_tlv() -> Seq<u8> {
    seq![
        0x30u8, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b, 0x05,
        0x00,
    ]
}

#[verifier::opaque]
pub open spec fn spec_sig_alg_rsa_sha384_tlv() -> Seq<u8> {
    seq![
        0x30u8, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c, 0x05,
        0x00,
    ]
}

/// Specification for RFC 5280 `AlgorithmIdentifier` signature algorithm parsing.
pub open spec fn spec_x509_parse_sig_alg(alg_tlv: Seq<u8>) -> Option<u8> {
    if alg_tlv == spec_sig_alg_ecdsa_sha256_tlv() {
        Some(X509_SIG_ECDSA_SHA256)
    } else if alg_tlv == spec_sig_alg_ecdsa_sha384_tlv() {
        Some(X509_SIG_ECDSA_SHA384)
    } else if alg_tlv == spec_sig_alg_rsa_sha256_tlv() {
        Some(X509_SIG_RSA_PKCS1_SHA256)
    } else if alg_tlv == spec_sig_alg_rsa_sha384_tlv() {
        Some(X509_SIG_RSA_PKCS1_SHA384)
    } else {
        None
    }
}

pub fn x509_parse_sig_alg(der: &[u8], alg_start: usize, alg_end: usize) -> (res: Option<u8>)
    requires
        alg_start <= alg_end,
        alg_end <= der@.len(),
    ensures
        res == spec_x509_parse_sig_alg(der@.subrange(alg_start as int, alg_end as int)),
        res matches Some(a) ==> (
            a == X509_SIG_ECDSA_SHA256
            || a == X509_SIG_ECDSA_SHA384
            || a == X509_SIG_RSA_PKCS1_SHA256
            || a == X509_SIG_RSA_PKCS1_SHA384
        ),
{
    if alg_start > alg_end || alg_end > der.len() {
        return None;
    }
    let len = alg_end - alg_start;
    let alg_ecdsa_sha256: [u8; 12] = [
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02,
    ];
    let alg_ecdsa_sha384: [u8; 12] = [
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03,
    ];
    let alg_rsa_sha256: [u8; 15] = [
        0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b, 0x05, 0x00,
    ];
    let alg_rsa_sha384: [u8; 15] = [
        0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c, 0x05, 0x00,
    ];
    proof {
        reveal(spec_sig_alg_ecdsa_sha256_tlv);
        reveal(spec_sig_alg_ecdsa_sha384_tlv);
        reveal(spec_sig_alg_rsa_sha256_tlv);
        reveal(spec_sig_alg_rsa_sha384_tlv);
        assert(alg_ecdsa_sha256@ =~= spec_sig_alg_ecdsa_sha256_tlv());
        assert(alg_ecdsa_sha384@ =~= spec_sig_alg_ecdsa_sha384_tlv());
        assert(alg_rsa_sha256@ =~= spec_sig_alg_rsa_sha256_tlv());
        assert(alg_rsa_sha384@ =~= spec_sig_alg_rsa_sha384_tlv());
        assert(spec_sig_alg_ecdsa_sha256_tlv()[11] != spec_sig_alg_ecdsa_sha384_tlv()[11]);
        assert(spec_sig_alg_rsa_sha256_tlv()[12] != spec_sig_alg_rsa_sha384_tlv()[12]);
    }
    if len == 12 && slice_eq_at(der, alg_start, &alg_ecdsa_sha256) {
        Some(X509_SIG_ECDSA_SHA256)
    } else if len == 12 && slice_eq_at(der, alg_start, &alg_ecdsa_sha384) {
        Some(X509_SIG_ECDSA_SHA384)
    } else if len == 15 && slice_eq_at(der, alg_start, &alg_rsa_sha256) {
        Some(X509_SIG_RSA_PKCS1_SHA256)
    } else if len == 15 && slice_eq_at(der, alg_start, &alg_rsa_sha384) {
        Some(X509_SIG_RSA_PKCS1_SHA384)
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn spec_oid_bc_tlv() -> Seq<u8> {
    seq![0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x13u8]
}

#[verifier::opaque]
pub open spec fn spec_oid_ku_tlv() -> Seq<u8> {
    seq![0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x0fu8]
}

#[verifier::opaque]
pub open spec fn spec_oid_san_tlv() -> Seq<u8> {
    seq![0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x11u8]
}

#[verifier::opaque]
pub open spec fn spec_oid_eku_tlv() -> Seq<u8> {
    seq![0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x25u8]
}

#[verifier::opaque]
pub open spec fn spec_oid_kp_server_auth_tlv() -> Seq<u8> {
    seq![0x06u8, 0x08u8, 0x2bu8, 0x06u8, 0x01u8, 0x05u8, 0x05u8, 0x07u8, 0x03u8, 0x01u8]
}

#[verifier::opaque]
pub open spec fn spec_oid_any_eku_tlv() -> Seq<u8> {
    seq![0x06u8, 0x04u8, 0x55u8, 0x1du8, 0x25u8, 0x00u8]
}

/// Set of X.509v3 `Extension.extnID` OIDs recognized and enforced by `x509_parse_cert`:
/// `BasicConstraints` (`2.5.29.19`), `KeyUsage` (`2.5.29.15`), `SubjectAltName` (`2.5.29.17`),
/// and `ExtendedKeyUsage` (`2.5.29.37`).
pub open spec fn spec_is_recognized_ext_oid(oid_tlv: Seq<u8>) -> bool {
    oid_tlv == spec_oid_bc_tlv()
        || oid_tlv == spec_oid_ku_tlv()
        || oid_tlv == spec_oid_san_tlv()
        || oid_tlv == spec_oid_eku_tlv()
}

pub(crate) proof fn lemma_ext_oids_distinct()
    ensures
        spec_oid_bc_tlv().len() == 5,
        spec_oid_ku_tlv().len() == 5,
        spec_oid_san_tlv().len() == 5,
        spec_oid_eku_tlv().len() == 5,
        spec_oid_kp_server_auth_tlv().len() == 10,
        spec_oid_any_eku_tlv().len() == 6,
        spec_oid_bc_tlv() != spec_oid_ku_tlv(),
        spec_oid_bc_tlv() != spec_oid_san_tlv(),
        spec_oid_bc_tlv() != spec_oid_eku_tlv(),
        spec_oid_ku_tlv() != spec_oid_san_tlv(),
        spec_oid_ku_tlv() != spec_oid_eku_tlv(),
        spec_oid_san_tlv() != spec_oid_eku_tlv(),
{
    reveal(spec_oid_bc_tlv);
    reveal(spec_oid_ku_tlv);
    reveal(spec_oid_san_tlv);
    reveal(spec_oid_eku_tlv);
    reveal(spec_oid_kp_server_auth_tlv);
    reveal(spec_oid_any_eku_tlv);
    assert(spec_oid_bc_tlv()[4] == 0x13u8);
    assert(spec_oid_ku_tlv()[4] == 0x0fu8);
    assert(spec_oid_san_tlv()[4] == 0x11u8);
    assert(spec_oid_eku_tlv()[4] == 0x25u8);
}

proof fn lemma_ext_oid_arrays_match(
    oid_bc: [u8; 5],
    oid_ku: [u8; 5],
    oid_san: [u8; 5],
    oid_eku: [u8; 5],
    oid_kp_server_auth: [u8; 10],
    oid_any_eku: [u8; 6],
)
    requires
        oid_bc == [0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x13u8],
        oid_ku == [0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x0fu8],
        oid_san == [0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x11u8],
        oid_eku == [0x06u8, 0x03u8, 0x55u8, 0x1du8, 0x25u8],
        oid_kp_server_auth
            == [0x06u8, 0x08u8, 0x2bu8, 0x06u8, 0x01u8, 0x05u8, 0x05u8, 0x07u8, 0x03u8, 0x01u8],
        oid_any_eku == [0x06u8, 0x04u8, 0x55u8, 0x1du8, 0x25u8, 0x00u8],
    ensures
        oid_bc@ == spec_oid_bc_tlv(),
        oid_ku@ == spec_oid_ku_tlv(),
        oid_san@ == spec_oid_san_tlv(),
        oid_eku@ == spec_oid_eku_tlv(),
        oid_kp_server_auth@ == spec_oid_kp_server_auth_tlv(),
        oid_any_eku@ == spec_oid_any_eku_tlv(),
{
    reveal(spec_oid_bc_tlv);
    reveal(spec_oid_ku_tlv);
    reveal(spec_oid_san_tlv);
    reveal(spec_oid_eku_tlv);
    reveal(spec_oid_kp_server_auth_tlv);
    reveal(spec_oid_any_eku_tlv);
    assert(oid_bc@ =~= spec_oid_bc_tlv());
    assert(oid_ku@ =~= spec_oid_ku_tlv());
    assert(oid_san@ =~= spec_oid_san_tlv());
    assert(oid_eku@ =~= spec_oid_eku_tlv());
    assert(oid_kp_server_auth@ =~= spec_oid_kp_server_auth_tlv());
    assert(oid_any_eku@ =~= spec_oid_any_eku_tlv());
}

/// Witness predicate showing that `der[san_start..san_end]` is the inner `SEQUENCE` (`0x30`)
/// body of an RFC 5280 §4.2.1.6 `id-ce-subjectAltName` (`OID 2.5.29.17` = `[0x06, 0x03, 0x55, 0x1d, 0x11]`)
/// extension inside `[3] Extensions` (`0xa3`).
pub open spec fn spec_san_ext_at(
    der: Seq<u8>,
    a3_pos: int,
    ext_pos: int,
    val_oct_pos: int,
    spki_end: int,
    tbs_end: int,
    san_start: int,
    san_end: int,
) -> bool {
    &&& spki_end <= a3_pos < ext_pos
    &&& san_start < san_end <= tbs_end
    &&& match spec_der_read_tl(der, a3_pos) {
        Some((0xa3u8, exts_seq_pos, a3_end)) =>
            a3_end == tbs_end
            && match spec_der_read_tl(der, exts_seq_pos) {
                Some((0x30u8, exts_body, exts_end)) =>
                    exts_end == tbs_end && exts_body <= ext_pos,
                _ => false,
            },
        _ => false,
    }
    &&& match spec_der_read_tl(der, ext_pos) {
        Some((0x30u8, e_body, e_end)) =>
            e_end == san_end
            && der.subrange(e_body, e_body + 5) == spec_oid_san_tlv()
            && (val_oct_pos == e_body + 5
                || (val_oct_pos == e_body + 8
                    && der[e_body + 5] == 0x01u8
                    && der[e_body + 6] == 0x01u8
                    && (der[e_body + 7] == 0x00u8 || der[e_body + 7] == 0xffu8)))
            && match spec_der_read_tl(der, val_oct_pos) {
                Some((0x04u8, val_oct_body, oct_end)) =>
                    oct_end == san_end
                    && spec_der_read_tl(der, val_oct_body) == Some((0x30u8, san_start, san_end)),
                _ => false,
            },
        _ => false,
    }
}

proof fn lemma_der_read_tl_len1(buf: Seq<u8>, pos: int, tag: u8, body: int)
    requires
        spec_der_read_tl(buf, pos) == Some((tag, body, body + 1)),
    ensures
        0 <= pos && pos + 3 <= buf.len(),
        body == pos + 2,
        buf[pos] == tag,
        buf[pos + 1] == 0x01u8,
{
    reveal(spec_der_read_tl);
}

#[verifier::opaque]
pub open spec fn spec_san_ext_valid(
    der: Seq<u8>,
    spki_end: int,
    tbs_end: int,
    san_start: int,
    san_end: int,
) -> bool {
    exists|a3_pos: int, ext_pos: int, val_oct_pos: int|
        #[trigger] spec_san_ext_at(
            der,
            a3_pos,
            ext_pos,
            val_oct_pos,
            spki_end,
            tbs_end,
            san_start,
            san_end,
        )
}

proof fn lemma_san_ext_introduce(
    der: Seq<u8>,
    a3_pos: int,
    opt_body: int,
    exts_body: int,
    ext_pos: int,
    e_body: int,
    oid_end: int,
    t_next: u8,
    b_next: int,
    val_oct_pos: int,
    val_oct_body: int,
    spki_end: int,
    tbs_end: int,
    san_start: int,
    san_end: int,
)
    requires
        spki_end <= a3_pos < opt_body,
        opt_body < exts_body <= ext_pos,
        san_start < san_end <= tbs_end,
        spec_der_read_tl(der, a3_pos) == Some((0xa3u8, opt_body, tbs_end)),
        spec_der_read_tl(der, opt_body) == Some((0x30u8, exts_body, tbs_end)),
        spec_der_read_tl(der, ext_pos) == Some((0x30u8, e_body, san_end)),
        oid_end == e_body + 5,
        der.subrange(e_body, e_body + 5) == spec_oid_san_tlv(),
        t_next == 0x01u8 ==> (
            spec_der_read_tl(der, oid_end) == Some((0x01u8, b_next, b_next + 1))
            && (der[b_next] == 0x00u8 || der[b_next] == 0xffu8)
            && val_oct_pos == b_next + 1
        ),
        t_next != 0x01u8 ==> val_oct_pos == oid_end,
        spec_der_read_tl(der, val_oct_pos) == Some((0x04u8, val_oct_body, san_end)),
        spec_der_read_tl(der, val_oct_body) == Some((0x30u8, san_start, san_end)),
    ensures
        spec_san_ext_valid(der, spki_end, tbs_end, san_start, san_end),
{
    reveal(spec_san_ext_valid);
    if t_next == 0x01u8 {
        lemma_der_read_tl_len1(der, oid_end, 0x01u8, b_next);
    }
    assert(spec_san_ext_at(
        der,
        a3_pos,
        ext_pos,
        val_oct_pos,
        spki_end,
        tbs_end,
        san_start,
        san_end,
    ));
}

/// Parsed ASN.1 DER structure of a single RFC 5280 §4.1 `Extension`:
/// `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER, critical BOOLEAN DEFAULT FALSE, extnValue OCTET STRING }`.
pub struct X509RawExtSpec {
    pub ext_start: int,
    pub ext_end: int,
    pub oid_tlv: Seq<u8>,
    pub critical: bool,
    pub val_body: int,
    pub val_end: int,
}

/// Exact DER encoding predicate for an RFC 5280 §4.1 `Extension` TLV at `der[e.ext_start..e.ext_end]`.
#[verifier::opaque]
pub open spec fn spec_raw_ext_valid_at(der: Seq<u8>, e: X509RawExtSpec) -> bool {
    0 <= e.ext_start < e.ext_end <= der.len()
        && e.val_end == e.ext_end
        && match spec_der_read_tl(der, e.ext_start) {
            Some((0x30u8, e_body, e_end)) =>
                e_end == e.ext_end
                && match spec_der_read_tl(der, e_body) {
                    Some((0x06u8, oid_body, oid_end)) =>
                        oid_body < oid_end <= e_end
                        && e.oid_tlv == der.subrange(e_body, oid_end)
                        && match spec_der_read_tl(der, oid_end) {
                            Some((0x01u8, b_crit, crit_end)) =>
                                crit_end == b_crit + 1
                                && crit_end <= e_end
                                && (der[b_crit] == 0x00u8 || der[b_crit] == 0xffu8)
                                && e.critical == (der[b_crit] == 0xffu8)
                                && spec_der_read_tl(der, crit_end)
                                    == Some((0x04u8, e.val_body, e.ext_end)),
                            Some((0x04u8, vb, ve)) =>
                                !e.critical && vb == e.val_body && ve == e.ext_end,
                            _ => false,
                        },
                    _ => false,
                },
            _ => false,
        }
}

proof fn lemma_raw_ext_valid_intro(
    der: Seq<u8>,
    ext_cur: int,
    e_body: int,
    e_end: int,
    oid_body: int,
    oid_end: int,
    t_next: u8,
    b_next: int,
    is_critical: bool,
    val_oct_body: int,
    e: X509RawExtSpec,
)
    requires
        0 <= ext_cur < e_body < oid_body < oid_end < val_oct_body <= e_end <= der.len(),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        e.oid_tlv == der.subrange(e_body, oid_end),
        e.critical == is_critical,
        e.val_body == val_oct_body,
        e.val_end == e_end,
        spec_der_read_tl(der, ext_cur) == Some((0x30u8, e_body, e_end)),
        spec_der_read_tl(der, e_body) == Some((0x06u8, oid_body, oid_end)),
        t_next == 0x01u8 ==> (
            b_next + 1 <= e_end
            && spec_der_read_tl(der, oid_end) == Some((0x01u8, b_next, b_next + 1))
            && (der[b_next] == 0x00u8 || der[b_next] == 0xffu8)
            && is_critical == (der[b_next] == 0xffu8)
            && spec_der_read_tl(der, b_next + 1) == Some((0x04u8, val_oct_body, e_end))
        ),
        t_next != 0x01u8 ==> (
            !is_critical
            && spec_der_read_tl(der, oid_end) == Some((0x04u8, val_oct_body, e_end))
        ),
    ensures
        spec_raw_ext_valid_at(der, e),
{
    reveal(spec_raw_ext_valid_at);
}

/// RFC 5280 §4.2.1.9 `BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE, pathLenConstraint INTEGER (0..MAX) OPTIONAL }`
/// DER value specification over `extnValue` body `der[val_body..val_end]`.
/// Enforces `pathLenConstraint` is non-negative (`0..=127`) and permitted only when `cA == TRUE`
/// (accepting both omitted `DEFAULT FALSE` and explicit `0x00` as `cA == FALSE`).
#[verifier::opaque]
pub open spec fn spec_parse_basic_constraints_val(
    der: Seq<u8>,
    val_body: int,
    val_end: int,
) -> Option<(bool, bool, u8)> {
    match spec_der_read_tl(der, val_body) {
        Some((0x30u8, bc_body, bc_end)) =>
            if bc_end != val_end {
                None
            } else if bc_body == val_end {
                Some((false, false, 0u8))
            } else {
                match spec_der_read_tl(der, bc_body) {
                    Some((0x01u8, bb1, end1)) =>
                        if end1 != bb1 + 1
                            || end1 > val_end
                            || (der[bb1] != 0x00u8 && der[bb1] != 0xffu8)
                        {
                            None
                        } else if end1 == val_end {
                            Some((der[bb1] == 0xffu8, false, 0u8))
                        } else if der[bb1] != 0xffu8 {
                            None
                        } else {
                            match spec_der_read_tl(der, end1) {
                                Some((0x02u8, bb2, end2)) =>
                                    if end2 == bb2 + 1 && end2 == val_end && der[bb2] < 0x80u8 {
                                        Some((true, true, der[bb2]))
                                    } else {
                                        None
                                    },
                                _ => None,
                            }
                        },
                    _ => None,
                }
            },
        _ => None,
    }
}

/// RFC 5280 §4.2.1.3 `KeyUsage ::= BIT STRING` DER value specification over `extnValue`
/// body `der[val_body..val_end]`, extracting `(digitalSignature [bit 0], keyCertSign [bit 5])`
/// while respecting the ASN.1 `BIT STRING` `unused_bits` (`0..=7`) count.
#[verifier::opaque]
pub open spec fn spec_parse_key_usage_val(
    der: Seq<u8>,
    val_body: int,
    val_end: int,
) -> Option<(bool, bool)> {
    match spec_der_read_tl(der, val_body) {
        Some((0x03u8, ku_body, ku_end)) => {
            let ku_len = ku_end - ku_body;
            if ku_end != val_end || ku_len < 2 || der[ku_body] > 7u8 {
                None
            } else {
                let unused_bits = der[ku_body];
                let bits0 = der[ku_body + 1];
                let digital_sig = (bits0 & 0x80u8) != 0u8;
                let key_cert_sign = (bits0 & 0x04u8) != 0u8 && (ku_len > 2 || unused_bits <= 2u8);
                Some((digital_sig, key_cert_sign))
            }
        },
        _ => None,
    }
}

proof fn lemma_ku_val_intro(
    der: Seq<u8>,
    val_body: int,
    ku_body: int,
    e_end: int,
    ku_dig: bool,
    ku_kcs: bool,
)
    requires
        0 <= val_body < ku_body,
        ku_body + 2 <= e_end <= der.len(),
        spec_der_read_tl(der, val_body) == Some((0x03u8, ku_body, e_end)),
        der[ku_body] <= 7u8,
        ku_dig == ((der[ku_body + 1] & 0x80u8) != 0u8),
        ku_kcs == ((der[ku_body + 1] & 0x04u8) != 0u8 && (e_end - ku_body > 2 || der[ku_body] <= 2u8)),
    ensures
        spec_parse_key_usage_val(der, val_body, e_end) == Some((ku_dig, ku_kcs)),
{
    reveal(spec_parse_key_usage_val);
}

/// RFC 5280 §4.2.1.6 `SubjectAltName ::= GeneralNames` (`SEQUENCE SIZE (1..MAX) OF GeneralName`)
/// DER value specification over `extnValue` body `der[val_body..val_end]`, returning the non-empty
/// inner `SEQUENCE` slice bounds `(san_start, san_end)`.
#[verifier::opaque]
pub open spec fn spec_parse_san_val(
    der: Seq<u8>,
    val_body: int,
    val_end: int,
) -> Option<(int, int)> {
    match spec_der_read_tl(der, val_body) {
        Some((0x30u8, san_body, san_end)) =>
            if san_end == val_end && san_body < san_end {
                Some((san_body, san_end))
            } else {
                None
            },
        _ => None,
    }
}

proof fn lemma_san_val_intro(der: Seq<u8>, val_body: int, san_body: int, e_end: int)
    requires
        0 <= val_body < san_body < e_end <= der.len(),
        spec_der_read_tl(der, val_body) == Some((0x30u8, san_body, e_end)),
    ensures
        spec_parse_san_val(der, val_body, e_end) == Some((san_body, e_end)),
{
    reveal(spec_parse_san_val);
}

pub open spec fn spec_is_eku_oid_tlv_at(der: Seq<u8>, start: int, end: int) -> bool {
    0 <= start < end <= der.len()
        && match spec_der_read_tl(der, start) {
            Some((0x06u8, kb, ke)) => kb < ke && ke == end,
            _ => false,
        }
}

pub open spec fn spec_eku_oids_partition_at(
    der: Seq<u8>,
    eku_body: int,
    eku_end: int,
    kp_oids: Seq<(int, int)>,
    eku_server_auth: bool,
) -> bool {
    &&& kp_oids.len() >= 1
    &&& kp_oids[0].0 == eku_body
    &&& kp_oids[kp_oids.len() - 1].1 == eku_end
    &&& (forall|m: int|
        0 <= m && m + 1 < kp_oids.len() ==> (#[trigger] kp_oids[m]).1 == kp_oids[m + 1].0)
    &&& (forall|m: int|
        0 <= m < kp_oids.len() ==> spec_is_eku_oid_tlv_at(
            der,
            (#[trigger] kp_oids[m]).0,
            kp_oids[m].1,
        ))
    &&& (eku_server_auth
        <==> exists|m: int|
            0 <= m < kp_oids.len()
                && ({
                    let (s, e) = #[trigger] kp_oids[m];
                    der.subrange(s, e) == spec_oid_kp_server_auth_tlv()
                        || der.subrange(s, e) == spec_oid_any_eku_tlv()
                }))
}

/// RFC 5280 §4.2.1.12 `ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId`
/// DER value specification over `extnValue` body `der[val_body..val_end]`:
/// `der[val_body..val_end]` is a non-empty `SEQUENCE` (`0x30`) partitioned into valid `OBJECT IDENTIFIER`
/// (`0x06`) TLVs, and `eku_server_auth` holds iff at least one `KeyPurposeId` is `id-kp-serverAuth`
/// (`1.3.6.1.5.5.7.3.1`) or `anyExtendedKeyUsage` (`2.5.29.37.0`).
#[verifier::opaque]
pub open spec fn spec_eku_ext_val_sound(
    der: Seq<u8>,
    val_body: int,
    val_end: int,
    eku_server_auth: bool,
) -> bool {
    match spec_der_read_tl(der, val_body) {
        Some((0x30u8, eku_body, eku_end)) =>
            eku_end == val_end
            && eku_body < eku_end
            && exists|kp_oids: Seq<(int, int)>|
                #[trigger] spec_eku_oids_partition_at(
                    der,
                    eku_body,
                    val_end,
                    kp_oids,
                    eku_server_auth,
                ),
        _ => false,
    }
}

#[verifier::opaque]
spec fn spec_seq_push<T>(s: Seq<T>, v: T) -> Seq<T> {
    s.push(v)
}

#[verifier::opaque]
spec fn spec_eku_oids_walk(
    der: Seq<u8>,
    eku_body: int,
    eku_cur: int,
    kp_oids: Seq<(int, int)>,
    eku_server_auth: bool,
) -> bool {
    &&& (kp_oids.len() == 0 ==> eku_cur == eku_body)
    &&& (kp_oids.len() > 0 ==> (
        kp_oids[0].0 == eku_body
        && kp_oids[kp_oids.len() - 1].1 == eku_cur
    ))
    &&& (forall|m: int|
        0 <= m && m + 1 < kp_oids.len() ==> (#[trigger] kp_oids[m]).1 == kp_oids[m + 1].0)
    &&& (forall|m: int|
        0 <= m < kp_oids.len() ==> spec_is_eku_oid_tlv_at(
            der,
            (#[trigger] kp_oids[m]).0,
            kp_oids[m].1,
        ))
    &&& (eku_server_auth
        <==> exists|m: int|
            0 <= m < kp_oids.len()
                && ({
                    let (s, e) = #[trigger] kp_oids[m];
                    der.subrange(s, e) == spec_oid_kp_server_auth_tlv()
                        || der.subrange(s, e) == spec_oid_any_eku_tlv()
                }))
}

proof fn lemma_eku_oids_walk_init(der: Seq<u8>, eku_body: int)
    ensures
        spec_eku_oids_walk(der, eku_body, eku_body, Seq::empty(), false),
{
    reveal(spec_eku_oids_walk);
}

proof fn lemma_eku_oids_walk_step(
    der: Seq<u8>,
    eku_body: int,
    eku_cur: int,
    kb: int,
    kp_end: int,
    kp_oids: Seq<(int, int)>,
    prev_sa: bool,
    new_sa: bool,
)
    requires
        spec_eku_oids_walk(der, eku_body, eku_cur, kp_oids, prev_sa),
        0 <= eku_cur < kb < kp_end <= der.len(),
        spec_der_read_tl(der, eku_cur) == Some((0x06u8, kb, kp_end)),
        new_sa
            <==> (prev_sa
                || der.subrange(eku_cur, kp_end) == spec_oid_kp_server_auth_tlv()
                || der.subrange(eku_cur, kp_end) == spec_oid_any_eku_tlv()),
    ensures
        spec_eku_oids_walk(der, eku_body, kp_end, spec_seq_push(kp_oids, (eku_cur, kp_end)), new_sa),
{
    reveal(spec_seq_push);
    reveal(spec_eku_oids_walk);
    let next = kp_oids.push((eku_cur, kp_end));
    let n = kp_oids.len() as int;
    assert forall|m: int| 0 <= m && m + 1 < next.len() implies (#[trigger] next[m]).1 == next[m + 1].0
    by {
        if m + 1 < n {
            assert(next[m] == kp_oids[m]);
            assert(next[m + 1] == kp_oids[m + 1]);
        } else {
            assert(m == n - 1);
            assert(next[m] == kp_oids[n - 1]);
            assert(next[m + 1] == (eku_cur, kp_end));
        }
    }
    assert forall|m: int| 0 <= m < next.len() implies
        spec_is_eku_oid_tlv_at(der, (#[trigger] next[m]).0, next[m].1)
    by {
        if m < n {
            assert(next[m] == kp_oids[m]);
        } else {
            assert(next[m] == (eku_cur, kp_end));
        }
    }
    if new_sa {
        if prev_sa {
            let m0 = choose|m: int|
                0 <= m < kp_oids.len()
                    && ({
                        let (s, e) = #[trigger] kp_oids[m];
                        der.subrange(s, e) == spec_oid_kp_server_auth_tlv()
                            || der.subrange(s, e) == spec_oid_any_eku_tlv()
                    });
            assert(next[m0] == kp_oids[m0]);
        } else {
            assert(next[n] == (eku_cur, kp_end));
        }
    } else {
        assert forall|m: int| 0 <= m < next.len() implies !({
            let (s, e) = #[trigger] next[m];
            der.subrange(s, e) == spec_oid_kp_server_auth_tlv()
                || der.subrange(s, e) == spec_oid_any_eku_tlv()
        }) by {
            if m < n {
                assert(next[m] == kp_oids[m]);
            } else {
                assert(next[m] == (eku_cur, kp_end));
            }
        }
    }
}

proof fn lemma_eku_oids_walk_finish(
    der: Seq<u8>,
    val_body: int,
    eku_body: int,
    e_end: int,
    kp_oids: Seq<(int, int)>,
    eku_server_auth: bool,
)
    requires
        eku_body < e_end,
        spec_der_read_tl(der, val_body) == Some((0x30u8, eku_body, e_end)),
        spec_eku_oids_walk(der, eku_body, e_end, kp_oids, eku_server_auth),
    ensures
        spec_eku_ext_val_sound(der, val_body, e_end, eku_server_auth),
{
    reveal(spec_eku_oids_walk);
    reveal(spec_eku_ext_val_sound);
    assert(kp_oids.len() >= 1);
    assert(spec_eku_oids_partition_at(der, eku_body, e_end, kp_oids, eku_server_auth));
}

pub(crate) proof fn lemma_eku_ext_val_sound_from_partition(
    der: Seq<u8>,
    val_body: int,
    eku_body: int,
    val_end: int,
    kp_oids: Seq<(int, int)>,
    eku_server_auth: bool,
)
    requires
        eku_body < val_end,
        spec_der_read_tl(der, val_body) == Some((0x30u8, eku_body, val_end)),
        spec_eku_oids_partition_at(der, eku_body, val_end, kp_oids, eku_server_auth),
    ensures
        spec_eku_ext_val_sound(der, val_body, val_end, eku_server_auth),
{
    reveal(spec_eku_ext_val_sound);
    assert(spec_eku_oids_partition_at(der, eku_body, val_end, kp_oids, eku_server_auth));
    assert(exists|ks: Seq<(int, int)>|
        #[trigger] spec_eku_oids_partition_at(der, eku_body, val_end, ks, eku_server_auth));
}

/// RFC 5280 §4.1.2.1–4.1.2.2 `TBSCertificate` `version` (`[0] EXPLICIT Version DEFAULT v1`)
/// and `serialNumber` (`INTEGER`, 1..=21 bytes) DER specification from `tbs_body_pos` to `in_alg_start`.
/// Returns `Some(version)` with `version in {0, 1, 2}` (`0 = v1`, `1 = v2`, `2 = v3`).
pub open spec fn spec_tbs_header_sound(
    der: Seq<u8>,
    tbs_body_pos: int,
    in_alg_start: int,
) -> Option<u8> {
    match spec_der_read_tl(der, tbs_body_pos) {
        Some((0xa0u8, b0, ver_end)) =>
            if ver_end == b0 + 3
                && b0 + 3 <= der.len()
                && der[b0] == 0x02u8
                && der[b0 + 1] == 0x01u8
                && (der[b0 + 2] == 1u8 || der[b0 + 2] == 2u8)
            {
                match spec_der_read_tl(der, ver_end) {
                    Some((0x02u8, sb, ser_end)) =>
                        if 1 <= ser_end - sb <= 21 && ser_end == in_alg_start {
                            Some(der[b0 + 2])
                        } else {
                            None
                        },
                    _ => None,
                }
            } else {
                None
            },
        Some((0x02u8, b0, ser_end)) =>
            if 1 <= ser_end - b0 <= 21 && ser_end == in_alg_start {
                Some(0u8)
            } else {
                None
            },
        _ => None,
    }
}

/// RFC 5280 §4.1.2.5 `Validity ::= SEQUENCE { notBefore Time, notAfter Time }` DER specification:
/// `der[val_pos..val_end]` is an ASN.1 `SEQUENCE` (`0x30`) whose body consists of two contiguous
/// RFC 5280 `Time` TLVs (`UTCTime` or `GeneralizedTime`, converted via textbook Gregorian
/// `spec_civil_to_unix_secs`) yielding `not_before` and `not_after` with `not_before <= not_after`.
pub open spec fn spec_tbs_validity_sound(
    der: Seq<u8>,
    val_pos: int,
    val_end: int,
    not_before: u64,
    not_after: u64,
) -> bool {
    not_before <= not_after
        && match spec_der_read_tl(der, val_pos) {
            Some((0x30u8, val_body, v_end)) =>
                v_end == val_end
                && match spec_x509_parse_time(der, val_body, val_end) {
                    Some((nb, nb_end)) =>
                        nb == not_before
                        && spec_x509_parse_time(der, nb_end, val_end) == Some((not_after, val_end)),
                    None => false,
                },
            _ => false,
        }
}

/// Advance past optional RFC 5280 §4.1.2.8 `issuerUniqueID [1] IMPLICIT` (`0x81`) and
/// `subjectUniqueID [2] IMPLICIT` (`0x82`) fields starting at `spki_end` within `tbs_end`,
/// enforcing `version >= 1` (`v2` or `v3`) whenever either field is present.
pub open spec fn spec_tbs_unique_ids_advance(
    der: Seq<u8>,
    version: u8,
    spki_end: int,
    tbs_end: int,
) -> Option<int> {
    let after_u1: Option<int> = if spki_end == tbs_end {
        Some(spki_end)
    } else {
        match spec_der_read_tl(der, spki_end) {
            Some((0x81u8, _b1, end1)) =>
                if end1 <= tbs_end && version >= 1u8 {
                    Some(end1)
                } else {
                    None
                },
            Some((_tag, _b, end0)) =>
                if end0 <= tbs_end {
                    Some(spki_end)
                } else {
                    None
                },
            None => None,
        }
    };
    match after_u1 {
        None => None,
        Some(pos1) =>
            if pos1 == tbs_end {
                Some(pos1)
            } else {
                match spec_der_read_tl(der, pos1) {
                    Some((0x82u8, _b2, end2)) =>
                        if end2 <= tbs_end && version >= 1u8 {
                            Some(end2)
                        } else {
                            None
                        },
                    Some((_tag, _b, end_next)) =>
                        if end_next <= tbs_end {
                            Some(pos1)
                        } else {
                            None
                        },
                    None => None,
                }
            },
    }
}

/// Full RFC 5280 §4.1.2.8–4.2 `TBSCertificate` tail and `[3] Extensions` DER policy specification:
/// partitions `[3] Extensions` (when present, strictly in X.509 v3 `version == 2`) into `exts`,
/// proves every `critical = TRUE` extension has a recognized OID, proves recognized extension OIDs
/// are duplicate-free, and ties `BasicConstraints`, `KeyUsage`, `ExtendedKeyUsage`, and
/// `SubjectAltName` flags/fields on `c` iff/exactly to their DER `extnValue` encodings in `exts`.
pub open spec fn spec_tbs_tail_and_extensions_at(
    der: Seq<u8>,
    version: u8,
    spki_end: int,
    tbs_end: int,
    c: X509CertParsed,
    exts: Seq<X509RawExtSpec>,
) -> bool {
    match spec_tbs_unique_ids_advance(der, version, spki_end, tbs_end) {
        None => false,
        Some(after_uids) =>
            if after_uids == tbs_end {
                &&& exts.len() == 0
                &&& !c.is_ca && !c.has_path_len && c.path_len == 0u8
                &&& !c.has_key_usage && !c.ku_digital_sig && !c.ku_key_cert_sign
                &&& !c.has_eku && !c.eku_server_auth
                &&& !c.has_san && c.san_start == 0usize && c.san_end == 0usize
            } else {
                &&& after_uids < tbs_end
                &&& version == 2u8
                &&& match spec_der_read_tl(der, after_uids) {
                    Some((0xa3u8, opt_body, a3_end)) =>
                        a3_end == tbs_end
                        && match spec_der_read_tl(der, opt_body) {
                            Some((0x30u8, exts_body, seq_end)) =>
                                seq_end == tbs_end
                                && exts_body < tbs_end
                                && exts.len() >= 1
                                && exts[0].ext_start == exts_body
                                && exts[exts.len() - 1].ext_end == tbs_end
                                && (forall|k: int|
                                    0 <= k && k + 1 < exts.len()
                                        ==> (#[trigger] exts[k]).ext_end == exts[k + 1].ext_start)
                                && (forall|k: int|
                                    0 <= k < exts.len()
                                        ==> spec_raw_ext_valid_at(der, #[trigger] exts[k]))
                                // RFC 5280 §4.2: every critical extension is recognized & enforced
                                && (forall|k: int|
                                    0 <= k < exts.len() && (#[trigger] exts[k]).critical
                                        ==> spec_is_recognized_ext_oid(exts[k].oid_tlv))
                                // No duplicate recognized extensions
                                && (forall|i: int, j: int|
                                    0 <= i < j < exts.len()
                                        && spec_is_recognized_ext_oid((#[trigger] exts[i]).oid_tlv)
                                        ==> exts[i].oid_tlv != (#[trigger] exts[j]).oid_tlv)
                                // BasicConstraints (`2.5.29.19`)
                                && ((exists|k: int|
                                    0 <= k < exts.len()
                                        && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv()
                                        && spec_parse_basic_constraints_val(
                                            der,
                                            exts[k].val_body,
                                            exts[k].val_end,
                                        ) == Some((c.is_ca, c.has_path_len, c.path_len)))
                                    || ((forall|k: int|
                                        0 <= k < exts.len()
                                            ==> (#[trigger] exts[k]).oid_tlv != spec_oid_bc_tlv())
                                        && !c.is_ca
                                        && !c.has_path_len
                                        && c.path_len == 0u8))
                                && (forall|k: int|
                                    0 <= k < exts.len()
                                        && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv()
                                        ==> spec_parse_basic_constraints_val(
                                            der,
                                            exts[k].val_body,
                                            exts[k].val_end,
                                        ) == Some((c.is_ca, c.has_path_len, c.path_len)))
                                // KeyUsage (`2.5.29.15`)
                                && (c.has_key_usage
                                    <==> exists|k: int|
                                        0 <= k < exts.len()
                                            && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv())
                                && (!c.has_key_usage ==> (!c.ku_digital_sig && !c.ku_key_cert_sign))
                                && (forall|k: int|
                                    0 <= k < exts.len()
                                        && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv()
                                        ==> spec_parse_key_usage_val(
                                            der,
                                            exts[k].val_body,
                                            exts[k].val_end,
                                        ) == Some((c.ku_digital_sig, c.ku_key_cert_sign)))
                                // ExtendedKeyUsage (`2.5.29.37`)
                                && (c.has_eku
                                    <==> exists|k: int|
                                        0 <= k < exts.len()
                                            && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv())
                                && (!c.has_eku ==> !c.eku_server_auth)
                                && (forall|k: int|
                                    0 <= k < exts.len()
                                        && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv()
                                        ==> spec_eku_ext_val_sound(
                                            der,
                                            exts[k].val_body,
                                            exts[k].val_end,
                                            c.eku_server_auth,
                                        ))
                                // SubjectAltName (`2.5.29.17`)
                                && (c.has_san
                                    <==> exists|k: int|
                                        0 <= k < exts.len()
                                            && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv())
                                && (!c.has_san ==> (c.san_start == 0usize && c.san_end == 0usize))
                                && (forall|k: int|
                                    0 <= k < exts.len()
                                        && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv()
                                        ==> spec_parse_san_val(
                                            der,
                                            exts[k].val_body,
                                            exts[k].val_end,
                                        ) == Some((c.san_start as int, c.san_end as int))),
                            _ => false,
                        },
                    _ => false,
                }
            },
    }
}

#[verifier::opaque]
pub open spec fn spec_tbs_tail_and_extensions_sound(
    der: Seq<u8>,
    version: u8,
    spki_end: int,
    tbs_end: int,
    c: X509CertParsed,
) -> bool {
    exists|exts: Seq<X509RawExtSpec>|
        #[trigger] spec_tbs_tail_and_extensions_at(der, version, spki_end, tbs_end, c, exts)
}

#[verifier::opaque]
spec fn spec_exts_walk_inv(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    exts: Seq<X509RawExtSpec>,
    seen_bc: bool,
    is_ca: bool,
    has_path_len: bool,
    path_len: u8,
    seen_ku: bool,
    has_key_usage: bool,
    ku_digital_sig: bool,
    ku_key_cert_sign: bool,
    seen_eku: bool,
    has_eku: bool,
    eku_server_auth: bool,
    seen_san: bool,
    has_san: bool,
    san_start: usize,
    san_end: usize,
) -> bool {
    &&& (exts.len() == 0 ==> ext_cur == exts_body)
    &&& (exts.len() > 0 ==> (
        exts[0].ext_start == exts_body
        && exts[exts.len() - 1].ext_end == ext_cur
    ))
    &&& (forall|k: int|
        0 <= k && k + 1 < exts.len() ==> (#[trigger] exts[k]).ext_end == exts[k + 1].ext_start)
    &&& (forall|k: int| 0 <= k < exts.len() ==> spec_raw_ext_valid_at(der, #[trigger] exts[k]))
    &&& (forall|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).critical
            ==> spec_is_recognized_ext_oid(exts[k].oid_tlv))
    &&& (forall|i: int, j: int|
        0 <= i < j < exts.len() && spec_is_recognized_ext_oid((#[trigger] exts[i]).oid_tlv)
            ==> exts[i].oid_tlv != (#[trigger] exts[j]).oid_tlv)
    &&& (seen_bc <==> exists|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv())
    &&& (!seen_bc ==> (!is_ca && !has_path_len && path_len == 0u8))
    &&& (forall|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv()
            ==> spec_parse_basic_constraints_val(der, exts[k].val_body, exts[k].val_end)
                == Some((is_ca, has_path_len, path_len)))
    &&& (has_key_usage == seen_ku)
    &&& (seen_ku <==> exists|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv())
    &&& (!seen_ku ==> (!ku_digital_sig && !ku_key_cert_sign))
    &&& (forall|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv()
            ==> spec_parse_key_usage_val(der, exts[k].val_body, exts[k].val_end)
                == Some((ku_digital_sig, ku_key_cert_sign)))
    &&& (has_eku == seen_eku)
    &&& (seen_eku <==> exists|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv())
    &&& (!seen_eku ==> !eku_server_auth)
    &&& (forall|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv()
            ==> spec_eku_ext_val_sound(der, exts[k].val_body, exts[k].val_end, eku_server_auth))
    &&& (has_san == seen_san)
    &&& (seen_san <==> exists|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv())
    &&& (!seen_san ==> (san_start == 0usize && san_end == 0usize))
    &&& (forall|k: int|
        0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv()
            ==> spec_parse_san_val(der, exts[k].val_body, exts[k].val_end)
                == Some((san_start as int, san_end as int)))
}

proof fn lemma_exts_walk_init(der: Seq<u8>, exts_body: int)
    ensures
        spec_exts_walk_inv(
            der, exts_body, exts_body, Seq::empty(),
            false, false, false, 0u8,
            false, false, false, false,
            false, false, false,
            false, false, 0usize, 0usize,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
}

proof fn lemma_exts_walk_step_bc(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    e_end: int,
    exts: Seq<X509RawExtSpec>,
    e: X509RawExtSpec,
    new_is_ca: bool,
    new_has_pl: bool,
    new_pl: u8,
    seen_ku: bool,
    has_key_usage: bool,
    ku_digital_sig: bool,
    ku_key_cert_sign: bool,
    seen_eku: bool,
    has_eku: bool,
    eku_server_auth: bool,
    seen_san: bool,
    has_san: bool,
    san_start: usize,
    san_end: usize,
)
    requires
        spec_exts_walk_inv(
            der, exts_body, ext_cur, exts,
            false, false, false, 0u8,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        spec_raw_ext_valid_at(der, e),
        e.oid_tlv == spec_oid_bc_tlv(),
        spec_parse_basic_constraints_val(der, e.val_body, e.val_end)
            == Some((new_is_ca, new_has_pl, new_pl)),
    ensures
        spec_exts_walk_inv(
            der, exts_body, e_end, spec_seq_push(exts, e),
            true, new_is_ca, new_has_pl, new_pl,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    lemma_ext_oids_distinct();
    let next = exts.push(e);
    let n = exts.len() as int;
    assert(next[n] == e);
    assert forall|k: int| 0 <= k && k + 1 < next.len() implies
        (#[trigger] next[k]).ext_end == next[k + 1].ext_start
    by {
        if k + 1 < n {
            assert(next[k] == exts[k] && next[k + 1] == exts[k + 1]);
        } else {
            assert(k == n - 1 && next[k] == exts[n - 1] && next[k + 1] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() implies spec_raw_ext_valid_at(der, #[trigger] next[k])
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).critical implies
        spec_is_recognized_ext_oid(next[k].oid_tlv)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|i: int, j: int|
        0 <= i < j < next.len() && spec_is_recognized_ext_oid((#[trigger] next[i]).oid_tlv)
        implies next[i].oid_tlv != (#[trigger] next[j]).oid_tlv
    by {
        assert(next[i] == exts[i]);
        if j < n {
            assert(next[j] == exts[j]);
        } else {
            assert(next[j] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_bc_tlv()
        implies spec_parse_basic_constraints_val(der, next[k].val_body, next[k].val_end)
            == Some((new_is_ca, new_has_pl, new_pl))
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    if seen_ku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_ku_tlv()
        implies seen_ku && spec_parse_key_usage_val(der, next[k].val_body, next[k].val_end)
            == Some((ku_digital_sig, ku_key_cert_sign))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_eku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_eku_tlv()
        implies seen_eku && spec_eku_ext_val_sound(der, next[k].val_body, next[k].val_end, eku_server_auth)
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_san {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_san_tlv()
        implies seen_san && spec_parse_san_val(der, next[k].val_body, next[k].val_end)
            == Some((san_start as int, san_end as int))
    by {
        assert(k < n && next[k] == exts[k]);
    }
}

proof fn lemma_exts_walk_step_ku(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    e_end: int,
    exts: Seq<X509RawExtSpec>,
    e: X509RawExtSpec,
    seen_bc: bool,
    is_ca: bool,
    has_path_len: bool,
    path_len: u8,
    new_ku_dig: bool,
    new_ku_kcs: bool,
    seen_eku: bool,
    has_eku: bool,
    eku_server_auth: bool,
    seen_san: bool,
    has_san: bool,
    san_start: usize,
    san_end: usize,
)
    requires
        spec_exts_walk_inv(
            der, exts_body, ext_cur, exts,
            seen_bc, is_ca, has_path_len, path_len,
            false, false, false, false,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        spec_raw_ext_valid_at(der, e),
        e.oid_tlv == spec_oid_ku_tlv(),
        spec_parse_key_usage_val(der, e.val_body, e.val_end) == Some((new_ku_dig, new_ku_kcs)),
    ensures
        spec_exts_walk_inv(
            der, exts_body, e_end, spec_seq_push(exts, e),
            seen_bc, is_ca, has_path_len, path_len,
            true, true, new_ku_dig, new_ku_kcs,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    lemma_ext_oids_distinct();
    let next = exts.push(e);
    let n = exts.len() as int;
    assert(next[n] == e);
    assert forall|k: int| 0 <= k && k + 1 < next.len() implies
        (#[trigger] next[k]).ext_end == next[k + 1].ext_start
    by {
        if k + 1 < n {
            assert(next[k] == exts[k] && next[k + 1] == exts[k + 1]);
        } else {
            assert(k == n - 1 && next[k] == exts[n - 1] && next[k + 1] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() implies spec_raw_ext_valid_at(der, #[trigger] next[k])
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).critical implies
        spec_is_recognized_ext_oid(next[k].oid_tlv)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|i: int, j: int|
        0 <= i < j < next.len() && spec_is_recognized_ext_oid((#[trigger] next[i]).oid_tlv)
        implies next[i].oid_tlv != (#[trigger] next[j]).oid_tlv
    by {
        assert(next[i] == exts[i]);
        if j < n { assert(next[j] == exts[j]); } else { assert(next[j] == e); }
    }
    if seen_bc {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_bc_tlv()
        implies seen_bc && spec_parse_basic_constraints_val(der, next[k].val_body, next[k].val_end)
            == Some((is_ca, has_path_len, path_len))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_ku_tlv()
        implies spec_parse_key_usage_val(der, next[k].val_body, next[k].val_end)
            == Some((new_ku_dig, new_ku_kcs))
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    if seen_eku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_eku_tlv()
        implies seen_eku && spec_eku_ext_val_sound(der, next[k].val_body, next[k].val_end, eku_server_auth)
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_san {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_san_tlv()
        implies seen_san && spec_parse_san_val(der, next[k].val_body, next[k].val_end)
            == Some((san_start as int, san_end as int))
    by {
        assert(k < n && next[k] == exts[k]);
    }
}

proof fn lemma_exts_walk_step_san(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    e_end: int,
    exts: Seq<X509RawExtSpec>,
    e: X509RawExtSpec,
    seen_bc: bool,
    is_ca: bool,
    has_path_len: bool,
    path_len: u8,
    seen_ku: bool,
    has_key_usage: bool,
    ku_digital_sig: bool,
    ku_key_cert_sign: bool,
    seen_eku: bool,
    has_eku: bool,
    eku_server_auth: bool,
    new_san_start: usize,
    new_san_end: usize,
)
    requires
        spec_exts_walk_inv(
            der, exts_body, ext_cur, exts,
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            false, false, 0usize, 0usize,
        ),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        spec_raw_ext_valid_at(der, e),
        e.oid_tlv == spec_oid_san_tlv(),
        spec_parse_san_val(der, e.val_body, e.val_end)
            == Some((new_san_start as int, new_san_end as int)),
    ensures
        spec_exts_walk_inv(
            der, exts_body, e_end, spec_seq_push(exts, e),
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            true, true, new_san_start, new_san_end,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    lemma_ext_oids_distinct();
    let next = exts.push(e);
    let n = exts.len() as int;
    assert(next[n] == e);
    assert forall|k: int| 0 <= k && k + 1 < next.len() implies
        (#[trigger] next[k]).ext_end == next[k + 1].ext_start
    by {
        if k + 1 < n {
            assert(next[k] == exts[k] && next[k + 1] == exts[k + 1]);
        } else {
            assert(k == n - 1 && next[k] == exts[n - 1] && next[k + 1] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() implies spec_raw_ext_valid_at(der, #[trigger] next[k])
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).critical implies
        spec_is_recognized_ext_oid(next[k].oid_tlv)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|i: int, j: int|
        0 <= i < j < next.len() && spec_is_recognized_ext_oid((#[trigger] next[i]).oid_tlv)
        implies next[i].oid_tlv != (#[trigger] next[j]).oid_tlv
    by {
        assert(next[i] == exts[i]);
        if j < n { assert(next[j] == exts[j]); } else { assert(next[j] == e); }
    }
    if seen_bc {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_bc_tlv()
        implies seen_bc && spec_parse_basic_constraints_val(der, next[k].val_body, next[k].val_end)
            == Some((is_ca, has_path_len, path_len))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_ku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_ku_tlv()
        implies seen_ku && spec_parse_key_usage_val(der, next[k].val_body, next[k].val_end)
            == Some((ku_digital_sig, ku_key_cert_sign))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_eku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_eku_tlv()
        implies seen_eku && spec_eku_ext_val_sound(der, next[k].val_body, next[k].val_end, eku_server_auth)
    by {
        assert(k < n && next[k] == exts[k]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_san_tlv()
        implies spec_parse_san_val(der, next[k].val_body, next[k].val_end)
            == Some((new_san_start as int, new_san_end as int))
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
}

proof fn lemma_exts_walk_step_eku(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    e_end: int,
    exts: Seq<X509RawExtSpec>,
    e: X509RawExtSpec,
    seen_bc: bool,
    is_ca: bool,
    has_path_len: bool,
    path_len: u8,
    seen_ku: bool,
    has_key_usage: bool,
    ku_digital_sig: bool,
    ku_key_cert_sign: bool,
    new_eku_sa: bool,
    seen_san: bool,
    has_san: bool,
    san_start: usize,
    san_end: usize,
)
    requires
        spec_exts_walk_inv(
            der, exts_body, ext_cur, exts,
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            false, false, false,
            seen_san, has_san, san_start, san_end,
        ),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        spec_raw_ext_valid_at(der, e),
        e.oid_tlv == spec_oid_eku_tlv(),
        spec_eku_ext_val_sound(der, e.val_body, e.val_end, new_eku_sa),
    ensures
        spec_exts_walk_inv(
            der, exts_body, e_end, spec_seq_push(exts, e),
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            true, true, new_eku_sa,
            seen_san, has_san, san_start, san_end,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    lemma_ext_oids_distinct();
    let next = exts.push(e);
    let n = exts.len() as int;
    assert(next[n] == e);
    assert forall|k: int| 0 <= k && k + 1 < next.len() implies
        (#[trigger] next[k]).ext_end == next[k + 1].ext_start
    by {
        if k + 1 < n {
            assert(next[k] == exts[k] && next[k + 1] == exts[k + 1]);
        } else {
            assert(k == n - 1 && next[k] == exts[n - 1] && next[k + 1] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() implies spec_raw_ext_valid_at(der, #[trigger] next[k])
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).critical implies
        spec_is_recognized_ext_oid(next[k].oid_tlv)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|i: int, j: int|
        0 <= i < j < next.len() && spec_is_recognized_ext_oid((#[trigger] next[i]).oid_tlv)
        implies next[i].oid_tlv != (#[trigger] next[j]).oid_tlv
    by {
        assert(next[i] == exts[i]);
        if j < n { assert(next[j] == exts[j]); } else { assert(next[j] == e); }
    }
    if seen_bc {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_bc_tlv()
        implies seen_bc && spec_parse_basic_constraints_val(der, next[k].val_body, next[k].val_end)
            == Some((is_ca, has_path_len, path_len))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_ku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_ku_tlv()
        implies seen_ku && spec_parse_key_usage_val(der, next[k].val_body, next[k].val_end)
            == Some((ku_digital_sig, ku_key_cert_sign))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_eku_tlv()
        implies spec_eku_ext_val_sound(der, next[k].val_body, next[k].val_end, new_eku_sa)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    if seen_san {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_san_tlv()
        implies seen_san && spec_parse_san_val(der, next[k].val_body, next[k].val_end)
            == Some((san_start as int, san_end as int))
    by {
        assert(k < n && next[k] == exts[k]);
    }
}

proof fn lemma_exts_walk_step_unrecognized(
    der: Seq<u8>,
    exts_body: int,
    ext_cur: int,
    e_end: int,
    exts: Seq<X509RawExtSpec>,
    e: X509RawExtSpec,
    seen_bc: bool,
    is_ca: bool,
    has_path_len: bool,
    path_len: u8,
    seen_ku: bool,
    has_key_usage: bool,
    ku_digital_sig: bool,
    ku_key_cert_sign: bool,
    seen_eku: bool,
    has_eku: bool,
    eku_server_auth: bool,
    seen_san: bool,
    has_san: bool,
    san_start: usize,
    san_end: usize,
)
    requires
        spec_exts_walk_inv(
            der, exts_body, ext_cur, exts,
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
        e.ext_start == ext_cur,
        e.ext_end == e_end,
        spec_raw_ext_valid_at(der, e),
        !spec_is_recognized_ext_oid(e.oid_tlv),
        !e.critical,
    ensures
        spec_exts_walk_inv(
            der, exts_body, e_end, spec_seq_push(exts, e),
            seen_bc, is_ca, has_path_len, path_len,
            seen_ku, has_key_usage, ku_digital_sig, ku_key_cert_sign,
            seen_eku, has_eku, eku_server_auth,
            seen_san, has_san, san_start, san_end,
        ),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    let next = exts.push(e);
    let n = exts.len() as int;
    assert(next[n] == e);
    assert forall|k: int| 0 <= k && k + 1 < next.len() implies
        (#[trigger] next[k]).ext_end == next[k + 1].ext_start
    by {
        if k + 1 < n {
            assert(next[k] == exts[k] && next[k + 1] == exts[k + 1]);
        } else {
            assert(k == n - 1 && next[k] == exts[n - 1] && next[k + 1] == e);
        }
    }
    assert forall|k: int| 0 <= k < next.len() implies spec_raw_ext_valid_at(der, #[trigger] next[k])
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).critical implies
        spec_is_recognized_ext_oid(next[k].oid_tlv)
    by {
        if k < n { assert(next[k] == exts[k]); }
    }
    assert forall|i: int, j: int|
        0 <= i < j < next.len() && spec_is_recognized_ext_oid((#[trigger] next[i]).oid_tlv)
        implies next[i].oid_tlv != (#[trigger] next[j]).oid_tlv
    by {
        assert(next[i] == exts[i]);
        if j < n { assert(next[j] == exts[j]); } else { assert(next[j] == e); }
    }
    if seen_bc {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_bc_tlv()
        implies seen_bc && spec_parse_basic_constraints_val(der, next[k].val_body, next[k].val_end)
            == Some((is_ca, has_path_len, path_len))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_ku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_ku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_ku_tlv()
        implies seen_ku && spec_parse_key_usage_val(der, next[k].val_body, next[k].val_end)
            == Some((ku_digital_sig, ku_key_cert_sign))
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_eku {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_eku_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_eku_tlv()
        implies seen_eku && spec_eku_ext_val_sound(der, next[k].val_body, next[k].val_end, eku_server_auth)
    by {
        assert(k < n && next[k] == exts[k]);
    }
    if seen_san {
        let k0 = choose|k: int| 0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_san_tlv();
        assert(next[k0] == exts[k0]);
    }
    assert forall|k: int| 0 <= k < next.len() && (#[trigger] next[k]).oid_tlv == spec_oid_san_tlv()
        implies seen_san && spec_parse_san_val(der, next[k].val_body, next[k].val_end)
            == Some((san_start as int, san_end as int))
    by {
        assert(k < n && next[k] == exts[k]);
    }
}

proof fn lemma_exts_walk_finish(
    der: Seq<u8>,
    version: u8,
    spki_end: int,
    after_uids: int,
    opt_body: int,
    exts_body: int,
    tbs_end: int,
    c: X509CertParsed,
    exts: Seq<X509RawExtSpec>,
    seen_bc: bool,
    seen_ku: bool,
    seen_eku: bool,
    seen_san: bool,
)
    requires
        version == 2u8,
        after_uids < tbs_end,
        exts_body < tbs_end,
        spec_tbs_unique_ids_advance(der, version, spki_end, tbs_end) == Some(after_uids),
        spec_der_read_tl(der, after_uids) == Some((0xa3u8, opt_body, tbs_end)),
        spec_der_read_tl(der, opt_body) == Some((0x30u8, exts_body, tbs_end)),
        spec_exts_walk_inv(
            der,
            exts_body,
            tbs_end,
            exts,
            seen_bc,
            c.is_ca,
            c.has_path_len,
            c.path_len,
            seen_ku,
            c.has_key_usage,
            c.ku_digital_sig,
            c.ku_key_cert_sign,
            seen_eku,
            c.has_eku,
            c.eku_server_auth,
            seen_san,
            c.has_san,
            c.san_start,
            c.san_end,
        ),
    ensures
        spec_tbs_tail_and_extensions_sound(der, version, spki_end, tbs_end, c),
{
    reveal(spec_seq_push);
    reveal(spec_exts_walk_inv);
    reveal(spec_tbs_tail_and_extensions_sound);
    assert(exts.len() >= 1);
    if seen_bc {
        let k0 = choose|k: int|
            0 <= k < exts.len() && (#[trigger] exts[k]).oid_tlv == spec_oid_bc_tlv();
        assert(spec_parse_basic_constraints_val(der, exts[k0].val_body, exts[k0].val_end)
            == Some((c.is_ca, c.has_path_len, c.path_len)));
    }
    assert(spec_tbs_tail_and_extensions_at(der, version, spki_end, tbs_end, c, exts));
}

proof fn lemma_tbs_tail_no_exts(
    der: Seq<u8>,
    version: u8,
    spki_end: int,
    tbs_end: int,
    c: X509CertParsed,
)
    requires
        spec_tbs_unique_ids_advance(der, version, spki_end, tbs_end) == Some(tbs_end),
        !c.is_ca && !c.has_path_len && c.path_len == 0u8,
        !c.has_key_usage && !c.ku_digital_sig && !c.ku_key_cert_sign,
        !c.has_eku && !c.eku_server_auth,
        !c.has_san && c.san_start == 0usize && c.san_end == 0usize,
    ensures
        spec_tbs_tail_and_extensions_sound(der, version, spki_end, tbs_end, c),
{
    reveal(spec_tbs_tail_and_extensions_sound);
    assert(spec_tbs_tail_and_extensions_at(
        der,
        version,
        spki_end,
        tbs_end,
        c,
        Seq::<X509RawExtSpec>::empty(),
    ));
}

/// Structural & RFC 5280 §4.1–4.2 soundness specification for `x509_parse_cert(der) == Some(c)`.
#[verifier::opaque]
pub open spec fn spec_x509_cert_parsed_sound(der: Seq<u8>, c: X509CertParsed) -> bool {
    &&& c.wf(der.len() as int)
    &&& c.not_before <= c.not_after
    &&& (c.has_path_len ==> c.is_ca && c.path_len < 0x80u8)
    &&& (c.pub_key.alg == X509_KEY_RSA
        ==> spec_rsa_valid_modulus(c.pub_key.rsa_mod@.subrange(0, c.pub_key.rsa_mod_len as int)))
    // Outer Certificate SEQUENCE covering all of `der`
    &&& spec_der_read_tl(der, 0) == Some((0x30u8, c.tbs_start as int, der.len() as int))
    // tbsCertificate SEQUENCE TLV at `c.tbs_start..c.tbs_end`, outer & inner signatureAlgorithm,
    // signatureValue BIT STRING (0 unused bits), version, serialNumber, issuer, validity, subject,
    // SPKI, and [3] Extensions policy & critical-extension soundness
    &&& match spec_der_read_tl(der, c.tbs_start as int) {
        Some((0x30u8, tbs_body_pos, tbs_end)) =>
            tbs_end == c.tbs_end as int
            && match spec_der_read_tl(der, c.tbs_end as int) {
                Some((0x30u8, _alg_body, alg_end)) => {
                    let alg_len = alg_end - (c.tbs_end as int);
                    let in_alg_start = (c.issuer_start as int) - alg_len;
                    &&& spec_x509_parse_sig_alg(der.subrange(c.tbs_end as int, alg_end))
                        == Some(c.sig_alg)
                    &&& c.sig_start >= 1
                    &&& c.sig_start < c.sig_end
                    &&& c.sig_end == der.len()
                    &&& spec_der_read_tl(der, alg_end)
                        == Some((0x03u8, (c.sig_start - 1) as int, c.sig_end as int))
                    &&& der[(c.sig_start - 1) as int] == 0x00u8
                    // Inner TBSCertificate.signature AlgorithmIdentifier matches outer byte-for-byte
                    &&& tbs_body_pos < in_alg_start
                    &&& in_alg_start < c.issuer_start as int
                    &&& (match spec_der_read_tl(der, in_alg_start) {
                        Some((0x30u8, _, in_alg_end)) => in_alg_end == c.issuer_start as int,
                        _ => false,
                    })
                    &&& der.subrange(in_alg_start, c.issuer_start as int)
                        == der.subrange(c.tbs_end as int, alg_end)
                    &&& spec_x509_parse_sig_alg(der.subrange(in_alg_start, c.issuer_start as int))
                        == Some(c.sig_alg)
                    // Issuer, Validity, & Subject Name SEQUENCE TLVs inside tbsCertificate
                    &&& c.issuer_start < c.issuer_end
                    &&& c.issuer_end < c.subject_start
                    &&& c.subject_start < c.subject_end
                    &&& c.subject_end < c.tbs_end
                    &&& (match spec_der_read_tl(der, c.issuer_start as int) {
                        Some((0x30u8, iss_body, iss_end)) =>
                            iss_end == c.issuer_end as int && iss_body < iss_end,
                        _ => false,
                    })
                    &&& spec_tbs_validity_sound(
                        der,
                        c.issuer_end as int,
                        c.subject_start as int,
                        c.not_before,
                        c.not_after,
                    )
                    &&& (match spec_der_read_tl(der, c.subject_start as int) {
                        Some((0x30u8, _sub_body, sub_end)) => sub_end == c.subject_end as int,
                        _ => false,
                    })
                    // TBSCertificate header (version, serialNumber), SubjectPublicKeyInfo,
                    // and [3] Extensions policy & critical-extension soundness
                    &&& (match spec_tbs_header_sound(der, tbs_body_pos, in_alg_start) {
                        Some(ver) =>
                            (match spec_der_read_tl(der, c.subject_end as int) {
                                Some((0x30u8, _spki_body, spki_end)) =>
                                    spki_end <= c.tbs_end as int
                                    && spec_x509_parse_spki(
                                        der.subrange(c.subject_end as int, spki_end),
                                    ) == Some((c.pub_key.alg, spec_x509_pk_view(c.pub_key)))
                                    && spec_tbs_tail_and_extensions_sound(
                                        der,
                                        ver,
                                        spki_end,
                                        c.tbs_end as int,
                                        c,
                                    )
                                    && (c.has_san
                                        ==> c.tbs_start < c.san_start
                                            && c.san_start < c.san_end
                                            && c.san_end <= c.tbs_end
                                            && c.subject_end <= c.san_start
                                            && spec_san_ext_valid(
                                                der,
                                                spki_end,
                                                c.tbs_end as int,
                                                c.san_start as int,
                                                c.san_end as int,
                                            )),
                                _ => false,
                            }),
                        None => false,
                    })
                },
                _ => false,
            },
        _ => false,
    }
}

/// Unpacks `spec_x509_cert_parsed_sound(der, c)` to expose the full DER-level RFC 5280 §4.1–4.2
/// `TBSCertificate` header (`version`, `serialNumber`), `Validity` (`notBefore`, `notAfter` via
/// textbook Gregorian `spec_x509_parse_time`), `SubjectPublicKeyInfo`, and `[3] Extensions`
/// (`BasicConstraints`, `KeyUsage`, `ExtendedKeyUsage`, `SubjectAltName`, duplicate-OID rejection,
/// and unrecognized `critical = TRUE` rejection) witness `exts: Seq<X509RawExtSpec>`.
pub proof fn lemma_x509_cert_parsed_policy_sound(der: Seq<u8>, c: X509CertParsed)
    requires
        spec_x509_cert_parsed_sound(der, c),
    ensures
        c.wf(der.len() as int),
        c.not_before <= c.not_after,
        c.has_path_len ==> (c.is_ca && c.path_len < 0x80u8),
        spec_tbs_validity_sound(
            der,
            c.issuer_end as int,
            c.subject_start as int,
            c.not_before,
            c.not_after,
        ),
        exists|tbs_body_pos: int, in_alg_start: int, version: u8, spki_end: int, exts: Seq<X509RawExtSpec>|
            #![trigger
                spec_tbs_header_sound(der, tbs_body_pos, in_alg_start),
                spec_tbs_tail_and_extensions_at(der, version, spki_end, c.tbs_end as int, c, exts)
            ]
            spec_der_read_tl(der, c.tbs_start as int)
                == Some((0x30u8, tbs_body_pos, c.tbs_end as int))
                && spec_tbs_header_sound(der, tbs_body_pos, in_alg_start) == Some(version)
                && (match spec_der_read_tl(der, c.subject_end as int) {
                    Some((0x30u8, _spki_body, s_end)) => s_end == spki_end,
                    _ => false,
                })
                && spec_tbs_tail_and_extensions_at(
                    der,
                    version,
                    spki_end,
                    c.tbs_end as int,
                    c,
                    exts,
                ),
{
    reveal(spec_x509_cert_parsed_sound);
    reveal(spec_tbs_tail_and_extensions_sound);
    let tbs_body_pos = match spec_der_read_tl(der, c.tbs_start as int) {
        Some((0x30u8, b, _)) => b,
        _ => 0,
    };
    let alg_end = match spec_der_read_tl(der, c.tbs_end as int) {
        Some((0x30u8, _, e)) => e,
        _ => 0,
    };
    let in_alg_start = (c.issuer_start as int) - (alg_end - (c.tbs_end as int));
    let version = match spec_tbs_header_sound(der, tbs_body_pos, in_alg_start) {
        Some(v) => v,
        None => 0u8,
    };
    let spki_end = match spec_der_read_tl(der, c.subject_end as int) {
        Some((0x30u8, _, s_end)) => s_end,
        _ => 0,
    };
    let exts = choose|exts: Seq<X509RawExtSpec>|
        #[trigger] spec_tbs_tail_and_extensions_at(
            der,
            version,
            spki_end,
            c.tbs_end as int,
            c,
            exts,
        );
    assert(spec_tbs_header_sound(der, tbs_body_pos, in_alg_start) == Some(version));
    assert(spec_tbs_tail_and_extensions_at(der, version, spki_end, c.tbs_end as int, c, exts));
}

#[inline(never)]
/// @ct_contract(id = X509ParseEkuExt, len(der = 0..=16384), ret = bool_u8_m3)
pub fn x509_parse_eku_ext(
    der: &[u8],
    val_oct_body: usize,
    e_end: usize,
) -> (res: Option<bool>)
    requires
        val_oct_body <= e_end,
        e_end <= der@.len(),
    ensures
        res matches Some(sa) ==> spec_eku_ext_val_sound(der@, val_oct_body as int, e_end as int, sa),
{
    let oid_kp_server_auth: [u8; 10] = [
        0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01,
    ];
    let oid_any_eku: [u8; 6] = [0x06, 0x04, 0x55, 0x1d, 0x25, 0x00];
    proof {
        reveal(spec_oid_kp_server_auth_tlv);
        reveal(spec_oid_any_eku_tlv);
        assert(oid_kp_server_auth@ =~= spec_oid_kp_server_auth_tlv());
        assert(oid_any_eku@ =~= spec_oid_any_eku_tlv());
    }
    let (eku_tag, eku_len, eku_body) = match der_read_tl(der, val_oct_body) {
        Some(t) => t,
        None => return None,
    };
    if eku_tag != 0x30 || eku_len == 0 || eku_body > e_end || eku_len != e_end - eku_body {
        return None;
    }
    let mut eku_server_auth = false;
    let ghost mut g_kp_oids: Seq<(int, int)> = Seq::empty();
    proof {
        lemma_eku_oids_walk_init(der@, eku_body as int);
    }
    let mut eku_cur = eku_body;
    while eku_cur < e_end
        invariant
            eku_body <= eku_cur <= e_end,
            e_end <= der@.len(),
            oid_kp_server_auth@ == spec_oid_kp_server_auth_tlv(),
            oid_any_eku@ == spec_oid_any_eku_tlv(),
            spec_eku_oids_walk(
                der@,
                eku_body as int,
                eku_cur as int,
                g_kp_oids,
                eku_server_auth,
            ),
        decreases e_end - eku_cur,
    {
        let (kt, kl, kb) = match der_read_tl(der, eku_cur) {
            Some(t) => t,
            None => return None,
        };
        if kt != 0x06 || kl == 0 || kb > e_end || kl > e_end - kb {
            return None;
        }
        let kp_end = kb + kl;
        let kp_tlv_len = kp_end - eku_cur;
        let ghost prev_eku_sa = eku_server_auth;
        proof {
            lemma_ext_oids_distinct();
            assert(der@.subrange(eku_cur as int, kp_end as int).len() == kp_tlv_len as int);
        }
        if (kp_tlv_len == 10 && slice_eq_at(der, eku_cur, &oid_kp_server_auth))
            || (kp_tlv_len == 6 && slice_eq_at(der, eku_cur, &oid_any_eku))
        {
            eku_server_auth = true;
        }
        proof {
            lemma_eku_oids_walk_step(
                der@,
                eku_body as int,
                eku_cur as int,
                kb as int,
                kp_end as int,
                g_kp_oids,
                prev_eku_sa,
                eku_server_auth,
            );
            g_kp_oids = spec_seq_push(g_kp_oids, (eku_cur as int, kp_end as int));
        }
        eku_cur = kp_end;
    }
    proof {
        lemma_eku_oids_walk_finish(
            der@,
            val_oct_body as int,
            eku_body as int,
            e_end as int,
            g_kp_oids,
            eku_server_auth,
        );
    }
    Some(eku_server_auth)
}

/// Strictly parse an X.509v3 ASN.1 DER certificate according to RFC 5280 §4.1–4.2:
/// sequentially walks `TBSCertificate`, enforces `TBSCertificate.signature == signatureAlgorithm`,
/// parses `issuer`, `validity` (`UTCTime`/`GeneralizedTime`), `subject`, `subjectPublicKeyInfo`,
/// and `[3] Extensions` (`BasicConstraints`, `KeyUsage`, `SubjectAltName`, `ExtendedKeyUsage`),
/// rejecting duplicate extensions and any unrecognized `critical = TRUE` extension.
#[verifier::rlimit(200)]
/// @ct_contract(id = X509ParseCert, len(der = 0..=16384), ret = m3_sret_none(0x31f, 1, 2), exit_pub(sret, 0..0x320), alt_exit_pub(sret, 0x31f..1))
pub fn x509_parse_cert(der: &[u8]) -> (res: Option<X509CertParsed>)
    ensures
        res matches Some(c) ==> c.wf(der@.len() as int) && spec_x509_cert_parsed_sound(der@, c),
{
    let total = der.len();
    let (outer_tag, outer_len, p0) = match der_read_tl(der, 0) {
        Some(t) => t,
        None => return None,
    };
    if outer_tag != 0x30 || p0 + outer_len != total {
        return None;
    }

    let (tbs_tag, tbs_body_len, tbs_body_pos) = match der_read_tl(der, p0) {
        Some(t) => t,
        None => return None,
    };
    if tbs_tag != 0x30 {
        return None;
    }
    let tbs_start = p0;
    let tbs_end = tbs_body_pos + tbs_body_len;

    let (alg_tag, alg_body_len, alg_body_pos) = match der_read_tl(der, tbs_end) {
        Some(t) => t,
        None => return None,
    };
    if alg_tag != 0x30 {
        return None;
    }
    let alg_end = alg_body_pos + alg_body_len;
    let alg_len = alg_end - tbs_end;
    let sig_alg = match x509_parse_sig_alg(der, tbs_end, alg_end) {
        Some(a) => a,
        None => return None,
    };

    let (sig_tag, sig_body_len, sig_body_pos) = match der_read_tl(der, alg_end) {
        Some(t) => t,
        None => return None,
    };
    if sig_tag != 0x03 || sig_body_len < 2 || sig_body_pos + sig_body_len != total {
        return None;
    }
    if der[sig_body_pos] != 0x00 {
        return None;
    }
    let sig_start = sig_body_pos + 1;
    let sig_end = sig_body_pos + sig_body_len;

    // Sequential RFC 5280 §4.1 TBSCertificate walk over der[tbs_body_pos..tbs_end]
    let mut cur = tbs_body_pos;
    if cur >= tbs_end {
        return None;
    }

    let (t0, l0, b0) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if b0 + l0 > tbs_end {
        return None;
    }

    let (version, ser_tag, ser_len, ser_body) = if t0 == 0xa0 {
        if l0 != 3 || der[b0] != 0x02 || der[b0 + 1] != 0x01 {
            return None;
        }
        let ver = der[b0 + 2];
        if ver != 1 && ver != 2 {
            return None;
        }
        let after_ver = b0 + l0;
        let (st, sl, sb) = match der_read_tl(der, after_ver) {
            Some(t) => t,
            None => return None,
        };
        if sb + sl > tbs_end {
            return None;
        }
        (ver, st, sl, sb)
    } else {
        (0u8, t0, l0, b0)
    };

    // serialNumber INTEGER
    if ser_tag != 0x02 || ser_len == 0 || ser_len > 21 {
        return None;
    }
    cur = ser_body + ser_len;

    // inner signature AlgorithmIdentifier (MUST match outer signatureAlgorithm byte-for-byte)
    let ghost in_alg_start_g = cur as int;
    let (in_alg_tag, in_alg_len, in_alg_body) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if in_alg_tag != 0x30 || in_alg_body + in_alg_len > tbs_end {
        return None;
    }
    let in_alg_end = in_alg_body + in_alg_len;
    if in_alg_end - cur != alg_len || !slices_eq_in_buf(der, cur, tbs_end, alg_len) {
        return None;
    }
    proof {
        assert(in_alg_start_g == (in_alg_end as int) - (alg_len as int));
        assert(der@.subrange(in_alg_start_g, in_alg_end as int)
            == der@.subrange(tbs_end as int, alg_end as int));
        assert(spec_tbs_header_sound(der@, tbs_body_pos as int, in_alg_start_g) == Some(version));
    }
    cur = in_alg_end;

    // issuer Name SEQUENCE
    let (iss_tag, iss_len, iss_body) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if iss_tag != 0x30 || iss_len == 0 || iss_body + iss_len > tbs_end {
        return None;
    }
    let issuer_start = cur;
    let issuer_end = iss_body + iss_len;
    cur = issuer_end;

    // validity SEQUENCE { notBefore Time, notAfter Time }
    let (val_tag, val_len, val_body) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if val_tag != 0x30 || val_body + val_len > tbs_end {
        return None;
    }
    let val_end = val_body + val_len;
    let (not_before, nb_end) = match x509_parse_time(der, val_body, val_end) {
        Some(t) => t,
        None => return None,
    };
    let (not_after, na_end) = match x509_parse_time(der, nb_end, val_end) {
        Some(t) => t,
        None => return None,
    };
    if na_end != val_end || not_before > not_after {
        return None;
    }
    cur = val_end;

    // subject Name SEQUENCE
    let (sub_tag, sub_len, sub_body) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if sub_tag != 0x30 || sub_body + sub_len > tbs_end {
        return None;
    }
    let subject_start = cur;
    let subject_end = sub_body + sub_len;
    proof {
        assert(spec_tbs_validity_sound(
            der@,
            issuer_end as int,
            subject_start as int,
            not_before,
            not_after,
        ));
    }
    cur = subject_end;

    // subjectPublicKeyInfo SEQUENCE
    let (spki_tag, spki_len, spki_body) = match der_read_tl(der, cur) {
        Some(t) => t,
        None => return None,
    };
    if spki_tag != 0x30 || spki_body + spki_len > tbs_end {
        return None;
    }
    let spki_end = spki_body + spki_len;
    let pub_key = match x509_parse_spki(&der[cur..spki_end]) {
        Some(pk) => pk,
        None => return None,
    };
    cur = spki_end;

    // Optional issuerUniqueID [1], subjectUniqueID [2], and extensions [3]
    let mut is_ca = false;
    let mut has_path_len = false;
    let mut path_len: u8 = 0;
    let mut has_key_usage = false;
    let mut ku_digital_sig = false;
    let mut ku_key_cert_sign = false;
    let mut has_eku = false;
    let mut eku_server_auth = false;
    let mut has_san = false;
    let mut san_start: usize = 0;
    let mut san_end: usize = 0;

    let ghost mut had_exts_g: bool = false;

    if cur < tbs_end {
        let (mut opt_tag, mut opt_len, mut opt_body) = match der_read_tl(der, cur) {
            Some(t) => t,
            None => return None,
        };
        if opt_body + opt_len > tbs_end {
            return None;
        }
        if opt_tag == 0x81 {
            if version < 1 {
                return None;
            }
            cur = opt_body + opt_len;
            if cur < tbs_end {
                let (nt, nl, nb) = match der_read_tl(der, cur) {
                    Some(t) => t,
                    None => return None,
                };
                if nb + nl > tbs_end {
                    return None;
                }
                opt_tag = nt;
                opt_len = nl;
                opt_body = nb;
            }
        }
        if cur < tbs_end && opt_tag == 0x82 {
            if version < 1 {
                return None;
            }
            cur = opt_body + opt_len;
            if cur < tbs_end {
                let (nt, nl, nb) = match der_read_tl(der, cur) {
                    Some(t) => t,
                    None => return None,
                };
                if nb + nl > tbs_end {
                    return None;
                }
                opt_tag = nt;
                opt_len = nl;
                opt_body = nb;
            }
        }
        proof {
            assert(spec_tbs_unique_ids_advance(der@, version, spki_end as int, tbs_end as int)
                == Some(cur as int));
        }
        if cur < tbs_end {
            if opt_tag != 0xa3 || version != 2 || opt_body + opt_len != tbs_end {
                return None;
            }
            let (exts_tag, exts_len, exts_body) = match der_read_tl(der, opt_body) {
                Some(t) => t,
                None => return None,
            };
            if exts_tag != 0x30 || exts_len == 0 || exts_body + exts_len != tbs_end {
                return None;
            }

            let oid_bc: [u8; 5] = [0x06, 0x03, 0x55, 0x1d, 0x13];
            let oid_ku: [u8; 5] = [0x06, 0x03, 0x55, 0x1d, 0x0f];
            let oid_san: [u8; 5] = [0x06, 0x03, 0x55, 0x1d, 0x11];
            let oid_eku: [u8; 5] = [0x06, 0x03, 0x55, 0x1d, 0x25];
            let _oid_kp_server_auth: [u8; 10] = [
                0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01,
            ];
            let _oid_any_eku: [u8; 6] = [0x06, 0x04, 0x55, 0x1d, 0x25, 0x00];

            let mut seen_bc = false;
            let mut seen_ku = false;
            let mut seen_san = false;
            let mut seen_eku = false;

            let ghost mut g_exts: Seq<X509RawExtSpec> = Seq::empty();
            proof {
                had_exts_g = true;
                lemma_ext_oid_arrays_match(
                    oid_bc,
                    oid_ku,
                    oid_san,
                    oid_eku,
                    _oid_kp_server_auth,
                    _oid_any_eku,
                );
                lemma_exts_walk_init(der@, exts_body as int);
            }

            let mut ext_cur = exts_body;
            while ext_cur < tbs_end
                invariant
                    tbs_start < subject_end,
                    subject_end < spki_end,
                    spki_end <= cur < opt_body,
                    opt_body < exts_body,
                    exts_body <= ext_cur <= tbs_end,
                    tbs_start < tbs_end <= total,
                    total == der@.len(),
                    oid_bc@ == spec_oid_bc_tlv(),
                    oid_ku@ == spec_oid_ku_tlv(),
                    oid_san@ == spec_oid_san_tlv(),
                    oid_eku@ == spec_oid_eku_tlv(),
                    _oid_kp_server_auth@ == spec_oid_kp_server_auth_tlv(),
                    _oid_any_eku@ == spec_oid_any_eku_tlv(),
                    spec_der_read_tl(der@, cur as int)
                        == Some((0xa3u8, opt_body as int, tbs_end as int)),
                    spec_der_read_tl(der@, opt_body as int)
                        == Some((0x30u8, exts_body as int, tbs_end as int)),
                    san_start <= san_end,
                    san_end <= total,
                    !seen_bc ==> (!is_ca && !has_path_len && path_len == 0u8),
                    has_path_len ==> (is_ca && path_len < 0x80u8),
                    !seen_ku ==> (!has_key_usage && !ku_digital_sig && !ku_key_cert_sign),
                    !seen_eku ==> (!has_eku && !eku_server_auth),
                    !seen_san ==> (!has_san && san_start == 0usize && san_end == 0usize),
                    has_san ==> (
                        seen_san
                        && tbs_start < san_start
                        && san_start < san_end
                        && san_end <= tbs_end
                        && spki_end < san_start
                        && spec_san_ext_valid(
                            der@,
                            spki_end as int,
                            tbs_end as int,
                            san_start as int,
                            san_end as int,
                        )
                    ),
                    spec_exts_walk_inv(
                        der@,
                        exts_body as int,
                        ext_cur as int,
                        g_exts,
                        seen_bc,
                        is_ca,
                        has_path_len,
                        path_len,
                        seen_ku,
                        has_key_usage,
                        ku_digital_sig,
                        ku_key_cert_sign,
                        seen_eku,
                        has_eku,
                        eku_server_auth,
                        seen_san,
                        has_san,
                        san_start,
                        san_end,
                    ),
                decreases tbs_end - ext_cur,
            {
                let (e_tag, e_len, e_body) = match der_read_tl(der, ext_cur) {
                    Some(t) => t,
                    None => return None,
                };
                if e_tag != 0x30 || e_body + e_len > tbs_end {
                    return None;
                }
                let e_end = e_body + e_len;

                let (oid_tag, oid_len, oid_body) = match der_read_tl(der, e_body) {
                    Some(t) => t,
                    None => return None,
                };
                if oid_tag != 0x06 || oid_len == 0 || oid_body + oid_len > e_end {
                    return None;
                }
                let oid_start = e_body;
                let oid_end = oid_body + oid_len;
                let oid_tlv_len = oid_end - oid_start;

                let (t_next, l_next, b_next) = match der_read_tl(der, oid_end) {
                    Some(t) => t,
                    None => return None,
                };
                if b_next + l_next > e_end {
                    return None;
                }

                let (is_critical, val_oct_tag, val_oct_len, val_oct_body) = if t_next == 0x01 {
                    if l_next != 1 || (der[b_next] != 0xff && der[b_next] != 0x00) {
                        return None;
                    }
                    let crit = der[b_next] == 0xff;
                    let (vt, vl, vb) = match der_read_tl(der, b_next + 1) {
                        Some(t) => t,
                        None => return None,
                    };
                    (crit, vt, vl, vb)
                } else {
                    (false, t_next, l_next, b_next)
                };

                if val_oct_tag != 0x04 || val_oct_body + val_oct_len != e_end {
                    return None;
                }

                let ghost ext_spec_g = X509RawExtSpec {
                    ext_start: ext_cur as int,
                    ext_end: e_end as int,
                    oid_tlv: der@.subrange(oid_start as int, oid_end as int),
                    critical: is_critical,
                    val_body: val_oct_body as int,
                    val_end: e_end as int,
                };
                let ghost mut step_done_g: bool = false;
                proof {
                    lemma_ext_oids_distinct();
                    assert(ext_spec_g.oid_tlv.len() == oid_tlv_len as int);
                    lemma_raw_ext_valid_intro(
                        der@,
                        ext_cur as int,
                        e_body as int,
                        e_end as int,
                        oid_body as int,
                        oid_end as int,
                        t_next,
                        b_next as int,
                        is_critical,
                        val_oct_body as int,
                        ext_spec_g,
                    );
                }

                if oid_tlv_len == 5 && slice_eq_at(der, oid_start, &oid_bc) {
                    if seen_bc {
                        return None;
                    }
                    seen_bc = true;
                    let (bc_tag, bc_len, bc_body) = match der_read_tl(der, val_oct_body) {
                        Some(t) => t,
                        None => return None,
                    };
                    if bc_tag != 0x30 || bc_body + bc_len != e_end {
                        return None;
                    }
                    let mut bc_cur = bc_body;
                    if bc_cur < e_end {
                        let (bt1, bl1, bb1) = match der_read_tl(der, bc_cur) {
                            Some(t) => t,
                            None => return None,
                        };
                        if bb1 + bl1 > e_end {
                            return None;
                        }
                        if bt1 == 0x01 {
                            if bl1 != 1 || (der[bb1] != 0xff && der[bb1] != 0x00) {
                                return None;
                            }
                            is_ca = der[bb1] == 0xff;
                            bc_cur = bb1 + 1;
                        }
                    }
                    if bc_cur < e_end {
                        if !is_ca {
                            return None;
                        }
                        let (bt2, bl2, bb2) = match der_read_tl(der, bc_cur) {
                            Some(t) => t,
                            None => return None,
                        };
                        if bt2 != 0x02 || bl2 != 1 || bb2 + 1 != e_end || der[bb2] >= 0x80 {
                            return None;
                        }
                        has_path_len = true;
                        path_len = der[bb2];
                    }
                    proof {
                        reveal(spec_parse_basic_constraints_val);
                        lemma_exts_walk_step_bc(
                            der@,
                            exts_body as int,
                            ext_cur as int,
                            e_end as int,
                            g_exts,
                            ext_spec_g,
                            is_ca,
                            has_path_len,
                            path_len,
                            seen_ku,
                            has_key_usage,
                            ku_digital_sig,
                            ku_key_cert_sign,
                            seen_eku,
                            has_eku,
                            eku_server_auth,
                            seen_san,
                            has_san,
                            san_start,
                            san_end,
                        );
                        g_exts = spec_seq_push(g_exts, ext_spec_g);
                        step_done_g = true;
                    }
                } else if oid_tlv_len == 5 && slice_eq_at(der, oid_start, &oid_ku) {
                    if seen_ku {
                        return None;
                    }
                    seen_ku = true;
                    has_key_usage = true;
                    let (ku_tag, ku_len, ku_body) = match der_read_tl(der, val_oct_body) {
                        Some(t) => t,
                        None => return None,
                    };
                    if ku_tag != 0x03 || ku_len < 2 || ku_body + ku_len != e_end {
                        return None;
                    }
                    let unused_bits = der[ku_body];
                    if unused_bits > 7 {
                        return None;
                    }
                    let bits0 = der[ku_body + 1];
                    ku_digital_sig = (bits0 & 0x80) != 0 && (ku_len > 2 || unused_bits <= 7);
                    ku_key_cert_sign = ((bits0 & 0x04) != 0) & ((ku_len > 2) | (unused_bits <= 2));
                    proof {
                        lemma_ku_val_intro(
                            der@,
                            val_oct_body as int,
                            ku_body as int,
                            e_end as int,
                            ku_digital_sig,
                            ku_key_cert_sign,
                        );
                        lemma_exts_walk_step_ku(
                            der@,
                            exts_body as int,
                            ext_cur as int,
                            e_end as int,
                            g_exts,
                            ext_spec_g,
                            seen_bc,
                            is_ca,
                            has_path_len,
                            path_len,
                            ku_digital_sig,
                            ku_key_cert_sign,
                            seen_eku,
                            has_eku,
                            eku_server_auth,
                            seen_san,
                            has_san,
                            san_start,
                            san_end,
                        );
                        g_exts = spec_seq_push(g_exts, ext_spec_g);
                        step_done_g = true;
                    }
                } else if oid_tlv_len == 5 && slice_eq_at(der, oid_start, &oid_san) {
                    if seen_san {
                        return None;
                    }
                    seen_san = true;
                    let (san_tag, san_len, san_body) = match der_read_tl(der, val_oct_body) {
                        Some(t) => t,
                        None => return None,
                    };
                    if san_tag != 0x30 || san_len == 0 || san_body + san_len != e_end {
                        return None;
                    }
                    has_san = true;
                    san_start = san_body;
                    san_end = e_end;
                    proof {
                        let vo_pos: int = if t_next == 0x01u8 {
                            (b_next + 1) as int
                        } else {
                            oid_end as int
                        };
                        lemma_san_ext_introduce(
                            der@,
                            cur as int,
                            opt_body as int,
                            exts_body as int,
                            ext_cur as int,
                            e_body as int,
                            oid_end as int,
                            t_next,
                            b_next as int,
                            vo_pos,
                            val_oct_body as int,
                            spki_end as int,
                            tbs_end as int,
                            san_start as int,
                            san_end as int,
                        );
                        lemma_san_val_intro(
                            der@,
                            val_oct_body as int,
                            san_body as int,
                            e_end as int,
                        );
                        lemma_exts_walk_step_san(
                            der@,
                            exts_body as int,
                            ext_cur as int,
                            e_end as int,
                            g_exts,
                            ext_spec_g,
                            seen_bc,
                            is_ca,
                            has_path_len,
                            path_len,
                            seen_ku,
                            has_key_usage,
                            ku_digital_sig,
                            ku_key_cert_sign,
                            seen_eku,
                            has_eku,
                            eku_server_auth,
                            san_start,
                            san_end,
                        );
                        g_exts = spec_seq_push(g_exts, ext_spec_g);
                        step_done_g = true;
                    }
                } else if oid_tlv_len == 5 && slice_eq_at(der, oid_start, &oid_eku) {
                    if seen_eku {
                        return None;
                    }
                    seen_eku = true;
                    has_eku = true;
                    eku_server_auth = match x509_parse_eku_ext(der, val_oct_body, e_end) {
                        Some(sa) => sa,
                        None => return None,
                    };
                    proof {
                        lemma_exts_walk_step_eku(
                            der@,
                            exts_body as int,
                            ext_cur as int,
                            e_end as int,
                            g_exts,
                            ext_spec_g,
                            seen_bc,
                            is_ca,
                            has_path_len,
                            path_len,
                            seen_ku,
                            has_key_usage,
                            ku_digital_sig,
                            ku_key_cert_sign,
                            eku_server_auth,
                            seen_san,
                            has_san,
                            san_start,
                            san_end,
                        );
                        g_exts = spec_seq_push(g_exts, ext_spec_g);
                        step_done_g = true;
                    }
                } else if is_critical {
                    // RFC 5280 §4.2: MUST reject any certificate containing an unrecognized critical extension.
                    return None;
                }

                proof {
                    if !step_done_g {
                        lemma_exts_walk_step_unrecognized(
                            der@,
                            exts_body as int,
                            ext_cur as int,
                            e_end as int,
                            g_exts,
                            ext_spec_g,
                            seen_bc,
                            is_ca,
                            has_path_len,
                            path_len,
                            seen_ku,
                            has_key_usage,
                            ku_digital_sig,
                            ku_key_cert_sign,
                            seen_eku,
                            has_eku,
                            eku_server_auth,
                            seen_san,
                            has_san,
                            san_start,
                            san_end,
                        );
                        g_exts = spec_seq_push(g_exts, ext_spec_g);
                    }
                }

                ext_cur = e_end;
            }
            proof {
                let c_fin = X509CertParsed {
                    tbs_start,
                    tbs_end,
                    sig_alg,
                    sig_start,
                    sig_end,
                    issuer_start,
                    issuer_end,
                    subject_start,
                    subject_end,
                    not_before,
                    not_after,
                    pub_key,
                    is_ca,
                    has_path_len,
                    path_len,
                    has_key_usage,
                    ku_digital_sig,
                    ku_key_cert_sign,
                    has_eku,
                    eku_server_auth,
                    has_san,
                    san_start,
                    san_end,
                    _pad: [0u8, 0, 0, 0, 0, 0],
                };
                lemma_exts_walk_finish(
                    der@,
                    version,
                    spki_end as int,
                    cur as int,
                    opt_body as int,
                    exts_body as int,
                    tbs_end as int,
                    c_fin,
                    g_exts,
                    seen_bc,
                    seen_ku,
                    seen_eku,
                    seen_san,
                );
            }
            cur = tbs_end;
        }
    }

    if cur != tbs_end {
        return None;
    }

    proof {
        let c_out = X509CertParsed {
            tbs_start,
            tbs_end,
            sig_alg,
            sig_start,
            sig_end,
            issuer_start,
            issuer_end,
            subject_start,
            subject_end,
            not_before,
            not_after,
            pub_key,
            is_ca,
            has_path_len,
            path_len,
            has_key_usage,
            ku_digital_sig,
            ku_key_cert_sign,
            has_eku,
            eku_server_auth,
            has_san,
            san_start,
            san_end,
            _pad: [0u8, 0, 0, 0, 0, 0],
        };
        if !had_exts_g {
            lemma_tbs_tail_no_exts(der@, version, spki_end as int, tbs_end as int, c_out);
        }
        reveal(spec_x509_cert_parsed_sound);
    }

    Some(X509CertParsed {
        tbs_start,
        tbs_end,
        sig_alg,
        sig_start,
        sig_end,
        issuer_start,
        issuer_end,
        subject_start,
        subject_end,
        not_before,
        not_after,
        pub_key,
        is_ca,
        has_path_len,
        path_len,
        has_key_usage,
        ku_digital_sig,
        ku_key_cert_sign,
        has_eku,
        eku_server_auth,
        has_san,
        san_start,
        san_end,
        _pad: [0u8, 0, 0, 0, 0, 0],
    })
}

/// Extract the exact UTC `notAfter` Unix timestamp (seconds since 1970-01-01T00:00:00Z)
/// from an X.509 DER certificate.
pub fn x509_extract_not_after_unix(der: &[u8]) -> (res: Option<u64>)
    ensures
        res matches Some(na) ==> exists|c: X509CertParsed|
            #[trigger] spec_x509_cert_parsed_sound(der@, c) && c.not_after == na,
{
    match x509_parse_cert(der) {
        Some(c) => Some(c.not_after),
        None => None,
    }
}

pub open spec fn spec_ascii_lower(b: u8) -> u8 {
    if b >= 0x41u8 && b <= 0x5au8 {
        (b + 32) as u8
    } else {
        b
    }
}

pub open spec fn spec_ascii_eq_ignore_case(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len()
        && forall|i: int|
            0 <= i < a.len() ==> spec_ascii_lower(#[trigger] a[i]) == spec_ascii_lower(b[i])
}

/// RFC 6125 §6.4.3 DNS SAN matching specification (exact case-insensitive match or
/// single leftmost-label `*.suffix` wildcard match).
pub open spec fn spec_dns_name_matches(pattern: Seq<u8>, host: Seq<u8>) -> bool {
    let plen = pattern.len();
    let hlen = host.len();
    if plen == 0 || hlen == 0 {
        false
    } else if pattern[0] == 0x2au8 {
        plen >= 5
            && pattern[1] == 0x2eu8
            && pattern[2] != 0x2eu8
            && pattern[plen - 1] != 0x2eu8
            && (exists|d: int| 2 < d < plen - 1 && #[trigger] pattern[d] == 0x2eu8)
            && {
                let suffix_len = plen - 1;
                let dot_pos = hlen - suffix_len;
                dot_pos >= 1
                    && host[dot_pos] == 0x2eu8
                    && (forall|k: int|
                        0 <= k < dot_pos ==> (#[trigger] host[k] != 0x2eu8 && host[k] != 0x2au8))
                    && spec_ascii_eq_ignore_case(
                        pattern.subrange(1, plen as int),
                        host.subrange(dot_pos, hlen as int),
                    )
            }
    } else if plen == hlen {
        spec_ascii_eq_ignore_case(pattern, host)
    } else {
        false
    }
}


} // verus!
