use uws_content_format::{Content, Entry};
use vstd::prelude::*;

use crate::auth::{ct_barrier_u8, verify_origin_token_ct};
use crate::parse::{
    ParsedRequest, ParsedRequestRange, contains_subslice, find_byte, find_crlf, slice_eq,
    slice_eq_ignore_ascii_case, trim_ascii_ws_bounds,
};
use crate::{MAX_INDEX_PATH_LEN, METHOD_HEAD, PARSE_BAD_REQUEST, PARSE_OK};

verus! {

/// Extract the `"<etag>"` value from a pre-rendered header block (`ETag: "..."\r\n`).
pub fn extract_etag<'a>(headers: &'a [u8]) -> (r: Option<&'a [u8]>)
    ensures
        r matches Some(s) ==> s@.len() >= 2 && s@.len() <= headers@.len(),
{
    let mut pos: usize = 0;
    while pos < headers.len()
        invariant
            0 <= pos <= headers@.len(),
        decreases headers@.len() - pos,
    {
        let rem = &headers[pos..];
        let Some(line_len) = find_crlf(rem) else {
            break;
        };
        if line_len > rem.len() || rem.len() - line_len < 2 {
            break;
        }
        let line = &rem[..line_len];
        if let Some(colon) = find_byte(line, 0x3a) {
            if colon < line.len() {
                let name_raw = &line[..colon];
                let (ns, ne) = trim_ascii_ws_bounds(name_raw);
                let val_raw = &line[colon + 1..];
                let (vs, ve) = trim_ascii_ws_bounds(val_raw);
                if ns < ne && ne <= name_raw.len() && vs < ve && ve <= val_raw.len() {
                    let name = &name_raw[ns..ne];
                    let val = &val_raw[vs..ve];
                    let h_etag: &[u8] = b"etag";
                    if slice_eq_ignore_ascii_case(name, h_etag) && val.len() >= 2 {
                        return Some(val);
                    }
                }
            }
        }
        pos = pos + line_len + 2;
    }
    None
}

/// RFC 9110 §8.8.3.2 weak comparison for `If-None-Match` against a stored `ETag`.
/// Matches verbatim `etag` (strong or weak) and, when `etag` carries a `W/` prefix,
/// the quoted opaque-tag portion without `W/`.
#[inline(never)]
pub fn etag_matches_inm(inm: &[u8], etag: &[u8]) -> bool {
    let m1: u8 = if contains_subslice(inm, etag) { 1 } else { 0 };
    let mut m2: u8 = 0;
    if etag.len() >= 4 {
        if etag[0] == b'W' {
            if etag[1] == b'/' {
                if contains_subslice(inm, &etag[2..]) {
                    m2 = 1;
                }
            }
        }
    }
    (m1 | m2) != 0
}

/// Format `"Content-Length: <n>\r\n\r\n"` directly into `out` and return
/// the number of bytes written (`21 <= len <= 36`).
pub fn format_content_length_header_into(mut n: usize, out: &mut [u8; 36]) -> (len: usize)
    ensures
        21 <= len <= 36,
{
    *out = [0u8; 36];
    // "Content-Length: " (16 bytes)
    let prefix: [u8; 16] = [
        0x43, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d,
        0x4c, 0x65, 0x6e, 0x67, 0x74, 0x68, 0x3a, 0x20,
    ];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
        decreases 16 - i,
    {
        out[i] = prefix[i];
        i += 1;
    }

    let mut digits = [0u8; 16];
    let mut d_len: usize = 0;
    if n == 0 {
        digits[0] = 0x30;
        d_len = 1;
    } else {
        while n > 0 && d_len < 16
            invariant
                0 <= d_len <= 16,
                n > 0 ==> d_len >= 0,
            decreases n,
        {
            let rem = (n % 10) as u8;
            digits[d_len] = 0x30 + rem;
            d_len += 1;
            n = n / 10;
        }
        if d_len == 0 {
            digits[0] = 0x30;
            d_len = 1;
        }
    }

    let mut k: usize = 0;
    while k < d_len
        invariant
            0 <= k <= d_len,
            1 <= d_len <= 16,
        decreases d_len - k,
    {
        out[16 + k] = digits[d_len - 1 - k];
        k += 1;
    }

    let end = 16 + d_len;
    out[end] = 0x0d;
    out[end + 1] = 0x0a;
    out[end + 2] = 0x0d;
    out[end + 3] = 0x0a;
    end + 4
}

/// Format `"Content-Length: <n>\r\n\r\n"` into a 36-byte inline buffer and return
/// the number of bytes written (`21 <= len <= 36`).
pub fn format_content_length_header(n: usize) -> (res: ([u8; 36], usize))
    ensures
        21 <= res.1 <= 36,
{
    let mut buf = [0u8; 36];
    let len = format_content_length_header_into(n, &mut buf);
    (buf, len)
}

#[inline(never)]
fn build_index_candidate(
    out: &mut [u8; MAX_INDEX_PATH_LEN],
    req_path: &[u8],
) -> (total: usize)
    ensures
        total <= MAX_INDEX_PATH_LEN,
{
    let mut n = req_path.len();
    if n == 0 || n > MAX_INDEX_PATH_LEN - 10 {
        return 0;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == req_path@.len(),
            n >= 1,
            n <= MAX_INDEX_PATH_LEN - 10,
        decreases n - i,
    {
        out[i] = req_path[i];
        i += 1;
    }
    if req_path[n - 1] != 0x2f {
        if n > MAX_INDEX_PATH_LEN - 11 {
            return 0;
        }
        out[n] = 0x2f;
        n += 1;
    }
    let suffix: &[u8] = b"index.html";
    let mut j: usize = 0;
    while j < 10
        invariant
            0 <= j <= 10,
            suffix@.len() == 10,
            n + 10 <= MAX_INDEX_PATH_LEN,
        decreases 10 - j,
    {
        out[n + j] = suffix[j];
        j += 1;
    }
    n + 10
}

#[inline(never)]
fn resolve_content_entry_pair<'a>(content: &Content<'a>, req_path: &[u8]) -> (r: (usize, usize))
    requires
        content.wf(),
    ensures
        r.0 <= 1,
        r.0 != 0 ==> (r.1 as int) < uws_content_format::count(content.bytes()),
{
    if req_path.len() == 0 {
        return (0, 0);
    }
    if let Some(idx) = content.find(req_path) {
        return (1, idx);
    }

    let mut candidate = [0u8; MAX_INDEX_PATH_LEN];
    let total = build_index_candidate(&mut candidate, req_path);
    if total == 0 || total > MAX_INDEX_PATH_LEN {
        return (0, 0);
    }
    match content.find(&candidate[..total]) {
        Some(idx) => (1, idx),
        None => (0, 0),
    }
}

/// Resolve `req_path` in `content`:
/// 1. Exact lookup (`content.find(req_path)`),
/// 2. If `req_path` ends with `'/'`, lookup `req_path + "index.html"`,
/// 3. Otherwise, lookup `req_path + "/index.html"`.
pub fn resolve_content_entry<'a>(content: &Content<'a>, req_path: &[u8]) -> (r: Option<usize>)
    requires
        content.wf(),
        req_path@.len() >= 1,
        req_path@[0] == 0x2fu8,
    ensures
        r matches Some(idx) ==> (idx as int) < uws_content_format::count(content.bytes()),
{
    let (found, idx) = resolve_content_entry_pair(content, req_path);
    if found != 0 {
        Some(idx)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// 4. Zero-Copy Multi-Slice Response Plan & Streamer
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct ResponsePlan<'a> {
    pub status_code: u16,
    pub keep_alive: bool,
    pub status_line: &'static [u8],
    pub entry_headers: &'a [u8],
    pub encoding_header: &'static [u8],
    pub len_header: [u8; 36],
    pub len_header_len: usize,
    pub body: &'a [u8],
    pub total_len: usize,
}

impl<'a> ResponsePlan<'a> {
    pub open spec fn wf(&self) -> bool {
        &&& self.len_header_len <= 36
        &&& self.status_line@.len() <= 160
        &&& self.encoding_header@.len() <= 64
        &&& self.entry_headers@.len() <= 0x1000_0000
        &&& self.body@.len() <= 0x4000_0000
        &&& self.total_len == (
            self.status_line@.len()
            + self.entry_headers@.len()
            + self.encoding_header@.len()
            + self.len_header_len
            + self.body@.len()
        )
    }

    #[inline]
    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.total_len,
    {
        self.total_len
    }

    /// Copy up to `dst.len()` bytes of the HTTP response starting at `offset` into `dst`.
    /// Returns the number of bytes written.
    pub fn copy_range(&self, offset: usize, dst: &mut [u8]) -> (written: usize)
        requires
            self.wf(),
        ensures
            final(dst)@.len() == old(dst)@.len(),
            written <= final(dst)@.len(),
            offset < self.total_len && final(dst)@.len() > 0 ==> written > 0,
            offset <= self.total_len ==> offset + written <= self.total_len,
    {
        if offset >= self.total_len || dst.len() == 0 {
            return 0;
        }
        let max_write = if self.total_len - offset < dst.len() {
            self.total_len - offset
        } else {
            dst.len()
        };

        let p0_len = self.status_line.len();
        let p1_len = self.entry_headers.len();
        let p2_len = self.encoding_header.len();
        let p3_len = self.len_header_len;
        let _p4_len = self.body.len();

        let p1_start = p0_len;
        let p2_start = p1_start + p1_len;
        let p3_start = p2_start + p2_len;
        let p4_start = p3_start + p3_len;
        if p3_len > 36 || p4_start + _p4_len != self.total_len {
            return 0;
        }

        let mut w: usize = 0;
        w = copy_slice_segment(self.status_line, 0, offset, max_write, dst, w);
        w = copy_slice_segment(self.entry_headers, p1_start, offset, max_write, dst, w);
        w = copy_slice_segment(self.encoding_header, p2_start, offset, max_write, dst, w);
        w = copy_slice_segment(&self.len_header[..p3_len], p3_start, offset, max_write, dst, w);
        w = copy_slice_segment(self.body, p4_start, offset, max_write, dst, w);
        w
    }
}

#[inline(never)]
fn copy_slice_segment(
    src: &[u8],
    seg_start: usize,
    offset: usize,
    max_write: usize,
    dst: &mut [u8],
    written: usize,
) -> (new_written: usize)
    requires
        written <= max_write,
        max_write <= old(dst)@.len(),
        seg_start <= usize::MAX - src@.len(),
        offset <= usize::MAX - max_write,
        written < max_write ==> offset + written >= seg_start,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written <= new_written <= max_write,
        new_written < max_write ==> offset + new_written >= seg_start + src@.len(),
{
    if written >= max_write || max_write > dst.len() {
        return written;
    }
    let pos = offset + written;
    if pos < seg_start {
        return written;
    }
    let src_off = pos - seg_start;
    if src_off >= src.len() {
        return written;
    }
    let avail = src.len() - src_off;
    let rem = max_write - written;
    let take = if avail < rem { avail } else { rem };
    let mut k: usize = 0;
    while k < take
        invariant
            0 <= k <= take,
            take <= avail,
            take <= rem,
            rem == max_write - written,
            max_write <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            src_off + take <= src@.len(),
            src@.len() <= usize::MAX,
            written <= max_write,
        decreases take - k,
    {
        let si = src_off + k;
        let di = written + k;
        if si >= src.len() || di >= dst.len() {
            break;
        }
        dst[di] = src[si];
        k += 1;
    }
    written + take
}

fn build_plan_for_entry<'a>(
    status_code: u16,
    keep_alive: bool,
    status_line: &'static [u8],
    entry: Entry<'a>,
    is_head: bool,
    accepts_br: bool,
    accepts_gzip: bool,
) -> (plan: ResponsePlan<'a>)
    requires
        status_line@.len() <= 160,
        entry.headers@.len() <= 0x0800_0000,
        entry.identity@.len() <= 0x2000_0000,
        entry.gzip matches Some(gz) ==> gz@.len() <= 0x2000_0000,
        entry.br matches Some(br) ==> br@.len() <= 0x2000_0000,
    ensures
        plan.wf(),
        plan.status_code == status_code,
{
    let enc_none: &'static [u8] = b"";
    let enc_br: &'static [u8] = b"Content-Encoding: br\r\n";
    let enc_gz: &'static [u8] = b"Content-Encoding: gzip\r\n";

    let (encoding_header, chosen_body): (&'static [u8], &'a [u8]) = if accepts_br {
        match entry.br {
            Some(br) => (enc_br, br),
            None => if accepts_gzip {
                match entry.gzip {
                    Some(gz) => (enc_gz, gz),
                    None => (enc_none, entry.identity),
                }
            } else {
                (enc_none, entry.identity)
            },
        }
    } else if accepts_gzip {
        match entry.gzip {
            Some(gz) => (enc_gz, gz),
            None => (enc_none, entry.identity),
        }
    } else {
        (enc_none, entry.identity)
    };

    let (len_header, len_header_len) = format_content_length_header(chosen_body.len());
    let empty_body: &'static [u8] = b"";
    let wire_body: &'a [u8] = if is_head { empty_body } else { chosen_body };

    let total_len = status_line.len()
        + entry.headers.len()
        + encoding_header.len()
        + len_header_len
        + wire_body.len();

    ResponsePlan {
        status_code,
        keep_alive,
        status_line,
        entry_headers: entry.headers,
        encoding_header,
        len_header,
        len_header_len,
        body: wire_body,
        total_len,
    }
}

/// Plan the complete HTTP/1.1 response for a parsed request, optional 64-byte
/// `X-Origin-Verify` shared-secret token, and verified content table.
pub fn plan_response_authenticated<'a>(
    content: &Content<'a>,
    req: &ParsedRequest<'a>,
    required_origin_token: Option<&[u8; 64]>,
) -> (plan: ResponsePlan<'a>)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(),
    ensures
        plan.wf(),
        required_origin_token matches Some(tok)
            && req.status == PARSE_OK
            && !(req.origin_verify matches Some(p) && p@ == tok@)
            ==> plan.status_code == 403,
{
    let empty_bytes: &'static [u8] = b"";

    if req.status == PARSE_BAD_REQUEST {
        let status_line: &'static [u8] =
            b"HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"400 Bad Request\n";
        let (len_header, len_header_len) = format_content_length_header(body.len());
        let wire_body: &'static [u8] = if req.method == METHOD_HEAD {
            empty_bytes
        } else {
            body
        };
        let total_len = status_line.len() + len_header_len + wire_body.len();
        return ResponsePlan {
            status_code: 400,
            keep_alive: false,
            status_line,
            entry_headers: empty_bytes,
            encoding_header: empty_bytes,
            len_header,
            len_header_len,
            body: wire_body,
            total_len,
        };
    }

    if req.status != PARSE_OK {
        let status_line: &'static [u8] =
            b"HTTP/1.1 405 Method Not Allowed\r\nConnection: close\r\nAllow: GET, HEAD\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"405 Method Not Allowed\n";
        let (len_header, len_header_len) = format_content_length_header(body.len());
        let total_len = status_line.len() + len_header_len + body.len();
        return ResponsePlan {
            status_code: 405,
            keep_alive: false,
            status_line,
            entry_headers: empty_bytes,
            encoding_header: empty_bytes,
            len_header,
            len_header_len,
            body,
            total_len,
        };
    }

    let is_head = req.method == METHOD_HEAD;
    let keep_alive = req.keep_alive;

    if let Some(expected_token) = required_origin_token {
        if !verify_origin_token_ct(req.origin_verify, expected_token) {
            let status_line: &'static [u8] =
                b"HTTP/1.1 403 Forbidden\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
            let body: &'static [u8] = b"403 Forbidden\n";
            let (len_header, len_header_len) = format_content_length_header(body.len());
            let wire_body: &'a [u8] = if is_head { empty_bytes } else { body };
            let total_len = status_line.len() + len_header_len + wire_body.len();
            return ResponsePlan {
                status_code: 403,
                keep_alive: false,
                status_line,
                entry_headers: empty_bytes,
                encoding_header: empty_bytes,
                len_header,
                len_header_len,
                body: wire_body,
                total_len,
            };
        }
    }
    if let Some(idx) = resolve_content_entry(content, req.path) {
        let entry = content.entry(idx);

        // Conditional request check (`If-None-Match` against `ETag`).
        if let Some(inm) = req.if_none_match {
            let star: &[u8] = b"*";
            let matched = if slice_eq(inm, star) {
                true
            } else if let Some(etag) = extract_etag(entry.headers) {
                etag_matches_inm(inm, etag)
            } else {
                false
            };
            if matched {
                let status_line: &'static [u8] = if keep_alive {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: keep-alive\r\n"
                } else {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n"
                };
                let mut crlf_buf = [0u8; 36];
                crlf_buf[0] = 0x0d;
                crlf_buf[1] = 0x0a;
                let total_len = status_line.len() + entry.headers.len() + 2;
                return ResponsePlan {
                    status_code: 304,
                    keep_alive,
                    status_line,
                    entry_headers: entry.headers,
                    encoding_header: empty_bytes,
                    len_header: crlf_buf,
                    len_header_len: 2,
                    body: empty_bytes,
                    total_len,
                };
            }
        }

        let status_200: &'static [u8] = if keep_alive {
            b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 200 OK\r\nConnection: close\r\n"
        };
        return build_plan_for_entry(
            200,
            keep_alive,
            status_200,
            entry,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
        );
    }

    // 404 Not Found: use `/404.html` from the content table if present.
    let path_404: &[u8] = b"/404.html";
    if let Some(idx_404) = content.find(path_404) {
        let entry_404 = content.entry(idx_404);
        let status_404: &'static [u8] = if keep_alive {
            b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 404 Not Found\r\nConnection: close\r\n"
        };
        return build_plan_for_entry(
            404,
            keep_alive,
            status_404,
            entry_404,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
        );
    }

    let status_line: &'static [u8] = if keep_alive {
        b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    } else {
        b"HTTP/1.1 404 Not Found\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    };
    let fallback_body: &'static [u8] = b"404 Not Found\n";
    let (len_header, len_header_len) = format_content_length_header(fallback_body.len());
    let wire_body: &'a [u8] = if is_head { empty_bytes } else { fallback_body };
    let total_len = status_line.len() + len_header_len + wire_body.len();
    ResponsePlan {
        status_code: 404,
        keep_alive,
        status_line,
        entry_headers: empty_bytes,
        encoding_header: empty_bytes,
        len_header,
        len_header_len,
        body: wire_body,
        total_len,
    }
}

/// Plan the complete HTTP/1.1 response without origin authentication.
pub fn plan_response<'a>(content: &Content<'a>, req: &ParsedRequest<'a>) -> (plan: ResponsePlan<'a>)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(),
    ensures
        plan.wf(),
{
    plan_response_authenticated(content, req, None)
}

// ---------------------------------------------------------------------------
// 5. Lifetime-Free Cached HTTP Response Plan (O(1) Per-Segment Streaming)
// ---------------------------------------------------------------------------

pub const CACHED_HDR_CAP: usize = 320;

pub const BODY_ENC_IDENTITY: u8 = 0;
pub const BODY_ENC_GZIP: u8 = 1;
pub const BODY_ENC_BR: u8 = 2;

/// Pre-formatted, lifetime-free HTTP/1.1 response plan stored directly inside a
/// TCP/TLS connection slot (`TcpConn` / `TlsTcpConn`) and zero-initializable in `.bss`.
///
/// Computed once when a complete HTTP request arrives so each outgoing segment
/// copies directly from `hdr_bytes` + `Content::entry(entry_idx)` without
/// re-parsing the request, re-verifying `X-Origin-Verify`, or re-searching `Content`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CachedResponse {
    pub status_code: u16,
    pub keep_alive: bool,
    pub hdr_inlined: bool,
    pub has_entry: bool,
    pub has_body: bool,
    pub is_304: bool,
    pub body_encoding: u8,
    pub hdr_bytes: [u8; CACHED_HDR_CAP],
    pub hdr_len: usize,
    pub entry_idx: usize,
    pub len_header: [u8; 36],
    pub _pad: [u8; 4],
    pub len_header_len: usize,
    pub body_len: usize,
    pub total_len: usize,
}

#[inline(never)]
fn copy_header_slice_into(out: &mut [u8; CACHED_HDR_CAP], pos: usize, src: &[u8]) {
    let n = src.len();
    if n == 0 || n > CACHED_HDR_CAP || pos > CACHED_HDR_CAP - n {
        return;
    }
    let mut i: usize = 0;
    let mut cur: usize = pos;
    while i < n && cur < CACHED_HDR_CAP
        invariant
            0 <= i <= n,
            0 <= cur <= CACHED_HDR_CAP,
            n == src@.len(),
        decreases n - i,
    {
        // CT-workaround: prevents tail-call memcpy epilog overlapping RegionValInv at [320..360).
        out[cur] = ct_barrier_u8(src[i]);
        cur += 1;
        i += 1;
    }
}

#[inline(never)]
fn try_pack_headers(
    out: &mut [u8; CACHED_HDR_CAP],
    s0: &[u8],
    s1: &[u8],
    s2: &[u8],
    s3: &[u8],
) -> (r: (usize, usize))
    requires
        s0@.len() <= 160,
        s1@.len() <= 0x0800_0000,
        s2@.len() <= 64,
        s3@.len() <= 64,
    ensures
        (s0@.len() + s1@.len() + s2@.len() + s3@.len() <= CACHED_HDR_CAP) == (r.0 != 0),
        r.0 == 0 || r.0 == 1,
        r.0 != 0 ==> {
            &&& r.1 <= CACHED_HDR_CAP
            &&& r.1 == s0@.len() + s1@.len() + s2@.len() + s3@.len()
        },
        r.0 == 0 ==> r.1 == 0,
{
    let n0 = s0.len();
    let n1 = s1.len();
    let n2 = s2.len();
    let n3 = s3.len();
    if n1 > CACHED_HDR_CAP {
        return (0, 0);
    }
    if n0 > CACHED_HDR_CAP - n1 {
        return (0, 0);
    }
    let off2 = n0 + n1;
    if n2 > CACHED_HDR_CAP - off2 {
        return (0, 0);
    }
    let off3 = off2 + n2;
    if n3 > CACHED_HDR_CAP - off3 {
        return (0, 0);
    }
    let total = off3 + n3;

    copy_header_slice_into(out, 0, s0);
    copy_header_slice_into(out, n0, s1);
    copy_header_slice_into(out, off2, s2);
    copy_header_slice_into(out, off3, s3);

    (1, total)
}

impl CachedResponse {
    pub open spec fn wf(&self) -> bool {
        &&& self.hdr_len <= CACHED_HDR_CAP
        &&& self.len_header_len <= 36
        &&& self.body_encoding <= BODY_ENC_BR
        &&& self.body_len <= 0x2000_0000
        &&& self.total_len <= 0x4000_0000
        &&& (!self.has_body ==> self.body_len == 0)
        &&& (!self.has_entry ==> !self.has_body)
        &&& (self.hdr_inlined ==> self.total_len == self.hdr_len + self.body_len)
    }

    pub open spec fn wf_with_content(&self, content_bytes: Seq<u8>) -> bool {
        &&& self.wf()
        &&& (self.has_entry ==> (self.entry_idx as int) < uws_content_format::count(content_bytes))
        &&& (!self.has_entry ==> self.hdr_inlined)
        &&& self.body_len <= self.total_len
    }

    /// Validate an untrusted `CachedResponse` (e.g. read from a shared buddy ring)
    /// against `content` before streaming bytes via [`CachedResponse::copy_range`].
    pub fn check_wf_exec<'a>(&self, content: &Content<'a>) -> (ok: bool)
        requires
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            ok ==> self.wf(),
            ok ==> self.wf_with_content(content.bytes()),
    {
        if self.hdr_len > CACHED_HDR_CAP
            || self.len_header_len > 36
            || self.body_encoding > BODY_ENC_BR
            || self.body_len > 0x2000_0000
            || self.total_len > 0x4000_0000
        {
            return false;
        }
        if !self.has_body && self.body_len != 0 {
            return false;
        }
        if !self.has_entry && self.has_body {
            return false;
        }
        if !self.has_entry && !self.hdr_inlined {
            return false;
        }
        if self.hdr_inlined {
            if self.total_len != self.hdr_len + self.body_len {
                return false;
            }
        }
        if self.has_entry {
            let n_entries = content.len();
            if self.entry_idx >= n_entries {
                return false;
            }
            let wire_body = select_cached_wire_body(self.body_encoding, content, self.entry_idx);
            let expected_body_len = if self.has_body { wire_body.len() } else { 0 };
            if self.body_len != expected_body_len {
                return false;
            }
            if !self.hdr_inlined {
                let entry_headers =
                    content.entry_range(self.entry_idx, uws_content_format::R_HEADERS);
                let status_len = cached_status_line_len(self.status_code, self.keep_alive);
                let enc_len = cached_encoding_header_len(self.is_304, self.body_encoding);
                let hdr_total = status_len + entry_headers.len() + enc_len + self.len_header_len;
                if self.total_len != hdr_total + expected_body_len {
                    return false;
                }
            }
        }
        self.body_len <= self.total_len
    }

    pub const fn zeroed() -> (r: CachedResponse)
        ensures
            r.wf(),
    {
        CachedResponse {
            status_code: 0,
            keep_alive: false,
            hdr_inlined: false,
            has_entry: false,
            has_body: false,
            is_304: false,
            body_encoding: 0,
            hdr_bytes: [0u8; CACHED_HDR_CAP],
            hdr_len: 0,
            entry_idx: 0,
            len_header: [0u8; 36],
            len_header_len: 0,
            body_len: 0,
            total_len: 0,
            _pad: [0; 4],
        }
    }

    #[inline]
    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.total_len,
    {
        self.total_len
    }

    /// Copy up to `dst.len()` bytes of the cached HTTP response starting at `offset` into `dst`.
    /// Streams in O(1) from `self.hdr_bytes` and `content.entry(self.entry_idx)`.
    pub fn copy_range<'a>(
        &self,
        content: &Content<'a>,
        offset: usize,
        dst: &mut [u8],
    ) -> (written: usize)
        requires
            self.wf(),
            content.wf(),
            content.bytes().len() <= 0x0800_0000,
        ensures
            final(dst)@.len() == old(dst)@.len(),
            written <= final(dst)@.len(),
            offset <= self.total_len ==> offset + written <= self.total_len,
    {
        if offset >= self.total_len || dst.len() == 0 {
            return 0;
        }
        let max_write = if self.total_len - offset < dst.len() {
            self.total_len - offset
        } else {
            dst.len()
        };

        if self.hdr_inlined {
            if self.hdr_len > CACHED_HDR_CAP {
                return 0;
            }
            let mut w: usize = 0;
            w = copy_slice_segment(
                &self.hdr_bytes[..self.hdr_len],
                0,
                offset,
                max_write,
                dst,
                w,
            );
            if w == max_write || !self.has_body || !self.has_entry {
                return w;
            }
            let n_entries = content.len();
            if self.entry_idx >= n_entries {
                return w;
            }
            let wire_body = select_cached_wire_body(self.body_encoding, content, self.entry_idx);
            w = copy_slice_segment(
                wire_body,
                self.hdr_len,
                offset,
                max_write,
                dst,
                w,
            );
            return w;
        }

        // Fallback for custom Content entries whose pre-rendered headers exceed CACHED_HDR_CAP.
        if !self.has_entry || self.len_header_len > 36 {
            return 0;
        }
        let n_entries = content.len();
        if self.entry_idx >= n_entries {
            return 0;
        }
        let entry_headers = content.entry_range(self.entry_idx, uws_content_format::R_HEADERS);
        let wire_body = select_cached_wire_body(self.body_encoding, content, self.entry_idx);
        let status_len = cached_status_line_len(self.status_code, self.keep_alive);
        let enc_len = cached_encoding_header_len(self.is_304, self.body_encoding);
        let body_len = if self.has_body { wire_body.len() } else { 0 };
        let p1_start = status_len;
        let p2_start = p1_start + entry_headers.len();
        let p3_start = p2_start + enc_len;
        let p4_start = p3_start + self.len_header_len;
        let total_len = p4_start + body_len;
        if total_len != self.total_len {
            return 0;
        }
        let mut w: usize = 0;
        w = copy_cached_status_line(self.status_code, self.keep_alive, 0, offset, max_write, dst, w);
        w = copy_slice_segment(entry_headers, p1_start, offset, max_write, dst, w);
        w = copy_cached_encoding_header(
            self.is_304,
            self.body_encoding,
            p2_start,
            offset,
            max_write,
            dst,
            w,
        );
        w = copy_slice_segment(
            &self.len_header[..self.len_header_len],
            p3_start,
            offset,
            max_write,
            dst,
            w,
        );
        if self.has_body {
            w = copy_slice_segment(wire_body, p4_start, offset, max_write, dst, w);
        }
        w
    }
}

#[inline(never)]
fn cached_status_line_len(status_code: u16, keep_alive: bool) -> (len: usize)
    ensures
        len == (if status_code == 304 {
            if keep_alive { 51usize } else { 46usize }
        } else if status_code == 404 {
            if keep_alive { 48usize } else { 43usize }
        } else {
            if keep_alive { 41usize } else { 36usize }
        }),
{
    if status_code == 304 {
        if keep_alive { 51 } else { 46 }
    } else if status_code == 404 {
        if keep_alive { 48 } else { 43 }
    } else {
        if keep_alive { 41 } else { 36 }
    }
}

#[inline(never)]
fn cached_encoding_header_len(is_304: bool, body_encoding: u8) -> (len: usize)
    ensures
        len == (if is_304 || body_encoding == BODY_ENC_IDENTITY {
            0usize
        } else if body_encoding == BODY_ENC_BR {
            22usize
        } else {
            24usize
        }),
{
    if is_304 || body_encoding == BODY_ENC_IDENTITY {
        0
    } else if body_encoding == BODY_ENC_BR {
        22
    } else {
        24
    }
}

#[inline(never)]
fn select_cached_wire_body<'a>(
    body_encoding: u8,
    content: &Content<'a>,
    entry_idx: usize,
) -> (body: &'a [u8])
    requires
        content.wf(),
        entry_idx < uws_content_format::count(content.bytes()),
        content.bytes().len() <= 0x0800_0000,
    ensures
        body@.len() <= content.bytes().len(),
        body@.len() <= 0x0800_0000,
{
    if body_encoding == BODY_ENC_BR {
        let br = content.entry_range(entry_idx, uws_content_format::R_BR);
        if !br.is_empty() {
            return br;
        }
    } else if body_encoding == BODY_ENC_GZIP {
        let gz = content.entry_range(entry_idx, uws_content_format::R_GZIP);
        if !gz.is_empty() {
            return gz;
        }
    }
    content.entry_range(entry_idx, uws_content_format::R_IDENTITY)
}

#[inline(never)]
fn copy_cached_status_line(
    status_code: u16,
    keep_alive: bool,
    seg_start: usize,
    offset: usize,
    max_write: usize,
    dst: &mut [u8],
    written: usize,
) -> (new_written: usize)
    requires
        written <= max_write,
        max_write <= old(dst)@.len(),
        seg_start <= usize::MAX - 64,
        offset <= usize::MAX - max_write,
        written < max_write ==> offset + written >= seg_start,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written <= new_written <= max_write,
        new_written < max_write ==> offset + new_written >= seg_start + (if status_code == 304 {
            if keep_alive { 51usize } else { 46usize }
        } else if status_code == 404 {
            if keep_alive { 48usize } else { 43usize }
        } else {
            if keep_alive { 41usize } else { 36usize }
        }),
{
    if status_code == 304 {
        if keep_alive {
            copy_slice_segment(
                b"HTTP/1.1 304 Not Modified\r\nConnection: keep-alive\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        } else {
            copy_slice_segment(
                b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        }
    } else if status_code == 404 {
        if keep_alive {
            copy_slice_segment(
                b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        } else {
            copy_slice_segment(
                b"HTTP/1.1 404 Not Found\r\nConnection: close\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        }
    } else {
        if keep_alive {
            copy_slice_segment(
                b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        } else {
            copy_slice_segment(
                b"HTTP/1.1 200 OK\r\nConnection: close\r\n",
                seg_start,
                offset,
                max_write,
                dst,
                written,
            )
        }
    }
}

#[inline(never)]
fn copy_cached_encoding_header(
    is_304: bool,
    body_encoding: u8,
    seg_start: usize,
    offset: usize,
    max_write: usize,
    dst: &mut [u8],
    written: usize,
) -> (new_written: usize)
    requires
        written <= max_write,
        max_write <= old(dst)@.len(),
        seg_start <= usize::MAX - 32,
        offset <= usize::MAX - max_write,
        written < max_write ==> offset + written >= seg_start,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written <= new_written <= max_write,
        new_written < max_write ==> offset + new_written >= seg_start + (if is_304 || body_encoding == BODY_ENC_IDENTITY {
            0usize
        } else if body_encoding == BODY_ENC_BR {
            22usize
        } else {
            24usize
        }),
{
    if is_304 || body_encoding == BODY_ENC_IDENTITY {
        written
    } else if body_encoding == BODY_ENC_BR {
        copy_slice_segment(
            b"Content-Encoding: br\r\n",
            seg_start,
            offset,
            max_write,
            dst,
            written,
        )
    } else {
        copy_slice_segment(
            b"Content-Encoding: gzip\r\n",
            seg_start,
            offset,
            max_write,
            dst,
            written,
        )
    }
}

#[inline(always)]
fn build_synthetic_cached_into(
    status_code: u16,
    keep_alive: bool,
    status_line: &'static [u8],
    len_header_len: usize,
    wire_body: &[u8],
    out: &mut CachedResponse,
)
    requires
        status_line@.len() <= 160,
        len_header_len <= 36,
        wire_body@.len() <= 64,
    ensures
        final(out).wf(),
        final(out).status_code == status_code,
{
    let empty_bytes: &[u8] = b"";
    out.hdr_bytes = [0u8; CACHED_HDR_CAP];
    let (inlined_flag, hdr_len) = try_pack_headers(
        &mut out.hdr_bytes,
        status_line,
        empty_bytes,
        &out.len_header[..len_header_len],
        wire_body,
    );
    let inlined = inlined_flag != 0;
    assert(inlined);
    out.status_code = status_code;
    out.keep_alive = keep_alive;
    out.hdr_inlined = inlined;
    out.has_entry = false;
    out.has_body = false;
    out.is_304 = false;
    out.body_encoding = BODY_ENC_IDENTITY;
    out.hdr_len = hdr_len;
    out.entry_idx = 0;
    out.len_header_len = len_header_len;
    out.body_len = 0;
    out.total_len = hdr_len;
    out._pad = [0; 4];
}

fn build_synthetic_cached(
    status_code: u16,
    keep_alive: bool,
    status_line: &'static [u8],
    len_header: [u8; 36],
    len_header_len: usize,
    wire_body: &[u8],
) -> (plan: CachedResponse)
    requires
        status_line@.len() <= 160,
        len_header_len <= 36,
        wire_body@.len() <= 64,
    ensures
        plan.wf(),
        plan.status_code == status_code,
{
    let mut out = CachedResponse::zeroed();
    out.len_header = len_header;
    build_synthetic_cached_into(
        status_code,
        keep_alive,
        status_line,
        len_header_len,
        wire_body,
        &mut out,
    );
    out
}

#[inline(always)]
fn build_cached_for_entry_into<'a>(
    status_code: u16,
    keep_alive: bool,
    status_line: &'static [u8],
    content: &Content<'a>,
    entry_idx: usize,
    is_head: bool,
    accepts_br: bool,
    accepts_gzip: bool,
    out: &mut CachedResponse,
)
    requires
        status_line@.len() <= 160,
        content.wf(),
        entry_idx < uws_content_format::count(content.bytes()),
        content.bytes().len() <= 0x0800_0000,
    ensures
        final(out).wf(),
        final(out).status_code == status_code,
{
    let enc_none: &'static [u8] = b"";
    let enc_br: &'static [u8] = b"Content-Encoding: br\r\n";
    let enc_gz: &'static [u8] = b"Content-Encoding: gzip\r\n";

    let entry_headers = content.entry_range(entry_idx, uws_content_format::R_HEADERS);
    let (body_encoding, encoding_header, chosen_body): (u8, &'static [u8], &'a [u8]) = if accepts_br
    {
        let br = content.entry_range(entry_idx, uws_content_format::R_BR);
        if !br.is_empty() {
            (BODY_ENC_BR, enc_br, br)
        } else if accepts_gzip {
            let gz = content.entry_range(entry_idx, uws_content_format::R_GZIP);
            if !gz.is_empty() {
                (BODY_ENC_GZIP, enc_gz, gz)
            } else {
                (
                    BODY_ENC_IDENTITY,
                    enc_none,
                    content.entry_range(entry_idx, uws_content_format::R_IDENTITY),
                )
            }
        } else {
            (
                BODY_ENC_IDENTITY,
                enc_none,
                content.entry_range(entry_idx, uws_content_format::R_IDENTITY),
            )
        }
    } else if accepts_gzip {
        let gz = content.entry_range(entry_idx, uws_content_format::R_GZIP);
        if !gz.is_empty() {
            (BODY_ENC_GZIP, enc_gz, gz)
        } else {
            (
                BODY_ENC_IDENTITY,
                enc_none,
                content.entry_range(entry_idx, uws_content_format::R_IDENTITY),
            )
        }
    } else {
        (
            BODY_ENC_IDENTITY,
            enc_none,
            content.entry_range(entry_idx, uws_content_format::R_IDENTITY),
        )
    };

    let len_header_len = format_content_length_header_into(chosen_body.len(), &mut out.len_header);
    let body_len: usize = if is_head { 0 } else { chosen_body.len() };
    let has_body: bool = body_len > 0;
    out.hdr_bytes = [0u8; CACHED_HDR_CAP];
    let (inlined_flag, hdr_len) = try_pack_headers(
        &mut out.hdr_bytes,
        status_line,
        entry_headers,
        encoding_header,
        &out.len_header[..len_header_len],
    );
    let hdr_inlined = inlined_flag != 0;
    let hdr_wire_len = status_line.len() + entry_headers.len() + encoding_header.len() + len_header_len;
    let total_len = hdr_wire_len + body_len;

    out.status_code = status_code;
    out.keep_alive = keep_alive;
    out.hdr_inlined = hdr_inlined;
    out.has_entry = true;
    out.has_body = has_body;
    out.is_304 = false;
    out.body_encoding = body_encoding;
    out.hdr_len = hdr_len;
    out.entry_idx = entry_idx;
    out.len_header_len = len_header_len;
    out.body_len = body_len;
    out.total_len = total_len;
    out._pad = [0; 4];
}

fn build_cached_for_entry<'a>(
    status_code: u16,
    keep_alive: bool,
    status_line: &'static [u8],
    content: &Content<'a>,
    entry_idx: usize,
    is_head: bool,
    accepts_br: bool,
    accepts_gzip: bool,
) -> (plan: CachedResponse)
    requires
        status_line@.len() <= 160,
        content.wf(),
        entry_idx < uws_content_format::count(content.bytes()),
        content.bytes().len() <= 0x0800_0000,
    ensures
        plan.wf(),
        plan.status_code == status_code,
{
    let mut out = CachedResponse::zeroed();
    build_cached_for_entry_into(
        status_code,
        keep_alive,
        status_line,
        content,
        entry_idx,
        is_head,
        accepts_br,
        accepts_gzip,
        &mut out,
    );
    out
}

/// Plan a lifetime-free [`CachedResponse`] with optional 64-byte `X-Origin-Verify`
/// constant-time authentication.
pub fn plan_cached_response_authenticated<'a>(
    content: &Content<'a>,
    req: &ParsedRequest<'a>,
    required_origin_token: Option<&[u8; 64]>,
) -> (plan: CachedResponse)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(),
    ensures
        plan.wf(),
        required_origin_token matches Some(tok)
            && req.status == PARSE_OK
            && !(req.origin_verify matches Some(p) && p@ == tok@)
            ==> plan.status_code == 403,
{
    let empty_bytes: &'static [u8] = b"";

    if req.status == PARSE_BAD_REQUEST {
        let status_line: &'static [u8] =
            b"HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"400 Bad Request\n";
        let (len_header, len_header_len) = format_content_length_header(body.len());
        let wire_body: &'static [u8] = if req.method == METHOD_HEAD {
            empty_bytes
        } else {
            body
        };
        return build_synthetic_cached(400, false, status_line, len_header, len_header_len, wire_body);
    }

    if req.status != PARSE_OK {
        let status_line: &'static [u8] =
            b"HTTP/1.1 405 Method Not Allowed\r\nConnection: close\r\nAllow: GET, HEAD\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"405 Method Not Allowed\n";
        let (len_header, len_header_len) = format_content_length_header(body.len());
        return build_synthetic_cached(405, false, status_line, len_header, len_header_len, body);
    }

    let is_head = req.method == METHOD_HEAD;
    let keep_alive = req.keep_alive;

    if let Some(expected_token) = required_origin_token {
        if !verify_origin_token_ct(req.origin_verify, expected_token) {
            let status_line: &'static [u8] =
                b"HTTP/1.1 403 Forbidden\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
            let body: &'static [u8] = b"403 Forbidden\n";
            let (len_header, len_header_len) = format_content_length_header(body.len());
            let wire_body: &'static [u8] = if is_head { empty_bytes } else { body };
            return build_synthetic_cached(
                403,
                false,
                status_line,
                len_header,
                len_header_len,
                wire_body,
            );
        }
    }

    if let Some(idx) = resolve_content_entry(content, req.path) {
        if let Some(inm) = req.if_none_match {
            let entry_headers = content.entry_range(idx, uws_content_format::R_HEADERS);
            let star: &[u8] = b"*";
            let matched = if slice_eq(inm, star) {
                true
            } else if let Some(etag) = extract_etag(entry_headers) {
                etag_matches_inm(inm, etag)
            } else {
                false
            };
            if matched {
                let status_line: &'static [u8] = if keep_alive {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: keep-alive\r\n"
                } else {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n"
                };
                let mut crlf_buf = [0u8; 36];
                crlf_buf[0] = 0x0d;
                crlf_buf[1] = 0x0a;
                let mut hdr_bytes = [0u8; CACHED_HDR_CAP];
                let (inlined_flag, hdr_len) = try_pack_headers(
                    &mut hdr_bytes,
                    status_line,
                    entry_headers,
                    empty_bytes,
                    &crlf_buf[..2],
                );
                let hdr_inlined = inlined_flag != 0;
                let total_len = status_line.len() + entry_headers.len() + 2;
                return CachedResponse {
                    status_code: 304,
                    keep_alive,
                    hdr_inlined,
                    has_entry: true,
                    has_body: false,
                    is_304: true,
                    body_encoding: BODY_ENC_IDENTITY,
                    hdr_bytes,
                    hdr_len,
                    entry_idx: idx,
                    len_header: crlf_buf,
                    len_header_len: 2,
                    body_len: 0,
                    total_len,
                    _pad: [0; 4],
                };
            }
        }

        let status_200: &'static [u8] = if keep_alive {
            b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 200 OK\r\nConnection: close\r\n"
        };
        return build_cached_for_entry(
            200,
            keep_alive,
            status_200,
            content,
            idx,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
        );
    }

    let path_404: &[u8] = b"/404.html";
    if let Some(idx_404) = content.find(path_404) {
        let status_404: &'static [u8] = if keep_alive {
            b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 404 Not Found\r\nConnection: close\r\n"
        };
        return build_cached_for_entry(
            404,
            keep_alive,
            status_404,
            content,
            idx_404,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
        );
    }

    let status_line: &'static [u8] = if keep_alive {
        b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    } else {
        b"HTTP/1.1 404 Not Found\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    };
    let fallback_body: &'static [u8] = b"404 Not Found\n";
    let (len_header, len_header_len) = format_content_length_header(fallback_body.len());
    let wire_body: &'static [u8] = if is_head { empty_bytes } else { fallback_body };
    build_synthetic_cached(404, keep_alive, status_line, len_header, len_header_len, wire_body)
}

/// Plan a lifetime-free [`CachedResponse`] without origin authentication.
pub fn plan_cached_response<'a>(
    content: &Content<'a>,
    req: &ParsedRequest<'a>,
) -> (plan: CachedResponse)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(),
    ensures
        plan.wf(),
{
    plan_cached_response_authenticated(content, req, None)
}

/// Plan a lifetime-free [`CachedResponse`] from lifetime-free [`ParsedRequestRange`] offsets into `buf`,
/// avoiding pointer-slice structs across function boundaries and optional token pointers.
#[inline(always)]
pub fn plan_cached_response_from_ranges<'a>(
    content: &Content<'a>,
    buf: &[u8],
    req: &ParsedRequestRange,
    check_origin_token: bool,
    expected_origin_token: &[u8; 64],
) -> (plan: CachedResponse)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(buf@),
    ensures
        plan.wf(),
        check_origin_token
            && req.status == PARSE_OK
            && !(req.has_origin_verify
                && buf@.subrange(
                    req.origin_verify_start as int,
                    (req.origin_verify_start + req.origin_verify_len) as int,
                ) == expected_origin_token@)
            ==> plan.status_code == 403,
{
    let origin_token_ok = if check_origin_token {
        let ov: Option<&[u8]> = if req.has_origin_verify
            && req.origin_verify_start <= buf.len()
            && req.origin_verify_len <= buf.len() - req.origin_verify_start
        {
            Some(&buf[req.origin_verify_start..req.origin_verify_start + req.origin_verify_len])
        } else {
            None
        };
        verify_origin_token_ct(ov, expected_origin_token)
    } else {
        true
    };
    plan_cached_response_from_ranges_preauth(content, buf, req, check_origin_token, origin_token_ok)
}

#[inline(never)]
pub fn plan_cached_response_from_ranges_preauth<'a>(
    content: &Content<'a>,
    buf: &[u8],
    req: &ParsedRequestRange,
    check_origin_token: bool,
    origin_token_ok: bool,
) -> (plan: CachedResponse)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(buf@),
    ensures
        plan.wf(),
        check_origin_token && req.status == PARSE_OK && !origin_token_ok ==> plan.status_code == 403,
{
    let mut out = CachedResponse::zeroed();
    plan_cached_response_from_ranges_preauth_into(
        content,
        buf,
        req,
        check_origin_token,
        origin_token_ok,
        &mut out,
    );
    out
}

/// Write a planned [`CachedResponse`] directly into caller-owned storage `out`, avoiding
/// a 408-byte stack temporary and `sret` copy.
#[inline(never)]
pub fn plan_cached_response_from_ranges_preauth_into<'a>(
    content: &Content<'a>,
    buf: &[u8],
    req: &ParsedRequestRange,
    check_origin_token: bool,
    origin_token_ok: bool,
    out: &mut CachedResponse,
)
    requires
        content.wf(),
        content.bytes().len() <= 0x0800_0000,
        req.wf(buf@),
    ensures
        final(out).wf(),
        check_origin_token && req.status == PARSE_OK && !origin_token_ok ==> final(out).status_code == 403,
{
    let empty_bytes: &'static [u8] = b"";

    if req.status == PARSE_BAD_REQUEST {
        let status_line: &'static [u8] =
            b"HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"400 Bad Request\n";
        let len_header_len = format_content_length_header_into(body.len(), &mut out.len_header);
        let wire_body: &'static [u8] = if req.method == METHOD_HEAD {
            empty_bytes
        } else {
            body
        };
        build_synthetic_cached_into(400, false, status_line, len_header_len, wire_body, out);
        return;
    }

    if req.status != PARSE_OK {
        let status_line: &'static [u8] =
            b"HTTP/1.1 405 Method Not Allowed\r\nConnection: close\r\nAllow: GET, HEAD\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"405 Method Not Allowed\n";
        let len_header_len = format_content_length_header_into(body.len(), &mut out.len_header);
        build_synthetic_cached_into(405, false, status_line, len_header_len, body, out);
        return;
    }

    let is_head = req.method == METHOD_HEAD;
    let keep_alive = req.keep_alive;

    if check_origin_token && !origin_token_ok {
        let status_line: &'static [u8] =
            b"HTTP/1.1 403 Forbidden\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"403 Forbidden\n";
        let len_header_len = format_content_length_header_into(body.len(), &mut out.len_header);
        let wire_body: &'static [u8] = if is_head { empty_bytes } else { body };
        build_synthetic_cached_into(403, false, status_line, len_header_len, wire_body, out);
        return;
    }

    if req.path_start > buf.len()
        || req.path_len == 0
        || req.path_len > buf.len() - req.path_start
    {
        let status_line: &'static [u8] =
            b"HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"400 Bad Request\n";
        let len_header_len = format_content_length_header_into(body.len(), &mut out.len_header);
        let wire_body: &'static [u8] = if is_head { empty_bytes } else { body };
        build_synthetic_cached_into(400, false, status_line, len_header_len, wire_body, out);
        return;
    }

    let path = &buf[req.path_start..req.path_start + req.path_len];
    if path[0] != 0x2f {
        let status_line: &'static [u8] =
            b"HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n";
        let body: &'static [u8] = b"400 Bad Request\n";
        let len_header_len = format_content_length_header_into(body.len(), &mut out.len_header);
        build_synthetic_cached_into(400, false, status_line, len_header_len, body, out);
        return;
    }

    let (found_entry, idx) = resolve_content_entry_pair(content, path);
    if found_entry != 0 {
        if req.has_if_none_match
            && req.if_none_match_start <= buf.len()
            && req.if_none_match_len <= buf.len() - req.if_none_match_start
        {
            let inm = &buf[req.if_none_match_start..req.if_none_match_start + req.if_none_match_len];
            let entry_headers = content.entry_range(idx, uws_content_format::R_HEADERS);
            let star: &[u8] = b"*";
            let matched = if slice_eq(inm, star) {
                true
            } else if let Some(etag) = extract_etag(entry_headers) {
                etag_matches_inm(inm, etag)
            } else {
                false
            };
            if matched {
                let status_line: &'static [u8] = if keep_alive {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: keep-alive\r\n"
                } else {
                    b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n"
                };
                out.len_header = [0u8; 36];
                out.len_header[0] = 0x0d;
                out.len_header[1] = 0x0a;
                out.hdr_bytes = [0u8; CACHED_HDR_CAP];
                let (inlined_flag, hdr_len) = try_pack_headers(
                    &mut out.hdr_bytes,
                    status_line,
                    entry_headers,
                    empty_bytes,
                    &out.len_header[..2],
                );
                let hdr_inlined = inlined_flag != 0;
                let total_len = status_line.len() + entry_headers.len() + 2;
                out.status_code = 304;
                out.keep_alive = keep_alive;
                out.hdr_inlined = hdr_inlined;
                out.has_entry = true;
                out.has_body = false;
                out.is_304 = true;
                out.body_encoding = BODY_ENC_IDENTITY;
                out.hdr_len = hdr_len;
                out.entry_idx = idx;
                out.len_header_len = 2;
                out.body_len = 0;
                out.total_len = total_len;
                out._pad = [0; 4];
                return;
            }
        }

        let status_200: &'static [u8] = if keep_alive {
            b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 200 OK\r\nConnection: close\r\n"
        };
        build_cached_for_entry_into(
            200,
            keep_alive,
            status_200,
            content,
            idx,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
            out,
        );
        return;
    }

    let path_404: &[u8] = b"/404.html";
    if let Some(idx_404) = content.find(path_404) {
        let status_404: &'static [u8] = if keep_alive {
            b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 404 Not Found\r\nConnection: close\r\n"
        };
        build_cached_for_entry_into(
            404,
            keep_alive,
            status_404,
            content,
            idx_404,
            is_head,
            req.accepts_br,
            req.accepts_gzip,
            out,
        );
        return;
    }

    let status_line: &'static [u8] = if keep_alive {
        b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    } else {
        b"HTTP/1.1 404 Not Found\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n"
    };
    let fallback_body: &'static [u8] = b"404 Not Found\n";
    let len_header_len = format_content_length_header_into(fallback_body.len(), &mut out.len_header);
    let wire_body: &'static [u8] = if is_head { empty_bytes } else { fallback_body };
    build_synthetic_cached_into(404, keep_alive, status_line, len_header_len, wire_body, out);
}

} // verus!

const _: () = {
    use core::mem::{align_of, offset_of, size_of};
    assert!(size_of::<CachedResponse>() == 408);
    assert!(align_of::<CachedResponse>() == 8);
    assert!(offset_of!(CachedResponse, hdr_bytes) == 8);
    assert!(offset_of!(CachedResponse, hdr_len) == 328);
    assert!(offset_of!(CachedResponse, entry_idx) == 336);
    assert!(offset_of!(CachedResponse, len_header) == 344);
    assert!(offset_of!(CachedResponse, len_header_len) == 384);
    assert!(offset_of!(CachedResponse, body_len) == 392);
    assert!(offset_of!(CachedResponse, total_len) == 400);
};

const _: () = {
    let field_sum = core::mem::size_of::<u16>()
        + 5 * core::mem::size_of::<bool>()
        + core::mem::size_of::<u8>()
        + core::mem::size_of::<[u8; CACHED_HDR_CAP]>()
        + 5 * core::mem::size_of::<usize>()
        + core::mem::size_of::<[u8; 36]>()
        + core::mem::size_of::<[u8; 4]>();
    assert!(field_sum == 408);
    assert!(core::mem::size_of::<CachedResponse>() == 408);
};
