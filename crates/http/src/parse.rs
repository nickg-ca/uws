use vstd::prelude::*;

use crate::{
    MAX_HEADER_BYTES, METHOD_GET, METHOD_HEAD, PARSE_BAD_REQUEST, PARSE_INCOMPLETE,
    PARSE_METHOD_NOT_ALLOWED, PARSE_OK,
};

verus! {

pub open spec fn spec_ascii_lower(b: u8) -> u8 {
    if b >= 0x41u8 && b <= 0x5au8 {
        (b + 32u8) as u8
    } else {
        b
    }
}

#[inline]
pub fn ascii_lower(b: u8) -> (r: u8)
    ensures
        r == spec_ascii_lower(b),
{
    if b >= 0x41 && b <= 0x5a {
        b + 32
    } else {
        b
    }
}

#[inline(never)]
pub fn slice_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> (a@ =~= b@),
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == a@.len(),
            n == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(never)]
pub fn slice_eq_ignore_ascii_case(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq ==> a@.len() == b@.len(),
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == a@.len(),
            n == b@.len(),
        decreases n - i,
    {
        if ascii_lower(a[i]) != ascii_lower(b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(never)]
pub fn contains_subslice(haystack: &[u8], needle: &[u8]) -> (found: bool)
    ensures
        needle@.len() == 0 ==> found,
        haystack@.len() < needle@.len() ==> !found,
{
    let n = needle.len();
    if n == 0 {
        return true;
    }
    if haystack.len() < n {
        return false;
    }
    let limit = haystack.len() - n;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            n == needle@.len(),
            n > 0,
            limit + n == haystack.len(),
        decreases limit + 1 - i,
    {
        if slice_eq(&haystack[i..i + n], needle) {
            return true;
        }
        i += 1;
    }
    false
}

#[inline(never)]
pub fn contains_subslice_ignore_ascii_case(haystack: &[u8], needle: &[u8]) -> (found: bool)
    ensures
        needle@.len() == 0 ==> found,
        haystack@.len() < needle@.len() ==> !found,
{
    let n = needle.len();
    if n == 0 {
        return true;
    }
    if haystack.len() < n {
        return false;
    }
    let limit = haystack.len() - n;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            n == needle@.len(),
            n > 0,
            limit + n == haystack.len(),
        decreases limit + 1 - i,
    {
        if slice_eq_ignore_ascii_case(&haystack[i..i + n], needle) {
            return true;
        }
        i += 1;
    }
    false
}

#[inline(never)]
pub(crate) fn trim_ascii_ws_bounds(s: &[u8]) -> (res: (usize, usize))
    ensures
        res.0 <= res.1 && res.1 <= s@.len(),
{
    let mut start: usize = 0;
    let mut end: usize = s.len();
    while start < end && (s[start] == 0x20 || s[start] == 0x09)
        invariant
            0 <= start <= end <= s@.len(),
        decreases end - start,
    {
        start += 1;
    }
    while end > start && (s[end - 1] == 0x20 || s[end - 1] == 0x09)
        invariant
            0 <= start <= end <= s@.len(),
        decreases end - start,
    {
        end -= 1;
    }
    (start, end)
}

#[inline(never)]
pub fn trim_ascii_ws(s: &[u8]) -> (r: &[u8])
    ensures
        r@.len() <= s@.len(),
{
    let (start, end) = trim_ascii_ws_bounds(s);
    if start <= end && end <= s.len() {
        &s[start..end]
    } else {
        s
    }
}

// ---------------------------------------------------------------------------
// 2. HTTP/1.1 Request Parser
// ---------------------------------------------------------------------------

pub open spec fn spec_is_crlf_crlf(b: Seq<u8>, pos: int) -> bool {
    &&& 0 <= pos
    &&& pos + 4 <= b.len()
    &&& b[pos] == 0x0du8
    &&& b[pos + 1] == 0x0au8
    &&& b[pos + 2] == 0x0du8
    &&& b[pos + 3] == 0x0au8
}

/// Find the byte offset of `\r\n\r\n` in `buf`.
#[inline(never)]
pub fn find_header_end(buf: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(pos) ==> pos + 4 <= buf@.len() && spec_is_crlf_crlf(buf@, pos as int),
        r is None ==> forall|k: int| 0 <= k <= buf@.len() - 4 ==> !spec_is_crlf_crlf(buf@, k),
{
    if buf.len() < 4 {
        return None;
    }
    let limit = buf.len() - 4;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            limit == buf@.len() - 4,
            forall|k: int| 0 <= k < i ==> !spec_is_crlf_crlf(buf@, k),
        decreases limit + 1 - i,
    {
        if buf[i] == 0x0d && buf[i + 1] == 0x0a && buf[i + 2] == 0x0d && buf[i + 3] == 0x0a {
            assert(spec_is_crlf_crlf(buf@, i as int));
            return Some(i);
        }
        assert(!spec_is_crlf_crlf(buf@, i as int));
        i += 1;
    }
    None
}

/// Find the first `\r\n` in `buf`.
#[inline(never)]
pub fn find_crlf(buf: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(pos) ==> pos + 2 <= buf@.len() && buf@[pos as int] == 0x0du8 && buf@[pos as int + 1] == 0x0au8,
{
    if buf.len() < 2 {
        return None;
    }
    let limit = buf.len() - 2;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            limit == buf@.len() - 2,
        decreases limit + 1 - i,
    {
        if buf[i] == 0x0d && buf[i + 1] == 0x0a {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Find the first occurrence of `byte` in `buf`.
#[inline(never)]
pub fn find_byte(buf: &[u8], byte: u8) -> (r: Option<usize>)
    ensures
        r matches Some(pos) ==> pos < buf@.len() && buf@[pos as int] == byte,
{
    let n = buf.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == buf@.len(),
        decreases n - i,
    {
        if buf[i] == byte {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub open spec fn spec_is_visible_ascii(b: u8) -> bool {
    0x21u8 <= b && b <= 0x7eu8
}

/// Check that every byte in `s` is RFC 9112 §3.2 visible US-ASCII (`VCHAR`, `0x21..=0x7e`),
/// rejecting NUL (`0x00`), C0/DEL control bytes, whitespace, and `obs-text`.
#[inline(never)]
pub fn is_visible_ascii_slice(s: &[u8]) -> (ok: bool)
    ensures
        ok <==> (forall|k: int| 0 <= k < s@.len() ==> #[trigger] spec_is_visible_ascii(s@[k])),
{
    let n = s.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == s@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] spec_is_visible_ascii(s@[k]),
        decreases n - i,
    {
        if s[i] < 0x21 || s[i] > 0x7e {
            assert(!spec_is_visible_ascii(s@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_is_dotdot_at(s: Seq<u8>, k: int) -> bool {
    0 <= k && k + 2 <= s.len() && s[k] == 0x2eu8 && s[k + 1] == 0x2eu8
}

/// Check whether `s` contains a `".."` path-traversal sequence.
#[inline(never)]
pub fn has_dotdot(s: &[u8]) -> (found: bool)
    ensures
        found <==> (exists|k: int| #[trigger] spec_is_dotdot_at(s@, k)),
{
    if s.len() < 2 {
        return false;
    }
    let limit = s.len() - 2;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            limit + 2 == s@.len(),
            forall|k: int| 0 <= k < i ==> !#[trigger] spec_is_dotdot_at(s@, k),
        decreases limit + 1 - i,
    {
        if s[i] == 0x2e && s[i + 1] == 0x2e {
            assert(spec_is_dotdot_at(s@, i as int));
            return true;
        }
        assert(!spec_is_dotdot_at(s@, i as int));
        i += 1;
    }
    false
}

/// Parsed HTTP/1.1 request.
#[derive(Clone, Copy)]
pub struct ParsedRequest<'a> {
    pub status: u8,
    pub method: u8,
    pub path: &'a [u8],
    pub accepts_br: bool,
    pub accepts_gzip: bool,
    pub keep_alive: bool,
    pub if_none_match: Option<&'a [u8]>,
    pub origin_verify: Option<&'a [u8]>,
    pub header_bytes: usize,
}

impl<'a> ParsedRequest<'a> {
    pub open spec fn wf(&self) -> bool {
        self.status == PARSE_OK ==> (
            (self.method == METHOD_GET || self.method == METHOD_HEAD)
            && self.path@.len() >= 1
            && self.path@[0] == 0x2fu8
            && (forall|k: int| 0 <= k < self.path@.len() ==> #[trigger] spec_is_visible_ascii(self.path@[k]))
            && (forall|k: int| !#[trigger] spec_is_dotdot_at(self.path@, k))
        )
    }
}

/// Lifetime-free parsed HTTP/1.1 request using offsets into the caller's request buffer.
#[derive(Clone, Copy)]
pub struct ParsedRequestRange {
    pub status: u8,
    pub method: u8,
    pub accepts_br: bool,
    pub accepts_gzip: bool,
    pub keep_alive: bool,
    pub has_if_none_match: bool,
    pub has_origin_verify: bool,
    pub path_start: usize,
    pub path_len: usize,
    pub if_none_match_start: usize,
    pub if_none_match_len: usize,
    pub origin_verify_start: usize,
    pub origin_verify_len: usize,
    pub header_bytes: usize,
}

impl ParsedRequestRange {
    pub open spec fn wf(&self, buf: Seq<u8>) -> bool {
        &&& self.path_start <= buf.len()
        &&& self.path_start + self.path_len <= buf.len()
        &&& self.if_none_match_start <= buf.len()
        &&& self.if_none_match_start + self.if_none_match_len <= buf.len()
        &&& self.origin_verify_start <= buf.len()
        &&& self.origin_verify_start + self.origin_verify_len <= buf.len()
        &&& self.status == PARSE_OK ==> {
            let p = buf.subrange(self.path_start as int, (self.path_start + self.path_len) as int);
            (self.method == METHOD_GET || self.method == METHOD_HEAD)
            && p.len() >= 1
            && p[0] == 0x2fu8
            && (forall|k: int| 0 <= k < p.len() ==> #[trigger] spec_is_visible_ascii(p[k]))
            && (forall|k: int| !#[trigger] spec_is_dotdot_at(p, k))
        }
    }
}

struct HeaderFlags {
    accepts_br: bool,
    accepts_gzip: bool,
    keep_alive: bool,
    saw_conn_close: bool,
    has_if_none_match: bool,
    saw_if_none_match: bool,
    has_origin_verify: bool,
    saw_origin_verify: bool,
    bad_request: bool,
    host_count: u8,
    if_none_match_start: usize,
    if_none_match_len: usize,
    origin_verify_start: usize,
    origin_verify_len: usize,
}

impl HeaderFlags {
    spec fn bounds_ok(&self, max_len: int) -> bool {
        &&& self.if_none_match_start <= max_len
        &&& self.if_none_match_start + self.if_none_match_len <= max_len
        &&& self.origin_verify_start <= max_len
        &&& self.origin_verify_start + self.origin_verify_len <= max_len
    }
}

#[inline(never)]
fn parse_request_line(req_line: &[u8]) -> (res: (u8, u8, usize, usize, bool))
    ensures
        res.2 <= req_line@.len(),
        res.2 + res.3 <= req_line@.len(),
        res.0 == PARSE_OK ==> {
            let p = req_line@.subrange(res.2 as int, (res.2 + res.3) as int);
            (res.1 == METHOD_GET || res.1 == METHOD_HEAD)
            && p.len() >= 1
            && p[0] == 0x2fu8
            && (forall|k: int| 0 <= k < p.len() ==> #[trigger] spec_is_visible_ascii(p[k]))
            && (forall|k: int| !#[trigger] spec_is_dotdot_at(p, k))
        },
{
    let Some(sp1) = find_byte(req_line, 0x20) else {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    };
    if sp1 == 0 || sp1 >= req_line.len() || req_line.len() - sp1 < 2 {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    }

    let method_bytes = &req_line[..sp1];
    let rest = &req_line[sp1 + 1..];
    let Some(sp2) = find_byte(rest, 0x20) else {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    };
    if sp2 == 0 || sp2 >= rest.len() {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    }

    let raw_target = &rest[..sp2];
    let version = &rest[sp2 + 1..];
    // Require HTTP/1.0 or HTTP/1.1
    let v11: &[u8] = b"HTTP/1.1";
    let v10: &[u8] = b"HTTP/1.0";
    let is_v11 = slice_eq(version, v11);
    if !is_v11 && !slice_eq(version, v10) {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    }

    // Strip optional query string (`?...`) from target, enforcing RFC 9112 §3.2 VCHAR
    // across the entire request-target (rejecting NUL, CTLs, DEL, and non-ASCII bytes).
    let target = match find_byte(raw_target, 0x3f) {
        Some(q) => {
            if q <= raw_target.len() {
                &raw_target[..q]
            } else {
                raw_target
            }
        }
        None => raw_target,
    };
    if !is_visible_ascii_slice(raw_target)
        || target.len() == 0
        || target[0] != 0x2f
        || has_dotdot(target)
    {
        return (PARSE_BAD_REQUEST, 0, 0, 0, false);
    }
    assert(forall|k: int| 0 <= k < target@.len() ==> target@[k] == raw_target@[k]);

    let m_get: &[u8] = b"GET";
    let m_head: &[u8] = b"HEAD";
    let method = if slice_eq(method_bytes, m_get) {
        METHOD_GET
    } else if slice_eq(method_bytes, m_head) {
        METHOD_HEAD
    } else {
        return (PARSE_METHOD_NOT_ALLOWED, 0, 0, 0, false);
    };

    let path_start = sp1 + 1;
    let path_len = target.len();
    proof {
        assert(req_line@.subrange(path_start as int, (path_start + path_len) as int) =~= target@);
    }

    (PARSE_OK, method, path_start, path_len, is_v11)
}

fn has_ascii_ws(s: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        let b = s[i];
        if b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0b || b == 0x0c || b == 0x0d {
            return true;
        }
        i += 1;
    }
    false
}

fn all_ascii_zero(s: &[u8]) -> bool {
    if s.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        if s[i] != b'0' {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(never)]
fn is_ows_after_last_comma(s: &[u8]) -> bool {
    let mut j: usize = s.len();
    while j > 0
        invariant
            0 <= j <= s@.len(),
        decreases j,
    {
        let idx = j - 1;
        let b = s[idx];
        if b == 0x2c {
            return true;
        }
        if b != 0x20 && b != 0x09 {
            return false;
        }
        j = idx;
    }
    true
}

#[inline(never)]
fn is_ows_until_comma(s: &[u8]) -> bool {
    let mut j: usize = 0;
    while j < s.len()
        invariant
            0 <= j <= s@.len(),
        decreases s@.len() - j,
    {
        let b = s[j];
        if b == 0x2c {
            return true;
        }
        if b != 0x20 && b != 0x09 {
            return false;
        }
        j += 1;
    }
    true
}

#[inline(never)]
fn ae_step(
    state: u8,
    b: u8,
    mut q_zero: bool,
    mut q_seen: bool,
    mut q_nz: bool,
) -> (u8, bool, bool, bool, bool) {
    if state == 0 {
        if b == 0x2c {
            return (state, q_zero, q_seen, q_nz, true);
        } else if b == 0x3b {
            return (1, q_zero, q_seen, q_nz, false);
        } else if b != 0x20 && b != 0x09 {
            return (state, false, q_seen, q_nz, true);
        }
        return (state, q_zero, q_seen, q_nz, false);
    } else if state == 1 {
        if b == 0x2c {
            return (state, q_zero, q_seen, q_nz, true);
        } else if b != 0x20 && b != 0x09 && b != 0x3b {
            if b == b'q' || b == b'Q' {
                return (2, q_zero, q_seen, q_nz, false);
            } else {
                return (4, q_zero, q_seen, q_nz, false);
            }
        }
        return (state, q_zero, q_seen, q_nz, false);
    } else if state == 2 {
        if b == b'=' {
            return (3, q_zero, false, false, false);
        } else if b == 0x2c {
            return (state, q_zero, q_seen, q_nz, true);
        } else if b == 0x3b {
            return (1, q_zero, q_seen, q_nz, false);
        }
        return (4, q_zero, q_seen, q_nz, false);
    } else if state == 3 {
        if b == b'0' {
            q_seen = true;
            return (3, q_zero, q_seen, q_nz, false);
        } else if b == b'.' {
            return (3, q_zero, q_seen, q_nz, false);
        } else if b >= b'1' && b <= b'9' {
            q_seen = true;
            q_nz = true;
            return (3, q_zero, q_seen, q_nz, false);
        } else if b == 0x2c {
            if q_seen && !q_nz {
                q_zero = true;
            }
            return (state, q_zero, q_seen, q_nz, true);
        } else if b == 0x3b {
            if q_seen && !q_nz {
                q_zero = true;
            }
            return (1, q_zero, q_seen, q_nz, false);
        } else {
            if (b == 0x20 || b == 0x09) && q_seen && !q_nz {
                q_zero = true;
            }
            return (4, q_zero, q_seen, q_nz, false);
        }
    } else if b == 0x2c {
        return (state, q_zero, q_seen, q_nz, true);
    } else if b == 0x3b {
        return (1, q_zero, q_seen, q_nz, false);
    }
    (state, q_zero, q_seen, q_nz, false)
}

#[inline(never)]
fn is_ae_suffix_allowed(s: &[u8]) -> bool {
    let mut state: u8 = 0;
    let mut q_zero = false;
    let mut q_seen = false;
    let mut q_nz = false;
    let mut j: usize = 0;
    while j < s.len()
        invariant
            0 <= j <= s@.len(),
        decreases s@.len() - j,
    {
        let (ns, nqz, nqs, nqnz, done) = ae_step(state, s[j], q_zero, q_seen, q_nz);
        state = ns;
        q_zero = nqz;
        q_seen = nqs;
        q_nz = nqnz;
        if done {
            return if state == 0 { q_zero || s[j] == 0x2c } else { !q_zero };
        }
        j += 1;
    }
    if state == 3 && q_seen && !q_nz {
        q_zero = true;
    }
    !q_zero
}

#[inline(never)]
fn header_list_has_token_ignore_ascii_case(haystack: &[u8], needle: &[u8]) -> bool {
    let n = needle.len();
    if n == 0 || haystack.len() < n {
        return false;
    }
    let limit = haystack.len() - n;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            n == needle@.len(),
            n > 0,
            limit + n == haystack.len(),
        decreases limit + 1 - i,
    {
        if slice_eq_ignore_ascii_case(&haystack[i..i + n], needle)
            && is_ows_after_last_comma(&haystack[..i])
            && is_ows_until_comma(&haystack[i + n..])
        {
            return true;
        }
        i += 1;
    }
    false
}

#[inline(never)]
fn accept_encoding_allows(haystack: &[u8], needle: &[u8]) -> bool {
    let n = needle.len();
    if n == 0 || haystack.len() < n {
        return false;
    }
    let limit = haystack.len() - n;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            n == needle@.len(),
            n > 0,
            limit + n == haystack.len(),
        decreases limit + 1 - i,
    {
        if slice_eq_ignore_ascii_case(&haystack[i..i + n], needle)
            && is_ows_after_last_comma(&haystack[..i])
            && is_ae_suffix_allowed(&haystack[i + n..])
        {
            return true;
        }
        i += 1;
    }
    false
}

#[inline]
fn is_tchar(b: u8) -> bool {
    (b >= 0x30 && b <= 0x39)
        || (b >= 0x41 && b <= 0x5a)
        || (b >= 0x61 && b <= 0x7a)
        || b == 0x21
        || b == 0x23
        || b == 0x24
        || b == 0x25
        || b == 0x26
        || b == 0x27
        || b == 0x2a
        || b == 0x2b
        || b == 0x2d
        || b == 0x2e
        || b == 0x5e
        || b == 0x5f
        || b == 0x60
        || b == 0x7c
        || b == 0x7e
}

#[inline(never)]
fn all_tchar(s: &[u8]) -> bool {
    if s.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        if !is_tchar(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(never)]
fn has_invalid_header_value_byte(s: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        let b = s[i];
        if (b < 0x20 && b != 0x09) || b == 0x7f {
            return true;
        }
        i += 1;
    }
    false
}

#[inline(never)]
fn apply_header_line(
    out: &mut HeaderFlags,
    line: &[u8],
    line_off: usize,
    is_v11: bool,
    _total_len: Ghost<int>,
)
    requires
        line_off + line@.len() <= _total_len@,
        _total_len@ <= usize::MAX,
        old(out).bounds_ok(_total_len@),
    ensures
        final(out).bounds_ok(_total_len@),
{
    let Some(colon) = find_byte(line, 0x3a) else {
        out.bad_request = true;
        return;
    };
    if colon == 0 || colon >= line.len() {
        out.bad_request = true;
        return;
    }
    let name = &line[..colon];
    if !all_tchar(name) {
        out.bad_request = true;
        return;
    }
    let val_raw = &line[colon + 1..];
    if has_invalid_header_value_byte(val_raw) {
        out.bad_request = true;
        return;
    }
    let (vs, ve) = trim_ascii_ws_bounds(val_raw);
    let h_te: &[u8] = b"transfer-encoding";
    let h_cl: &[u8] = b"content-length";
    let h_host: &[u8] = b"host";
    let h_xov: &[u8] = b"x-origin-verify";
    let h_inm: &[u8] = b"if-none-match";
    if slice_eq_ignore_ascii_case(name, h_te) {
        out.bad_request = true;
        return;
    }
    if slice_eq_ignore_ascii_case(name, h_cl) {
        if vs >= ve || ve > val_raw.len() || !all_ascii_zero(&val_raw[vs..ve]) {
            out.bad_request = true;
        }
        return;
    }
    if slice_eq_ignore_ascii_case(name, h_host) {
        if out.host_count < 2 {
            out.host_count = out.host_count + 1;
        }
        if out.host_count > 1
            || vs >= ve
            || ve > val_raw.len()
            || has_ascii_ws(&val_raw[vs..ve])
        {
            out.bad_request = true;
        }
        return;
    }
    if slice_eq_ignore_ascii_case(name, h_xov) {
        if out.saw_origin_verify {
            out.bad_request = true;
            return;
        }
        out.saw_origin_verify = true;
        if vs < ve && ve <= val_raw.len() {
            out.has_origin_verify = true;
            out.origin_verify_start = line_off + colon + 1 + vs;
            out.origin_verify_len = ve - vs;
        }
        return;
    }
    if vs >= ve || ve > val_raw.len() {
        if slice_eq_ignore_ascii_case(name, h_inm) {
            if out.saw_if_none_match {
                out.bad_request = true;
            }
            out.saw_if_none_match = true;
        }
        return;
    }
    let val = &val_raw[vs..ve];
    let val_start = line_off + colon + 1 + vs;
    let val_len = ve - vs;
    if val_len > 16376 {
        return;
    }
    let h_ae: &[u8] = b"accept-encoding";
    let h_conn: &[u8] = b"connection";
    if slice_eq_ignore_ascii_case(name, h_ae) {
        let tok_br: &[u8] = b"br";
        let tok_gz: &[u8] = b"gzip";
        if accept_encoding_allows(val, tok_br) {
            out.accepts_br = true;
        }
        if accept_encoding_allows(val, tok_gz) {
            out.accepts_gzip = true;
        }
    } else if slice_eq_ignore_ascii_case(name, h_inm) && val_len > 0 {
        if out.saw_if_none_match {
            out.bad_request = true;
        } else {
            out.saw_if_none_match = true;
            out.has_if_none_match = true;
            out.if_none_match_start = val_start;
            out.if_none_match_len = val_len;
        }
    } else if slice_eq_ignore_ascii_case(name, h_conn) {
        let tok_close: &[u8] = b"close";
        let tok_ka: &[u8] = b"keep-alive";
        if header_list_has_token_ignore_ascii_case(val, tok_close) {
            out.saw_conn_close = true;
            out.keep_alive = false;
        } else if !is_v11
            && !out.saw_conn_close
            && header_list_has_token_ignore_ascii_case(val, tok_ka)
        {
            out.keep_alive = true;
        }
    }
}

#[inline(never)]
fn parse_headers(
    out: &mut HeaderFlags,
    headers: &[u8],
    base_off: usize,
    is_v11: bool,
    total_len: Ghost<int>,
)
    requires
        base_off + headers@.len() <= total_len@,
        total_len@ <= usize::MAX,
        old(out).bounds_ok(total_len@),
    ensures
        final(out).bounds_ok(total_len@),
{
    let mut pos: usize = 0;
    while pos < headers.len()
        invariant
            0 <= pos <= headers@.len(),
            base_off + headers@.len() <= total_len@,
            total_len@ <= usize::MAX,
            out.bounds_ok(total_len@),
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
        apply_header_line(out, line, base_off + pos, is_v11, total_len);
        pos = pos + line_len + 2;
    }
}

/// Parse an HTTP/1.x request from `buf` into lifetime-free byte ranges.
#[inline(never)]
pub fn parse_request_ranges(buf: &[u8]) -> (res: ParsedRequestRange)
    ensures
        res.wf(buf@),
        res.status != PARSE_INCOMPLETE ==> res.header_bytes <= buf@.len(),
{
    let Some(hdr_end) = find_header_end(buf) else {
        if buf.len() >= MAX_HEADER_BYTES {
            return ParsedRequestRange {
                status: PARSE_BAD_REQUEST,
                method: 0,
                accepts_br: false,
                accepts_gzip: false,
                keep_alive: false,
                has_if_none_match: false,
                has_origin_verify: false,
                path_start: 0,
                path_len: 0,
                if_none_match_start: 0,
                if_none_match_len: 0,
                origin_verify_start: 0,
                origin_verify_len: 0,
                header_bytes: buf.len(),
            };
        }
        return ParsedRequestRange {
            status: PARSE_INCOMPLETE,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: 0,
        };
    };

    if buf.len() < 4 || hdr_end > buf.len() - 4 {
        return ParsedRequestRange {
            status: PARSE_BAD_REQUEST,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: buf.len(),
        };
    }

    let head_len = hdr_end + 2;
    if head_len > buf.len() {
        return ParsedRequestRange {
            status: PARSE_BAD_REQUEST,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: buf.len(),
        };
    }

    let total_hdr_bytes = hdr_end + 4;
    let head = &buf[..head_len];
    let Some(req_line_end) = find_crlf(head) else {
        return ParsedRequestRange {
            status: PARSE_BAD_REQUEST,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: total_hdr_bytes,
        };
    };
    if head.len() < 2 || req_line_end > head.len() - 2 {
        return ParsedRequestRange {
            status: PARSE_BAD_REQUEST,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: total_hdr_bytes,
        };
    }

    let req_line = &head[..req_line_end];
    let headers = &head[req_line_end + 2..];
    let (status, method, path_start, path_len, is_v11) = parse_request_line(req_line);
    if status != PARSE_OK {
        return ParsedRequestRange {
            status,
            method: 0,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: total_hdr_bytes,
        };
    }

    let mut flags = HeaderFlags {
        accepts_br: false,
        accepts_gzip: false,
        keep_alive: is_v11,
        saw_conn_close: false,
        has_if_none_match: false,
        saw_if_none_match: false,
        has_origin_verify: false,
        saw_origin_verify: false,
        bad_request: false,
        host_count: 0,
        if_none_match_start: 0,
        if_none_match_len: 0,
        origin_verify_start: 0,
        origin_verify_len: 0,
    };
    parse_headers(
        &mut flags,
        headers,
        req_line_end + 2,
        is_v11,
        Ghost(buf@.len() as int),
    );
    if flags.bad_request || (is_v11 && flags.host_count != 1) {
        return ParsedRequestRange {
            status: PARSE_BAD_REQUEST,
            method,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            has_if_none_match: false,
            has_origin_verify: false,
            path_start: 0,
            path_len: 0,
            if_none_match_start: 0,
            if_none_match_len: 0,
            origin_verify_start: 0,
            origin_verify_len: 0,
            header_bytes: total_hdr_bytes,
        };
    }

    proof {
        assert(
            buf@.subrange(path_start as int, (path_start + path_len) as int)
                =~= req_line@.subrange(path_start as int, (path_start + path_len) as int)
        );
    }

    ParsedRequestRange {
        status: PARSE_OK,
        method,
        accepts_br: flags.accepts_br,
        accepts_gzip: flags.accepts_gzip,
        keep_alive: flags.keep_alive,
        has_if_none_match: flags.has_if_none_match,
        has_origin_verify: flags.has_origin_verify,
        path_start,
        path_len,
        if_none_match_start: flags.if_none_match_start,
        if_none_match_len: flags.if_none_match_len,
        origin_verify_start: flags.origin_verify_start,
        origin_verify_len: flags.origin_verify_len,
        header_bytes: total_hdr_bytes,
    }
}

/// Parse an HTTP/1.x request from `buf`.
pub fn parse_request<'a>(buf: &'a [u8]) -> (res: ParsedRequest<'a>)
    ensures
        res.wf(),
        res.status != PARSE_INCOMPLETE ==> res.header_bytes <= buf@.len(),
{
    let r = parse_request_ranges(buf);
    let _buf_len = buf.len();
    let empty_slash: &'static [u8] = b"/";
    if r.status != PARSE_OK {
        return ParsedRequest {
            status: r.status,
            method: r.method,
            path: empty_slash,
            accepts_br: false,
            accepts_gzip: false,
            keep_alive: false,
            if_none_match: None,
            origin_verify: None,
            header_bytes: r.header_bytes,
        };
    }

    let path = &buf[r.path_start..r.path_start + r.path_len];
    let if_none_match = if r.has_if_none_match {
        Some(&buf[r.if_none_match_start..r.if_none_match_start + r.if_none_match_len])
    } else {
        None
    };
    let origin_verify = if r.has_origin_verify {
        Some(&buf[r.origin_verify_start..r.origin_verify_start + r.origin_verify_len])
    } else {
        None
    };

    proof {
        assert(path@ =~= buf@.subrange(r.path_start as int, (r.path_start + r.path_len) as int));
    }

    ParsedRequest {
        status: PARSE_OK,
        method: r.method,
        path,
        accepts_br: r.accepts_br,
        accepts_gzip: r.accepts_gzip,
        keep_alive: r.keep_alive,
        if_none_match,
        origin_verify,
        header_bytes: r.header_bytes,
    }
}

} // verus!
