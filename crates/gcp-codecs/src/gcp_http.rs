//! Decimal formatters and GCE Metadata / Guest Attributes / Secret Manager HTTP/1.1 request builders.

use vstd::prelude::*;

use crate::ct::copy_slice;

verus! {

// ===========================================================================
// 5. GCP Metadata, Secret Manager, and Cloud DNS HTTP/1.1 Request Builders
// ===========================================================================

/// Format `val` (`<= 99999`) as decimal ASCII digits into `out[..len]`.
pub fn format_usize_dec(val: usize, out: &mut [u8; 10]) -> (len: usize)
    requires
        val <= 99999,
    ensures
        1 <= len <= 5,
{
    if val < 10 {
        out[0] = 0x30 + (val as u8);
        1
    } else if val < 100 {
        out[0] = 0x30 + ((val / 10) as u8);
        out[1] = 0x30 + ((val % 10) as u8);
        2
    } else if val < 1000 {
        out[0] = 0x30 + ((val / 100) as u8);
        out[1] = 0x30 + (((val / 10) % 10) as u8);
        out[2] = 0x30 + ((val % 10) as u8);
        3
    } else if val < 10000 {
        out[0] = 0x30 + ((val / 1000) as u8);
        out[1] = 0x30 + (((val / 100) % 10) as u8);
        out[2] = 0x30 + (((val / 10) % 10) as u8);
        out[3] = 0x30 + ((val % 10) as u8);
        4
    } else {
        out[0] = 0x30 + ((val / 10000) as u8);
        out[1] = 0x30 + (((val / 1000) % 10) as u8);
        out[2] = 0x30 + (((val / 100) % 10) as u8);
        out[3] = 0x30 + (((val / 10) % 10) as u8);
        out[4] = 0x30 + ((val % 10) as u8);
        5
    }
}

/// Format any `u64` (e.g. a UTC Unix epoch timestamp) as 1..20 ASCII decimal digits into `out[..len]`.
pub fn format_u64_dec(val: u64, out: &mut [u8; 20]) -> (len: usize)
    ensures
        1 <= len <= 20,
{
    if val == 0 {
        out[0] = 0x30;
        return 1;
    }
    let mut rev = [0u8; 20];
    let mut n: usize = 0;
    let mut v = val;
    while v > 0 && n < 20
        invariant
            0 <= n <= 20,
            n == 0 ==> v > 0,
        decreases 20 - n,
    {
        rev[n] = 0x30 + ((v % 10) as u8);
        v = v / 10;
        n += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            1 <= n <= 20,
        decreases n - i,
    {
        out[i] = rev[n - 1 - i];
        i += 1;
    }
    n
}

/// Build an HTTP/1.1 `GET` request to the GCE Metadata Server (`169.254.169.254:80`)
/// to fetch the default service account's OAuth2 bearer token.
pub fn build_metadata_token_request(out: &mut [u8; 256]) -> (len: usize)
    ensures
        1 <= len <= 256,
{
    let req: [u8; 143] = [
        0x47, 0x45, 0x54, 0x20, 0x2f, 0x63, 0x6f, 0x6d, 0x70, 0x75, 0x74, 0x65, 0x4d, 0x65, 0x74,
        0x61, 0x64, 0x61, 0x74, 0x61, 0x2f, 0x76, 0x31, 0x2f, 0x69, 0x6e, 0x73, 0x74, 0x61, 0x6e,
        0x63, 0x65, 0x2f, 0x73, 0x65, 0x72, 0x76, 0x69, 0x63, 0x65, 0x2d, 0x61, 0x63, 0x63, 0x6f,
        0x75, 0x6e, 0x74, 0x73, 0x2f, 0x64, 0x65, 0x66, 0x61, 0x75, 0x6c, 0x74, 0x2f, 0x74, 0x6f,
        0x6b, 0x65, 0x6e, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x31, 0x2e, 0x31, 0x0d, 0x0a, 0x48,
        0x6f, 0x73, 0x74, 0x3a, 0x20, 0x31, 0x36, 0x39, 0x2e, 0x32, 0x35, 0x34, 0x2e, 0x31, 0x36,
        0x39, 0x2e, 0x32, 0x35, 0x34, 0x0d, 0x0a, 0x4d, 0x65, 0x74, 0x61, 0x64, 0x61, 0x74, 0x61,
        0x2d, 0x46, 0x6c, 0x61, 0x76, 0x6f, 0x72, 0x3a, 0x20, 0x47, 0x6f, 0x6f, 0x67, 0x6c, 0x65,
        0x0d, 0x0a, 0x43, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x3a, 0x20, 0x63,
        0x6c, 0x6f, 0x73, 0x65, 0x0d, 0x0a, 0x0d, 0x0a,
    ];
    copy_slice(out, 0, &req)
}

/// Build an HTTP/1.1 `PUT` request to the GCE Metadata Server (`169.254.169.254:80`)
/// to write a guest-attribute heartbeat value (`namespace_key`, e.g. `b"uws/heartbeat"`).
pub fn build_metadata_guest_attr_put_request(
    namespace_key: &[u8],
    value: &[u8],
    out: &mut [u8; 512],
) -> (res: Option<usize>)
    requires
        1 <= namespace_key@.len() <= 64,
        value@.len() <= 128,
    ensures
        res matches Some(n) ==> 1 <= n <= 512,
{
    if namespace_key.len() == 0 || namespace_key.len() > 64 || value.len() > 128 {
        return None;
    }
    // "PUT /computeMetadata/v1/instance/guest-attributes/" (50 bytes)
    let p1: [u8; 50] = [
        0x50, 0x55, 0x54, 0x20, 0x2f, 0x63, 0x6f, 0x6d, 0x70, 0x75, 0x74, 0x65, 0x4d, 0x65, 0x74,
        0x61, 0x64, 0x61, 0x74, 0x61, 0x2f, 0x76, 0x31, 0x2f, 0x69, 0x6e, 0x73, 0x74, 0x61, 0x6e,
        0x63, 0x65, 0x2f, 0x67, 0x75, 0x65, 0x73, 0x74, 0x2d, 0x61, 0x74, 0x74, 0x72, 0x69, 0x62,
        0x75, 0x74, 0x65, 0x73, 0x2f,
    ];
    // " HTTP/1.1\r\nHost: 169.254.169.254\r\nMetadata-Flavor: Google\r\nContent-Length: " (75 bytes)
    let p2: [u8; 75] = [
        0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x31, 0x2e, 0x31, 0x0d, 0x0a, 0x48, 0x6f, 0x73, 0x74,
        0x3a, 0x20, 0x31, 0x36, 0x39, 0x2e, 0x32, 0x35, 0x34, 0x2e, 0x31, 0x36, 0x39, 0x2e, 0x32,
        0x35, 0x34, 0x0d, 0x0a, 0x4d, 0x65, 0x74, 0x61, 0x64, 0x61, 0x74, 0x61, 0x2d, 0x46, 0x6c,
        0x61, 0x76, 0x6f, 0x72, 0x3a, 0x20, 0x47, 0x6f, 0x6f, 0x67, 0x6c, 0x65, 0x0d, 0x0a, 0x43,
        0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x4c, 0x65, 0x6e, 0x67, 0x74, 0x68, 0x3a, 0x20,
    ];
    // "\r\nConnection: close\r\n\r\n" (23 bytes)
    let p3: [u8; 23] = [
        0x0d, 0x0a, 0x43, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x3a, 0x20, 0x63,
        0x6c, 0x6f, 0x73, 0x65, 0x0d, 0x0a, 0x0d, 0x0a,
    ];
    let mut cl_dec = [0u8; 10];
    let cl_len = format_usize_dec(value.len(), &mut cl_dec);
    let mut pos = copy_slice(out, 0, &p1);
    pos = copy_slice(out, pos, namespace_key);
    pos = copy_slice(out, pos, &p2);
    pos = copy_slice(out, pos, &cl_dec[..cl_len]);
    pos = copy_slice(out, pos, &p3);
    pos = copy_slice(out, pos, value);
    Some(pos)
}

/// Build an HTTP/1.1 `GET` request to GCP Secret Manager (`secretmanager.googleapis.com:443`)
/// to access `projects/<project_id>/secrets/<secret_id>/versions/latest:access`.
pub fn build_secret_manager_access_request(
    project_id: &[u8],
    secret_id: &[u8],
    bearer_token: &[u8],
    out: &mut [u8; 2560],
) -> (res: Option<usize>)
    requires
        1 <= project_id@.len() <= 64,
        1 <= secret_id@.len() <= 64,
        1 <= bearer_token@.len() <= 2048,
    ensures
        res matches Some(n) ==> 1 <= n <= 2560,
{
    let mut bi: usize = 0;
    while bi < bearer_token.len()
        invariant
            0 <= bi <= bearer_token@.len(),
        decreases bearer_token@.len() - bi,
    {
        let b = bearer_token[bi];
        if b <= 0x20 || b >= 0x7f {
            return None;
        }
        bi += 1;
    }
    // "GET /v1/projects/" (17 bytes)
    let p1: [u8; 17] = [
        0x47, 0x45, 0x54, 0x20, 0x2f, 0x76, 0x31, 0x2f, 0x70, 0x72, 0x6f, 0x6a, 0x65, 0x63, 0x74,
        0x73, 0x2f,
    ];
    // "/secrets/" (9 bytes)
    let p2: [u8; 9] = [0x2f, 0x73, 0x65, 0x63, 0x72, 0x65, 0x74, 0x73, 0x2f];
    // "/versions/latest:access HTTP/1.1\r\nHost: secretmanager.googleapis.com\r\nAuthorization: Bearer " (92 bytes)
    let p3: [u8; 92] = [
        0x2f, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6f, 0x6e, 0x73, 0x2f, 0x6c, 0x61, 0x74, 0x65, 0x73,
        0x74, 0x3a, 0x61, 0x63, 0x63, 0x65, 0x73, 0x73, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x31,
        0x2e, 0x31, 0x0d, 0x0a, 0x48, 0x6f, 0x73, 0x74, 0x3a, 0x20, 0x73, 0x65, 0x63, 0x72, 0x65,
        0x74, 0x6d, 0x61, 0x6e, 0x61, 0x67, 0x65, 0x72, 0x2e, 0x67, 0x6f, 0x6f, 0x67, 0x6c, 0x65,
        0x61, 0x70, 0x69, 0x73, 0x2e, 0x63, 0x6f, 0x6d, 0x0d, 0x0a, 0x41, 0x75, 0x74, 0x68, 0x6f,
        0x72, 0x69, 0x7a, 0x61, 0x74, 0x69, 0x6f, 0x6e, 0x3a, 0x20, 0x42, 0x65, 0x61, 0x72, 0x65,
        0x72, 0x20,
    ];
    // "\r\nConnection: close\r\n\r\n" (23 bytes)
    let p4: [u8; 23] = [
        0x0d, 0x0a, 0x43, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x3a, 0x20, 0x63,
        0x6c, 0x6f, 0x73, 0x65, 0x0d, 0x0a, 0x0d, 0x0a,
    ];
    let mut pos = copy_slice(out, 0, &p1);
    pos = copy_slice(out, pos, project_id);
    pos = copy_slice(out, pos, &p2);
    pos = copy_slice(out, pos, secret_id);
    pos = copy_slice(out, pos, &p3);
    pos = copy_slice(out, pos, bearer_token);
    pos = copy_slice(out, pos, &p4);
    Some(pos)
}

pub fn hex_nibble(b: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> v < 16,
{
    if b >= 0x30 && b <= 0x39 {
        Some(b - 0x30)
    } else if b >= 0x61 && b <= 0x66 {
        Some(b - 0x61 + 10)
    } else if b >= 0x41 && b <= 0x46 {
        Some(b - 0x41 + 10)
    } else {
        None
    }
}

pub open spec fn spec_ascii_to_lower(b: u8) -> u8 {
    if b >= 0x41u8 && b <= 0x5au8 {
        (b + 0x20u8) as u8
    } else {
        b
    }
}

#[inline]
pub fn ascii_to_lower(b: u8) -> (out: u8)
    ensures
        out == spec_ascii_to_lower(b),
{
    if b >= 0x41 && b <= 0x5a {
        b + 0x20
    } else {
        b
    }
}

pub open spec fn spec_eq_ascii_case_insensitive_at(
    haystack: Seq<u8>,
    needle_lower: Seq<u8>,
    pos: int,
) -> bool {
    0 <= pos
        && pos + needle_lower.len() <= haystack.len()
        && forall|j: int|
            0 <= j < needle_lower.len()
                ==> spec_ascii_to_lower(#[trigger] haystack[pos + j]) == needle_lower[j]
}

pub open spec fn spec_contains_ascii_case_insensitive(
    haystack: Seq<u8>,
    needle_lower: Seq<u8>,
) -> bool {
    needle_lower.len() > 0
        && exists|pos: int| #[trigger] spec_eq_ascii_case_insensitive_at(haystack, needle_lower, pos)
}

pub open spec fn spec_http_status_code(resp: Seq<u8>) -> u16 {
    if resp.len() >= 12
        && resp[0] == 0x48
        && resp[1] == 0x54
        && resp[2] == 0x54
        && resp[3] == 0x50
        && resp[4] == 0x2f
        && resp[5] == 0x31
        && resp[6] == 0x2e
        && (resp[7] == 0x30 || resp[7] == 0x31)
        && resp[8] == 0x20
        && resp[9] >= 0x31
        && resp[9] <= 0x39
        && resp[10] >= 0x30
        && resp[10] <= 0x39
        && resp[11] >= 0x30
        && resp[11] <= 0x39
        && (resp.len() < 13 || resp[12] == 0x20 || resp[12] == 0x0d)
    {
        (((resp[9] - 0x30) as u16) * 100u16
            + ((resp[10] - 0x30) as u16) * 10u16
            + ((resp[11] - 0x30) as u16)) as u16
    } else {
        0u16
    }
}

pub fn contains_ascii_case_insensitive(haystack: &[u8], needle_lower: &[u8]) -> (found: bool)
    ensures
        found <==> spec_contains_ascii_case_insensitive(haystack@, needle_lower@),
{
    let hlen = haystack.len();
    let nlen = needle_lower.len();
    if nlen == 0 || hlen < nlen {
        return false;
    }
    let limit = hlen - nlen;
    let mut i: usize = 0;
    while i <= limit
        invariant
            0 <= i <= limit + 1,
            nlen >= 1,
            limit + nlen == hlen,
            hlen == haystack@.len(),
            nlen == needle_lower@.len(),
            forall|prev: int|
                0 <= prev < i as int
                    ==> !#[trigger] spec_eq_ascii_case_insensitive_at(
                        haystack@,
                        needle_lower@,
                        prev,
                    ),
        decreases limit + 1 - i,
    {
        let mut ok = true;
        let mut j: usize = 0;
        while j < nlen
            invariant_except_break
                ok,
            invariant
                0 <= j <= nlen,
                i + nlen <= hlen,
                hlen == haystack@.len(),
                nlen == needle_lower@.len(),
                forall|k: int|
                    0 <= k < j as int
                        ==> spec_ascii_to_lower(#[trigger] haystack@[i as int + k])
                            == needle_lower@[k],
            ensures
                !ok ==> !spec_eq_ascii_case_insensitive_at(haystack@, needle_lower@, i as int),
                ok ==> j == nlen,
            decreases nlen - j,
        {
            if ascii_to_lower(haystack[i + j]) != needle_lower[j] {
                ok = false;
                break;
            }
            j += 1;
        }
        if ok {
            proof {
                assert(spec_eq_ascii_case_insensitive_at(haystack@, needle_lower@, i as int));
            }
            return true;
        }
        i += 1;
    }
    proof {
        assert(!spec_contains_ascii_case_insensitive(haystack@, needle_lower@)) by {
            assert forall|pos: int|
                #[trigger] spec_eq_ascii_case_insensitive_at(haystack@, needle_lower@, pos)
                implies false by {
                assert(0 <= pos <= limit as int);
                assert(!spec_eq_ascii_case_insensitive_at(haystack@, needle_lower@, pos));
            }
        };
    }
    false
}

} // verus!
