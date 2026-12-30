extern crate alloc;
use alloc::vec;
use alloc::vec::Vec;

use uws_content_format::{Content, EncodeEntry, encode};

use super::*;

fn sample_content_blob() -> Vec<u8> {
    let entries = [
        EncodeEntry {
            path: b"/404.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"404etag\"\r\n",
            identity: b"<h1>404 Not Found</h1>",
            gzip: None,
            br: None,
        },
        EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"abc123etag\"\r\nVary: Accept-Encoding\r\n",
            identity: b"<!doctype html><html><body>Hello uws</body></html>",
            gzip: Some(b"GZ_BODY"),
            br: Some(b"BR_BODY"),
        },
        EncodeEntry {
            path: b"/posts/lorem-ipsum/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"post1etag\"\r\n",
            identity: b"<article>Lorem ipsum</article>",
            gzip: None,
            br: None,
        },
    ];
    encode(&entries).unwrap()
}

fn collect_streamed(plan: &ResponsePlan<'_>, chunk_size: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(plan.len());
    let mut offset = 0usize;
    let mut chunk = vec![0u8; chunk_size];
    while offset < plan.len() {
        let n = plan.copy_range(offset, &mut chunk);
        assert!(n > 0);
        out.extend_from_slice(&chunk[..n]);
        offset += n;
    }
    assert_eq!(out.len(), plan.len());
    out
}

#[test]
fn parse_and_serve_root_with_brotli_and_gzip() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();

    let raw_req =
        b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: gzip, br, deflate\r\n\r\n";
    let parsed = parse_request(raw_req);
    assert_eq!(parsed.status, PARSE_OK);
    assert_eq!(parsed.method, METHOD_GET);
    assert_eq!(parsed.path, b"/");
    assert!(parsed.accepts_br);
    assert!(parsed.accepts_gzip);
    assert!(parsed.keep_alive);

    let plan = plan_response(&content, &parsed);
    assert_eq!(plan.status_code, 200);
    assert!(plan.keep_alive);
    // Stream 7 bytes at a time to exercise boundary transitions across all 5 parts.
    let wire = collect_streamed(&plan, 7);
    let expected = b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\nContent-Type: text/html; charset=utf-8\r\nETag: \"abc123etag\"\r\nVary: Accept-Encoding\r\nContent-Encoding: br\r\nContent-Length: 7\r\n\r\nBR_BODY";
    assert_eq!(wire, expected);

    // Explicit `Connection: close` disables keep-alive
    let close_req =
        parse_request(b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n");
    assert!(!close_req.keep_alive);
    let close_plan = plan_response(&content, &close_req);
    assert!(!close_plan.keep_alive);
    let close_wire = collect_streamed(&close_plan, 64);
    assert!(close_wire.starts_with(b"HTTP/1.1 200 OK\r\nConnection: close\r\n"));

    // HTTP/1.0 defaults to close unless `Connection: Keep-Alive` is sent
    let v10_default = parse_request(b"GET / HTTP/1.0\r\n\r\n");
    assert!(!v10_default.keep_alive);
    let v10_ka = parse_request(b"GET / HTTP/1.0\r\nConnection: Keep-Alive\r\n\r\n");
    assert!(v10_ka.keep_alive);
}

#[test]
fn conditional_if_none_match_returns_304() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();

    let raw_req =
        b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"abc123etag\"\r\n\r\n";
    let parsed = parse_request(raw_req);
    let plan = plan_response(&content, &parsed);
    assert_eq!(plan.status_code, 304);
    let wire = collect_streamed(&plan, 64);
    assert!(wire.starts_with(b"HTTP/1.1 304 Not Modified\r\n"));
    assert!(wire.ends_with(b"\r\n\r\n"));
}

#[test]
fn directory_slug_and_head_and_errors() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();

    // Directory path without trailing slash resolves `/posts/lorem-ipsum/index.html`
    let req_slug =
        parse_request(b"HEAD /posts/lorem-ipsum?ref=rss HTTP/1.1\r\nHost: example.com\r\n\r\n");
    assert_eq!(req_slug.status, PARSE_OK);
    assert_eq!(req_slug.method, METHOD_HEAD);
    let plan_head = plan_response(&content, &req_slug);
    assert_eq!(plan_head.status_code, 200);
    let wire_head = collect_streamed(&plan_head, 128);
    assert!(wire_head.windows(18).any(|w| w == b"Content-Length: 30"));
    assert!(wire_head.ends_with(b"\r\n\r\n"));

    // 404 Not Found uses `/404.html`
    let req_404 = parse_request(b"GET /missing HTTP/1.1\r\nHost: example.com\r\n\r\n");
    let plan_404 = plan_response(&content, &req_404);
    assert_eq!(plan_404.status_code, 404);
    let wire_404 = collect_streamed(&plan_404, 128);
    assert!(wire_404.ends_with(b"<h1>404 Not Found</h1>"));

    // 405 Method Not Allowed
    let req_post = parse_request(b"POST / HTTP/1.1\r\n\r\n");
    assert_eq!(req_post.status, PARSE_METHOD_NOT_ALLOWED);
    let plan_405 = plan_response(&content, &req_post);
    assert_eq!(plan_405.status_code, 405);

    // Path traversal `..` and RFC 9112 control/NUL/non-ASCII request-targets -> 400 Bad Request
    for bad in [
        &b"GET /../secret HTTP/1.1\r\n\r\n"[..],
        &b"GET /\0 HTTP/1.1\r\n\r\n"[..],
        &b"GET /\x1f HTTP/1.1\r\n\r\n"[..],
        &b"GET /\x7f HTTP/1.1\r\n\r\n"[..],
        &b"GET /?q=\0 HTTP/1.1\r\n\r\n"[..],
        &b"GET /\xff HTTP/1.1\r\n\r\n"[..],
    ] {
        let req_bad = parse_request(bad);
        assert_eq!(req_bad.status, PARSE_BAD_REQUEST);
        let plan_400 = plan_response(&content, &req_bad);
        assert_eq!(plan_400.status_code, 400);
    }
}

#[test]
fn origin_verify_constant_time_enforcement() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();
    let expected: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    assert!(verify_origin_token_64_ct(&expected, &expected));
    let mut wrong = expected;
    wrong[63] ^= 0x01;
    assert!(!verify_origin_token_64_ct(&wrong, &expected));
    assert!(!verify_origin_token_ct(None, &expected));
    assert!(!verify_origin_token_ct(Some(b"short"), &expected));
    assert!(verify_origin_token_ct(Some(&expected), &expected));

    // Missing header -> 403 Forbidden (even on missing path `/secret` so no 404 enumeration)
    let req_no_hdr = parse_request(b"GET /secret HTTP/1.1\r\nHost: example.com\r\n\r\n");
    assert_eq!(req_no_hdr.origin_verify, None);
    let plan_403 = plan_response_authenticated(&content, &req_no_hdr, Some(&expected));
    assert_eq!(plan_403.status_code, 403);
    let wire_403 = collect_streamed(&plan_403, 64);
    assert!(wire_403.starts_with(b"HTTP/1.1 403 Forbidden\r\n"));
    assert!(wire_403.ends_with(b"403 Forbidden\n"));

    // Wrong 64-byte header -> 403 Forbidden
    let req_bad_hdr = parse_request(
        b"GET / HTTP/1.1\r\nHost: example.com\r\nx-origin-verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdee\r\n\r\n",
    );
    let plan_bad = plan_response_authenticated(&content, &req_bad_hdr, Some(&expected));
    assert_eq!(plan_bad.status_code, 403);

    // Valid 64-byte header -> 200 OK
    let req_ok_hdr = parse_request(
        b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n",
    );
    assert_eq!(req_ok_hdr.origin_verify, Some(&expected[..]));
    let plan_ok = plan_response_authenticated(&content, &req_ok_hdr, Some(&expected));
    assert_eq!(plan_ok.status_code, 200);
}

fn collect_cached(cached: &CachedResponse, content: &Content<'_>, chunk_size: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(cached.len());
    let mut offset = 0usize;
    let mut chunk = vec![0u8; chunk_size];
    while offset < cached.len() {
        let n = cached.copy_range(content, offset, &mut chunk);
        assert!(n > 0);
        out.extend_from_slice(&chunk[..n]);
        offset += n;
    }
    assert_eq!(out.len(), cached.len());
    out
}

#[test]
fn cached_response_matches_response_plan_across_chunks_and_fallbacks() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    let z = CachedResponse::zeroed();
    assert_eq!(z.len(), 0);
    let mut tmp = [0u8; 16];
    assert_eq!(z.copy_range(&content, 0, &mut tmp), 0);

    let requests: &[(&[u8], Option<&[u8; 64]>)] = &[
        (
            b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: br, gzip\r\n\r\n",
            None,
        ),
        (
            b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: gzip\r\n\r\n",
            None,
        ),
        (
            b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n",
            None,
        ),
        (
            b"HEAD /posts/lorem-ipsum HTTP/1.1\r\nHost: example.com\r\n\r\n",
            None,
        ),
        (
            b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"abc123etag\"\r\n\r\n",
            None,
        ),
        (b"GET /missing HTTP/1.1\r\nHost: example.com\r\n\r\n", None),
        (b"POST / HTTP/1.1\r\nHost: example.com\r\n\r\n", None),
        (b"GET /../bad HTTP/1.1\r\nHost: example.com\r\n\r\n", None),
        (
            b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n",
            Some(&tok),
        ),
        (
            b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n",
            Some(&tok),
        ),
    ];

    for &(raw, req_tok) in requests {
        let parsed = parse_request(raw);
        let plan = plan_response_authenticated(&content, &parsed, req_tok);
        let cached = plan_cached_response_authenticated(&content, &parsed, req_tok);
        assert!(cached.hdr_inlined);
        assert_eq!(cached.status_code, plan.status_code);
        assert_eq!(cached.keep_alive, plan.keep_alive);
        assert_eq!(cached.len(), plan.len());

        let expected = collect_streamed(&plan, 13);
        for chunk_sz in [1usize, 7, 64, 1338, 1360] {
            let got = collect_cached(&cached, &content, chunk_sz);
            assert_eq!(got, expected);
        }
    }

    // Exercise fallback path when custom entry headers exceed `CACHED_HDR_CAP` (320 B).
    let long_hdrs = b"Content-Type: text/html; charset=utf-8\r\nETag: \"longetag\"\r\nX-Custom-Padding: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n";
    let long_blob = encode(&[EncodeEntry {
        path: b"/long",
        headers: long_hdrs,
        identity: b"LONG_IDENTITY_BODY_PAYLOAD_0123456789",
        gzip: None,
        br: None,
    }])
    .unwrap();
    let long_content = Content::parse(&long_blob).unwrap();
    let req_long = parse_request(b"GET /long HTTP/1.1\r\nHost: example.com\r\n\r\n");
    let plan_long = plan_response(&long_content, &req_long);
    let cached_long = plan_cached_response(&long_content, &req_long);
    assert!(!cached_long.hdr_inlined);
    assert_eq!(
        collect_cached(&cached_long, &long_content, 19),
        collect_streamed(&plan_long, 19)
    );
}

fn ref_response_plan_copy_range(plan: &ResponsePlan<'_>, offset: usize, dst: &mut [u8]) -> usize {
    if offset >= plan.total_len || dst.is_empty() {
        return 0;
    }
    let max_write = if plan.total_len - offset < dst.len() {
        plan.total_len - offset
    } else {
        dst.len()
    };

    let p0_len = plan.status_line.len();
    let p1_len = plan.entry_headers.len();
    let p2_len = plan.encoding_header.len();
    let p3_len = plan.len_header_len;

    let p1_start = p0_len;
    let p2_start = p1_start + p1_len;
    let p3_start = p2_start + p2_len;
    let p4_start = p3_start + p3_len;

    let mut i: usize = 0;
    while i < max_write {
        let pos = offset + i;
        let b: u8 = if pos < p1_start {
            plan.status_line[pos]
        } else if pos < p2_start {
            plan.entry_headers[pos - p1_start]
        } else if pos < p3_start {
            plan.encoding_header[pos - p2_start]
        } else if pos < p4_start {
            plan.len_header[pos - p3_start]
        } else {
            plan.body[pos - p4_start]
        };
        dst[i] = b;
        i += 1;
    }
    max_write
}

fn ref_cached_response_copy_range<'a>(
    cached: &CachedResponse,
    content: &Content<'a>,
    offset: usize,
    dst: &mut [u8],
) -> usize {
    if offset >= cached.total_len || dst.is_empty() {
        return 0;
    }
    let max_write = if cached.total_len - offset < dst.len() {
        cached.total_len - offset
    } else {
        dst.len()
    };

    if cached.hdr_inlined {
        let hdr_copy: usize = if offset < cached.hdr_len {
            let avail = cached.hdr_len - offset;
            if avail < max_write { avail } else { max_write }
        } else {
            0
        };

        let mut i: usize = 0;
        while i < hdr_copy {
            dst[i] = cached.hdr_bytes[offset + i];
            i += 1;
        }

        if hdr_copy == max_write {
            return hdr_copy;
        }

        if !cached.has_body || !cached.has_entry {
            return hdr_copy;
        }
        let n_entries = content.len();
        if cached.entry_idx >= n_entries {
            return hdr_copy;
        }

        let entry = content.entry(cached.entry_idx);
        let body_slice: &'a [u8] = if cached.body_encoding == BODY_ENC_BR {
            match entry.br {
                Some(br) => br,
                None => entry.identity,
            }
        } else if cached.body_encoding == BODY_ENC_GZIP {
            match entry.gzip {
                Some(gz) => gz,
                None => entry.identity,
            }
        } else {
            entry.identity
        };

        let body_off = (offset + hdr_copy) - cached.hdr_len;
        let rem_write = max_write - hdr_copy;
        if body_off >= body_slice.len() {
            return hdr_copy;
        }
        let avail_body = body_slice.len() - body_off;
        let body_copy = if avail_body < rem_write {
            avail_body
        } else {
            rem_write
        };

        let mut j: usize = 0;
        while j < body_copy {
            dst[hdr_copy + j] = body_slice[body_off + j];
            j += 1;
        }
        return hdr_copy + body_copy;
    }

    if !cached.has_entry {
        return 0;
    }
    let n_entries = content.len();
    if cached.entry_idx >= n_entries {
        return 0;
    }
    let entry = content.entry(cached.entry_idx);
    let status_line: &'static [u8] = if cached.status_code == 304 {
        if cached.keep_alive {
            b"HTTP/1.1 304 Not Modified\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n"
        }
    } else if cached.status_code == 404 {
        if cached.keep_alive {
            b"HTTP/1.1 404 Not Found\r\nConnection: keep-alive\r\n"
        } else {
            b"HTTP/1.1 404 Not Found\r\nConnection: close\r\n"
        }
    } else if cached.keep_alive {
        b"HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n"
    } else {
        b"HTTP/1.1 200 OK\r\nConnection: close\r\n"
    };
    let empty_bytes: &'static [u8] = b"";
    let encoding_header: &'static [u8] =
        if cached.is_304 || cached.body_encoding == BODY_ENC_IDENTITY {
            empty_bytes
        } else if cached.body_encoding == BODY_ENC_BR {
            b"Content-Encoding: br\r\n"
        } else {
            b"Content-Encoding: gzip\r\n"
        };
    let wire_body: &'a [u8] = if !cached.has_body {
        empty_bytes
    } else if cached.body_encoding == BODY_ENC_BR {
        match entry.br {
            Some(br) => br,
            None => entry.identity,
        }
    } else if cached.body_encoding == BODY_ENC_GZIP {
        match entry.gzip {
            Some(gz) => gz,
            None => entry.identity,
        }
    } else {
        entry.identity
    };
    let total_len = status_line.len()
        + entry.headers.len()
        + encoding_header.len()
        + cached.len_header_len
        + wire_body.len();
    if total_len != cached.total_len {
        return 0;
    }
    let fallback_plan = ResponsePlan {
        status_code: cached.status_code,
        keep_alive: cached.keep_alive,
        status_line,
        entry_headers: entry.headers,
        encoding_header,
        len_header: cached.len_header,
        len_header_len: cached.len_header_len,
        body: wire_body,
        total_len,
    };
    ref_response_plan_copy_range(&fallback_plan, offset, dst)
}

#[test]
fn copy_range_matches_byte_by_byte_reference() {
    let big_id: Vec<u8> = (0..4500usize)
        .map(|i| ((i * 37 + 11) & 0xff) as u8)
        .collect();
    let big_gz: Vec<u8> = (0..1800usize)
        .map(|i| ((i * 19 + 3) & 0xff) as u8)
        .collect();
    let big_br: Vec<u8> = (0..1600usize)
        .map(|i| ((i * 23 + 7) & 0xff) as u8)
        .collect();
    let long_hdrs = b"Content-Type: text/html; charset=utf-8\r\nETag: \"longetag\"\r\n\
X-Pad-A: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\
X-Pad-B: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n";
    assert!(long_hdrs.len() > CACHED_HDR_CAP);

    let blob_a = encode(&[
        EncodeEntry {
            path: b"/empty",
            headers: b"Content-Type: application/octet-stream\r\n",
            identity: b"",
            gzip: None,
            br: None,
        },
        EncodeEntry {
            path: b"/index.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"idx-etag\"\r\nVary: Accept-Encoding\r\n",
            identity: b"<!doctype html><html><body>index</body></html>",
            gzip: Some(b"IDX_GZ_BODY"),
            br: Some(b"IDX_BR_BODY"),
        },
        EncodeEntry {
            path: b"/big.bin",
            headers: b"Content-Type: application/octet-stream\r\nETag: \"big-etag\"\r\n",
            identity: &big_id,
            gzip: Some(&big_gz),
            br: Some(&big_br),
        },
        EncodeEntry {
            path: b"/longhdr.html",
            headers: long_hdrs,
            identity: b"<p>Long header body payload</p>",
            gzip: Some(b"LONG_GZ_PAYLOAD"),
            br: Some(b"LONG_BR_PAYLOAD"),
        },
        EncodeEntry {
            path: b"/404.html",
            headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"404-etag\"\r\n",
            identity: b"<h1>Custom 404</h1>",
            gzip: None,
            br: None,
        },
    ])
    .unwrap();
    let blob_b = encode(&[EncodeEntry {
        path: b"/index.html",
        headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"only-idx\"\r\n",
        identity: b"hello",
        gzip: None,
        br: None,
    }])
    .unwrap();

    let content_a = Content::parse(&blob_a).unwrap();
    let content_b = Content::parse(&blob_b).unwrap();
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    type Case<'a> = (
        &'a Content<'a>,
        Vec<u8>,
        Option<&'a [u8; 64]>,
        u16,
        bool,
        bool,
    );
    let mut cases: Vec<Case<'_>> = Vec::new();
    for &method in &[b"GET".as_slice(), b"HEAD".as_slice()] {
        for &path in &[
            b"/empty".as_slice(),
            b"/index.html".as_slice(),
            b"/big.bin".as_slice(),
            b"/longhdr.html".as_slice(),
            b"/missing".as_slice(),
        ] {
            for &enc in &[
                b"".as_slice(),
                b"Accept-Encoding: gzip\r\n".as_slice(),
                b"Accept-Encoding: br\r\n".as_slice(),
                b"Accept-Encoding: br, gzip\r\n".as_slice(),
            ] {
                for &(ver, conn, ka) in &[
                    (b"HTTP/1.1".as_slice(), b"".as_slice(), true),
                    (
                        b"HTTP/1.1".as_slice(),
                        b"Connection: close\r\n".as_slice(),
                        false,
                    ),
                    (b"HTTP/1.0".as_slice(), b"".as_slice(), false),
                ] {
                    let mut req = Vec::new();
                    req.extend_from_slice(method);
                    req.push(b' ');
                    req.extend_from_slice(path);
                    req.push(b' ');
                    req.extend_from_slice(ver);
                    req.extend_from_slice(b"\r\n");
                    if ver == b"HTTP/1.1" {
                        req.extend_from_slice(b"Host: example.com\r\n");
                    }
                    req.extend_from_slice(enc);
                    req.extend_from_slice(conn);
                    req.extend_from_slice(b"\r\n");
                    let expect_status = if path == b"/missing" { 404 } else { 200 };
                    let expect_inlined = path != b"/longhdr.html";
                    cases.push((&content_a, req, None, expect_status, ka, expect_inlined));
                }
            }
        }
    }
    // 304 Not Modified (inlined & fallback non-inlined) + synthetic 404 + 400 + 403 + 405
    cases.push((
        &content_a,
        b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"idx-etag\"\r\n\r\n"
            .to_vec(),
        None,
        304,
        true,
        true,
    ));
    cases.push((
        &content_a,
        b"HEAD /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"idx-etag\"\r\nConnection: close\r\n\r\n"
            .to_vec(),
        None,
        304,
        false,
        true,
    ));
    cases.push((
        &content_a,
        b"GET /longhdr.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"longetag\"\r\n\r\n"
            .to_vec(),
        None,
        304,
        true,
        false,
    ));
    cases.push((
        &content_a,
        b"GET /longhdr.html HTTP/1.0\r\nIf-None-Match: \"longetag\"\r\n\r\n".to_vec(),
        None,
        304,
        false,
        false,
    ));
    cases.push((
        &content_b,
        b"GET /missing HTTP/1.1\r\nHost: example.com\r\n\r\n".to_vec(),
        None,
        404,
        true,
        true,
    ));
    cases.push((
        &content_b,
        b"HEAD /missing HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n".to_vec(),
        None,
        404,
        false,
        true,
    ));
    cases.push((
        &content_a,
        b"GET /../bad HTTP/1.1\r\nHost: example.com\r\n\r\n".to_vec(),
        None,
        400,
        false,
        true,
    ));
    cases.push((
        &content_a,
        b"GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n".to_vec(),
        Some(&tok),
        403,
        false,
        true,
    ));
    cases.push((
        &content_a,
        b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n".to_vec(),
        Some(&tok),
        200,
        true,
        true,
    ));
    cases.push((
        &content_a,
        b"POST /index.html HTTP/1.1\r\n\r\n".to_vec(),
        None,
        405,
        false,
        true,
    ));

    let chunk_sizes = [1usize, 2, 3, 7, 13, 16, 31, 64, 255, 1460, 4096];
    let buf_sizes = [0usize, 1, 7, 64, 512];

    for (case_idx, (content, raw_req, req_tok, exp_status, exp_ka, exp_inlined)) in
        cases.iter().enumerate()
    {
        let parsed = parse_request(raw_req);
        let plan = plan_response_authenticated(content, &parsed, *req_tok);
        let cached = plan_cached_response_authenticated(content, &parsed, *req_tok);
        assert_eq!(plan.status_code, *exp_status, "case {case_idx} status");
        assert_eq!(plan.keep_alive, *exp_ka, "case {case_idx} ka");
        assert_eq!(
            cached.status_code, plan.status_code,
            "case {case_idx} cached status"
        );
        assert_eq!(
            cached.keep_alive, plan.keep_alive,
            "case {case_idx} cached ka"
        );
        assert_eq!(
            cached.hdr_inlined, *exp_inlined,
            "case {case_idx} hdr_inlined"
        );
        assert_eq!(
            plan.total_len, cached.total_len,
            "case {case_idx} total_len"
        );

        for &csz in &chunk_sizes {
            let mut p_out = Vec::with_capacity(plan.total_len);
            let mut pr_out = Vec::with_capacity(plan.total_len);
            let mut c_out = Vec::with_capacity(cached.total_len);
            let mut cr_out = Vec::with_capacity(cached.total_len);
            let mut off = 0usize;
            while off < plan.total_len {
                let mut pb = vec![0xA5u8; csz];
                let mut prb = vec![0xA5u8; csz];
                let mut cb = vec![0xA5u8; csz];
                let mut crb = vec![0xA5u8; csz];
                let pn = plan.copy_range(off, &mut pb);
                let prn = ref_response_plan_copy_range(&plan, off, &mut prb);
                let cn = cached.copy_range(content, off, &mut cb);
                let crn = ref_cached_response_copy_range(&cached, content, off, &mut crb);
                assert_eq!(pn, prn, "case {case_idx} chunk {csz} off {off} plan len");
                assert_eq!(cn, crn, "case {case_idx} chunk {csz} off {off} cached len");
                assert_eq!(
                    pn, cn,
                    "case {case_idx} chunk {csz} off {off} plan vs cached len"
                );
                assert!(pn > 0);
                assert_eq!(pb, prb, "case {case_idx} chunk {csz} off {off} plan bytes");
                assert_eq!(
                    cb, crb,
                    "case {case_idx} chunk {csz} off {off} cached bytes"
                );
                assert_eq!(
                    pb, cb,
                    "case {case_idx} chunk {csz} off {off} plan vs cached"
                );
                p_out.extend_from_slice(&pb[..pn]);
                pr_out.extend_from_slice(&prb[..prn]);
                c_out.extend_from_slice(&cb[..cn]);
                cr_out.extend_from_slice(&crb[..crn]);
                off += pn;
            }
            assert_eq!(p_out.len(), plan.total_len);
            assert_eq!(p_out, pr_out);
            assert_eq!(c_out, cr_out);
            assert_eq!(p_out, c_out);
        }

        let hdr_len = if cached.hdr_inlined {
            cached.hdr_len
        } else {
            plan.status_line.len()
                + plan.entry_headers.len()
                + plan.encoding_header.len()
                + plan.len_header_len
        };
        let total_len = plan.total_len;
        let offsets = [
            0usize,
            1,
            2,
            15,
            35,
            36,
            40,
            41,
            46,
            51,
            100,
            hdr_len.saturating_sub(1),
            hdr_len,
            hdr_len + 1,
            total_len.saturating_sub(1),
            total_len,
            total_len + 5,
        ];
        for &off in &offsets {
            for &bsz in &buf_sizes {
                let mut pb = vec![0xA5u8; bsz];
                let mut prb = vec![0xA5u8; bsz];
                let mut cb = vec![0xA5u8; bsz];
                let mut crb = vec![0xA5u8; bsz];
                let pn = plan.copy_range(off, &mut pb);
                let prn = ref_response_plan_copy_range(&plan, off, &mut prb);
                let cn = cached.copy_range(content, off, &mut cb);
                let crn = ref_cached_response_copy_range(&cached, content, off, &mut crb);
                assert_eq!(
                    pn, prn,
                    "case {case_idx} direct off {off} bsz {bsz} plan len"
                );
                assert_eq!(
                    cn, crn,
                    "case {case_idx} direct off {off} bsz {bsz} cached len"
                );
                assert_eq!(
                    pn, cn,
                    "case {case_idx} direct off {off} bsz {bsz} plan vs cached"
                );
                assert_eq!(
                    pb, prb,
                    "case {case_idx} direct off {off} bsz {bsz} plan buf"
                );
                assert_eq!(
                    cb, crb,
                    "case {case_idx} direct off {off} bsz {bsz} cached buf"
                );
                assert_eq!(
                    pb, cb,
                    "case {case_idx} direct off {off} bsz {bsz} cross buf"
                );
                assert!(pb[pn..].iter().all(|&b| b == 0xA5));
                assert!(cb[cn..].iter().all(|&b| b == 0xA5));
            }
        }
    }
}

#[test]
fn parse_request_edge_cases() {
    // Incomplete vs oversized header buffer without `\r\n\r\n`.
    let partial = b"GET / HTTP/1.1\r\nHost: example.com\r\n";
    let r_inc = parse_request(partial);
    assert_eq!(r_inc.status, PARSE_INCOMPLETE);
    assert_eq!(r_inc.header_bytes, 0);

    let big_no_end = vec![b'A'; MAX_HEADER_BYTES];
    let r_big = parse_request(&big_no_end);
    assert_eq!(r_big.status, PARSE_BAD_REQUEST);
    assert_eq!(r_big.header_bytes, MAX_HEADER_BYTES);

    // HTTP/1.0 defaults close, honors keep-alive, and Connection: close overrides keep-alive token.
    let v10_close = parse_request(b"GET / HTTP/1.0\r\n\r\n");
    assert_eq!(v10_close.status, PARSE_OK);
    assert!(!v10_close.keep_alive);

    let v10_ka = parse_request(b"GET / HTTP/1.0\r\nConnection: \tKeep-Alive \r\n\r\n");
    assert_eq!(v10_ka.status, PARSE_OK);
    assert!(v10_ka.keep_alive);

    let v11_close =
        parse_request(b"GET / HTTP/1.1\r\nHost: example.com\r\nCONNECTION: close\r\n\r\n");
    assert_eq!(v11_close.status, PARSE_OK);
    assert!(!v11_close.keep_alive);

    // Query string stripping & VCHAR enforcement inside query string.
    let q_ok = parse_request(b"HEAD /a/b?k=v&x=1 HTTP/1.1\r\nHost: example.com\r\n\r\n");
    assert_eq!(q_ok.status, PARSE_OK);
    assert_eq!(q_ok.method, METHOD_HEAD);
    assert_eq!(q_ok.path, b"/a/b");

    let q_only = parse_request(b"GET /?foo=bar HTTP/1.1\r\nHost: example.com\r\n\r\n");
    assert_eq!(q_only.status, PARSE_OK);
    assert_eq!(q_only.path, b"/");

    let bare_q = parse_request(b"GET ?x=1 HTTP/1.1\r\n\r\n");
    assert_eq!(bare_q.status, PARSE_BAD_REQUEST);

    for bad in [
        &b"GET /a/../b HTTP/1.1\r\n\r\n"[..],
        &b"GET /a?q=\x07 HTTP/1.1\r\n\r\n"[..],
        &b"GET /a?q=\x7f HTTP/1.1\r\n\r\n"[..],
        &b"GET no-leading-slash HTTP/1.1\r\n\r\n"[..],
        &b"GET / HTTP/2.0\r\n\r\n"[..],
        &b" / HTTP/1.1\r\n\r\n"[..],
        &b"GET  HTTP/1.1\r\n\r\n"[..],
        &b"GET\r\n\r\n"[..],
    ] {
        assert_eq!(parse_request(bad).status, PARSE_BAD_REQUEST);
    }

    // Method not allowed preserves total header bytes.
    let post = b"POST /submit HTTP/1.1\r\nHost: a\r\n\r\n";
    let r_post = parse_request(post);
    assert_eq!(r_post.status, PARSE_METHOD_NOT_ALLOWED);
    assert_eq!(r_post.header_bytes, post.len());

    // Case-insensitive headers, value whitespace trimming.
    let complex = b"GET /file.txt HTTP/1.1\r\nHost: example.com\r\naCcEpT-EnCoDiNg: \t GZIP , BR \r\nIF-NONE-MATCH:  \"e1\" \r\nx-origin-verify:  tok123  \r\n\r\nTRAILING";
    let r_c = parse_request(complex);
    assert_eq!(r_c.status, PARSE_OK);
    assert!(r_c.accepts_br);
    assert!(r_c.accepts_gzip);
    assert!(r_c.keep_alive);
    assert_eq!(r_c.if_none_match, Some(&b"\"e1\""[..]));
    assert_eq!(r_c.origin_verify, Some(&b"tok123"[..]));
    assert_eq!(r_c.header_bytes, complex.len() - b"TRAILING".len());
}

#[test]
fn f08_http11_strictness_and_weak_etag() {
    // Pre-colon whitespace and missing colon -> 400 (PARSE_BAD_REQUEST).
    for bad in [
        &b"GET / HTTP/1.1\r\nHost : a\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\n Host: a\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost\t: a\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nmalformed_no_colon\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\n: empty_name\r\n\r\n"[..],
        // CL.0 desync prevention: non-zero Content-Length and Transfer-Encoding -> 400.
        &b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: \r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n"[..],
        // RFC 9112 §3.2: HTTP/1.1 requires exactly one valid Host header.
        &b"GET / HTTP/1.1\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: \r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a b\r\n\r\n"[..],
        // RFC 9110 §5.6.2: header names must be tchar only.
        &b"GET / HTTP/1.1\r\nHost: a\r\nBad(Name): 1\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nBad/Name: 1\r\n\r\n"[..],
        // Bare CR, LF, CTL, and DEL in header values -> 400.
        &b"GET / HTTP/1.1\r\nHost: a\r\nX-Test: foo\rbar\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nX-Test: foo\nbar\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nX-Test: foo\x00bar\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nX-Test: foo\x7fbar\r\n\r\n"[..],
        // Duplicate X-Origin-Verify -> 400.
        &b"GET / HTTP/1.1\r\nHost: a\r\nX-Origin-Verify: a\r\nX-Origin-Verify: b\r\n\r\n"[..],
        // Duplicate If-None-Match (non-empty/non-empty, empty/non-empty, non-empty/empty) -> 400.
        &b"GET / HTTP/1.1\r\nHost: a\r\nIf-None-Match: \"a\"\r\nIf-None-Match: \"b\"\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nIf-None-Match:   \r\nIF-NONE-MATCH: \"b\"\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nIf-None-Match: \"a\"\r\nIf-None-Match: \r\n\r\n"[..],
    ] {
        assert_eq!(
            parse_request(bad).status,
            PARSE_BAD_REQUEST,
            "expected 400 for {:?}",
            core::str::from_utf8(bad)
        );
    }

    // HEAD 400 Bad Request must have 0-byte body on the wire.
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();
    let head_bad = b"HEAD / HTTP/1.1\r\n\r\n";
    let parsed_head_bad = parse_request(head_bad);
    assert_eq!(parsed_head_bad.status, PARSE_BAD_REQUEST);
    assert_eq!(parsed_head_bad.method, METHOD_HEAD);
    let plan_head_bad = plan_response(&content, &parsed_head_bad);
    assert_eq!(plan_head_bad.status_code, 400);
    assert_eq!(plan_head_bad.body.len(), 0);
    let wire_head_bad = collect_streamed(&plan_head_bad, 64);
    assert!(wire_head_bad.starts_with(b"HTTP/1.1 400 Bad Request\r\n"));
    assert!(wire_head_bad.ends_with(b"\r\n\r\n"));
    let cached_head_bad = plan_cached_response(&content, &parsed_head_bad);
    assert_eq!(cached_head_bad.status_code, 400);
    assert_eq!(cached_head_bad.len(), plan_head_bad.len());
    let range_head_bad = parse_request_ranges(head_bad);
    let cached_range_head_bad =
        plan_cached_response_from_ranges(&content, head_bad, &range_head_bad, false, &[0u8; 64]);
    assert_eq!(cached_range_head_bad.status_code, 400);
    assert_eq!(cached_range_head_bad.len(), plan_head_bad.len());

    // Content-Length: 0 -> 200 (PARSE_OK).
    let cl0 = b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n";
    assert_eq!(parse_request(cl0).status, PARSE_OK);

    // Accept-Encoding token boundary & q=0 rejection -> identity.
    for req in [
        &b"GET / HTTP/1.1\r\nHost: a\r\nAccept-Encoding: zebra\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nAccept-Encoding: br;q=0\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: a\r\nAccept-Encoding: br;q=0.000, gzip;q=0.0\r\n\r\n"[..],
    ] {
        let r = parse_request(req);
        assert_eq!(r.status, PARSE_OK);
        assert!(!r.accepts_br);
        assert!(!r.accepts_gzip);
    }

    // Connection token boundary: x-not-close does NOT close keep-alive.
    let conn = b"GET / HTTP/1.1\r\nHost: a\r\nConnection: x-not-close\r\n\r\n";
    let r_conn = parse_request(conn);
    assert_eq!(r_conn.status, PARSE_OK);
    assert!(r_conn.keep_alive);

    // Weak ETag W/"..." matching in extract_etag + etag_matches_inm.
    let weak_hdrs = b"Content-Type: text/html\r\nETag: W/\"abc123\"\r\n\r\n";
    assert_eq!(extract_etag(weak_hdrs), Some(&b"W/\"abc123\""[..]));
    let strong_hdrs = b"Content-Type: text/html\r\nETag: \"abc123\"\r\n\r\n";
    assert_eq!(extract_etag(strong_hdrs), Some(&b"\"abc123\""[..]));
    assert!(etag_matches_inm(b"\"abc123\"", b"W/\"abc123\""));
    assert!(etag_matches_inm(b"W/\"abc123\"", b"W/\"abc123\""));
    assert!(etag_matches_inm(b"W/\"abc123\"", b"\"abc123\""));
    assert!(etag_matches_inm(b"\"abc123\"", b"\"abc123\""));
    assert!(etag_matches_inm(b"\"def\", \"abc123\"", b"W/\"abc123\""));
    assert!(!etag_matches_inm(b"\"xyz\"", b"W/\"abc123\""));
}

#[test]
fn range_api_matches_slice_api_across_statuses_and_variants() {
    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let zero_tok = [0u8; 64];

    // Incomplete request returns PARSE_INCOMPLETE from parse_request_ranges and matches parse_request.
    let inc = b"GET / HTTP/1.1\r\nHost: example.com\r\n";
    let r_inc = parse_request_ranges(inc);
    let p_inc = parse_request(inc);
    assert_eq!(r_inc.status, PARSE_INCOMPLETE);
    assert_eq!(r_inc.status, p_inc.status);
    assert_eq!(r_inc.header_bytes, p_inc.header_bytes);

    let wrong_tok_hdr = b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n";
    let right_tok_hdr = b"GET / HTTP/1.1\r\nHost: example.com\r\nX-Origin-Verify: 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\r\n\r\n";

    let cases: &[(&[u8], bool, &[u8; 64], u16)] = &[
        (b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: br, gzip\r\n\r\n", false, &zero_tok, 200),
        (b"GET / HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: gzip\r\n\r\n", false, &zero_tok, 200),
        (b"GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n", false, &zero_tok, 200),
        (b"HEAD /posts/lorem-ipsum HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n", false, &zero_tok, 200),
        (b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: *\r\n\r\n", false, &zero_tok, 304),
        (b"GET /index.html HTTP/1.1\r\nHost: example.com\r\nIf-None-Match: \"abc123etag\"\r\nConnection: close\r\n\r\n", false, &zero_tok, 304),
        (b"GET /missing HTTP/1.1\r\nHost: example.com\r\nAccept-Encoding: br\r\n\r\n", false, &zero_tok, 404),
        (b"POST / HTTP/1.1\r\nHost: example.com\r\n\r\n", false, &zero_tok, 405),
        (b"GET /../bad HTTP/1.1\r\nHost: example.com\r\n\r\n", false, &zero_tok, 400),
        (b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n", true, &tok, 403),
        (wrong_tok_hdr, true, &tok, 403),
        (right_tok_hdr, true, &tok, 200),
    ];

    for &(raw, check_tok, exp_tok, expected_status) in cases {
        let req_opt = if check_tok { Some(exp_tok) } else { None };
        let parsed = parse_request(raw);
        let parsed_range = parse_request_ranges(raw);
        assert_eq!(parsed_range.status, parsed.status);
        assert_eq!(parsed_range.header_bytes, parsed.header_bytes);

        let cached_ref = plan_cached_response_authenticated(&content, &parsed, req_opt);
        let cached_range =
            plan_cached_response_from_ranges(&content, raw, &parsed_range, check_tok, exp_tok);

        assert_eq!(cached_range.status_code, expected_status);
        assert_eq!(cached_range.status_code, cached_ref.status_code);
        assert_eq!(cached_range.keep_alive, cached_ref.keep_alive);
        assert_eq!(cached_range.len(), cached_ref.len());
        assert_eq!(
            collect_cached(&cached_range, &content, 17),
            collect_cached(&cached_ref, &content, 17)
        );
    }
}

fn ref_authenticate_and_redact(
    orig: &[u8; MAX_HEADER_BYTES],
    len: usize,
    expected: &[u8; 64],
) -> ([u8; MAX_HEADER_BYTES], usize, bool) {
    let mut out = *orig;
    let mut found_end = false;
    let mut limit = if len >= MAX_HEADER_BYTES { len } else { 0 };
    if len >= 4 {
        for i in 0..=len - 4 {
            if &orig[i..i + 4] == b"\r\n\r\n" {
                found_end = true;
                limit = i + 4;
                break;
            }
        }
    }
    if limit == 0 {
        return (out, 0, false);
    }

    let mut xov_count = 0usize;
    let mut first_ok = false;

    // Split `orig[..limit]` at every `0x0a` (`\n`), skipping line 0 (the request line).
    let mut pos = 0usize;
    let mut line_idx = 0usize;
    while pos < limit {
        let mut next_lf = pos;
        while next_lf < limit && orig[next_lf] != b'\n' {
            next_lf += 1;
        }
        let line_has_lf = next_lf < limit;
        if line_idx > 0 {
            let line = &orig[pos..next_lf];
            let mut k = 0usize;
            let mut lead_ws = false;
            while k < line.len() && (line[k] == b' ' || line[k] == b'\t') {
                lead_ws = true;
                k += 1;
            }
            if k + 15 <= line.len() && line[k..k + 15].eq_ignore_ascii_case(b"x-origin-verify") {
                k += 15;
                let mut trail_ws = false;
                while k < line.len() && (line[k] == b' ' || line[k] == b'\t') {
                    trail_ws = true;
                    k += 1;
                }
                if k < line.len() && line[k] == b':' {
                    xov_count += 1;
                    let val_start = k + 1;
                    for b in &mut out[pos + val_start..next_lf] {
                        if *b != b'\r' && *b != b'\n' {
                            *b = b'x';
                        }
                    }
                    if xov_count == 1 && found_end {
                        let started_crlf =
                            pos >= 2 && orig[pos - 2] == b'\r' && orig[pos - 1] == b'\n';
                        let ended_crlf = line_has_lf && next_lf > pos && orig[next_lf - 1] == b'\r';
                        if started_crlf && ended_crlf && !lead_ws && !trail_ws {
                            let val = &line[val_start..line.len() - 1];
                            let no_bare_cr = !val.contains(&b'\r');
                            if no_bare_cr {
                                let trimmed_lead: Vec<u8> = val
                                    .iter()
                                    .copied()
                                    .skip_while(|&b| b == b' ' || b == b'\t')
                                    .collect();
                                let trim_end = trimmed_lead
                                    .iter()
                                    .rposition(|&b| b != b' ' && b != b'\t')
                                    .map(|p| p + 1)
                                    .unwrap_or(0);
                                let core = &trimmed_lead[..trim_end];
                                let no_inner_ws = !core.iter().any(|&b| b == b' ' || b == b'\t');
                                if no_inner_ws && core == expected {
                                    first_ok = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        line_idx += 1;
        pos = if line_has_lf { next_lf + 1 } else { limit };
    }

    let origin_ok = found_end && xov_count == 1 && first_ok;
    (out, limit, origin_ok)
}

#[test]
fn origin_verify_redaction_and_auth_unit_cases() {
    extern crate alloc;
    use alloc::{format, string::String};
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let alt: [u8; 64] = *b"fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

    let run = |raw: &[u8]| -> ([u8; MAX_HEADER_BYTES], usize, bool) {
        let mut buf = [0u8; MAX_HEADER_BYTES];
        buf[..raw.len()].copy_from_slice(raw);
        let (rlen, ok) = authenticate_and_redact_origin_verify_ct(&mut buf, raw.len(), &tok);
        let (exp_buf, exp_len, exp_ok) = ref_authenticate_and_redact(
            &{
                let mut b = [0u8; MAX_HEADER_BYTES];
                b[..raw.len()].copy_from_slice(raw);
                b
            },
            raw.len(),
            &tok,
        );
        assert_eq!(
            (rlen, ok),
            (exp_len, exp_ok),
            "mismatch on {:?}",
            String::from_utf8_lossy(raw)
        );
        assert_eq!(
            buf,
            exp_buf,
            "buf mismatch on {:?}",
            String::from_utf8_lossy(raw)
        );
        (buf, rlen, ok)
    };

    // 1. Valid header (mixed case + value leading/trailing OWS) -> true and fully redacted
    let valid_ws = format!(
        "GET / HTTP/1.1\r\nHost: example.com\r\nx-OrIgIn-VeRiFy: \t {}  \r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    let (b1, l1, ok1) = run(valid_ws.as_bytes());
    assert!(ok1);
    assert_eq!(l1, valid_ws.len());
    assert!(
        !b1[..l1]
            .windows(8)
            .any(|w| tok.windows(8).any(|tw| w == tw))
    );

    // 2. Missing header -> false
    let (_, l2, ok2) = run(b"GET / HTTP/1.1\r\nHost: example.com\r\n\r\n");
    assert!(!ok2);
    assert!(l2 > 0);

    // 3. Whitespace before ':' -> false AND redacted
    let ws_colon = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify : {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    let (b3, l3, ok3) = run(ws_colon.as_bytes());
    assert!(!ok3);
    assert!(
        !b3[..l3]
            .windows(8)
            .any(|w| tok.windows(8).any(|tw| w == tw))
    );

    // 4. Leading whitespace before header name -> false AND redacted
    let lead_ws_name = format!(
        "GET / HTTP/1.1\r\n  X-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    let (b4, l4, ok4) = run(lead_ws_name.as_bytes());
    assert!(!ok4);
    assert!(
        !b4[..l4]
            .windows(8)
            .any(|w| tok.windows(8).any(|tw| w == tw))
    );

    // 5. Duplicate X-Origin-Verify headers (valid + invalid, valid + valid, invalid + valid) -> false AND all redacted
    let dup1 = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}\r\nX-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap(),
        core::str::from_utf8(&alt).unwrap()
    );
    let (b5, l5, ok5) = run(dup1.as_bytes());
    assert!(!ok5);
    assert!(
        !b5[..l5]
            .windows(8)
            .any(|w| tok.windows(8).any(|tw| w == tw) || alt.windows(8).any(|tw| w == tw))
    );

    let dup2 = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}\r\nX-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap(),
        core::str::from_utf8(&tok).unwrap()
    );
    let (b6, l6, ok6) = run(dup2.as_bytes());
    assert!(!ok6);
    assert!(
        !b6[..l6]
            .windows(8)
            .any(|w| tok.windows(8).any(|tw| w == tw))
    );

    // 6. Wrong / short / long / embedded whitespace tokens -> false AND redacted
    let wrong = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&alt).unwrap()
    );
    assert!(!run(wrong.as_bytes()).2);
    let short = "GET / HTTP/1.1\r\nX-Origin-Verify: short\r\n\r\n";
    assert!(!run(short.as_bytes()).2);
    let long = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}Z\r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    assert!(!run(long.as_bytes()).2);
    let split_ws = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {} {}\r\n\r\n",
        core::str::from_utf8(&tok[..32]).unwrap(),
        core::str::from_utf8(&tok[32..]).unwrap()
    );
    assert!(!run(split_ws.as_bytes()).2);

    // 7. Split incomplete header -> (0, false) and untouched
    let split_inc = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}",
        core::str::from_utf8(&tok[..32]).unwrap()
    );
    let (b7, l7, ok7) = run(split_inc.as_bytes());
    assert_eq!((l7, ok7), (0, false));
    assert_eq!(&b7[..split_inc.len()], split_inc.as_bytes());

    // 8. Pipelined 2nd request after \r\n\r\n -> untouched and not included in release_len
    let req1 = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    let req2 = format!(
        "GET /2 HTTP/1.1\r\nX-Origin-Verify: {}\r\n\r\n",
        core::str::from_utf8(&tok).unwrap()
    );
    let pipe = format!("{req1}{req2}");
    let (b8, l8, ok8) = run(pipe.as_bytes());
    assert!(ok8);
    assert_eq!(l8, req1.len());
    assert_eq!(&b8[l8..pipe.len()], req2.as_bytes());

    // 9. Over-length MAX_HEADER_BYTES buffer with unterminated X-Origin-Verify -> release_len = MAX_HEADER_BYTES, false, redacted
    let prefix = b"GET / HTTP/1.1\r\nX-Origin-Verify: ";
    let mut over = [b'A'; MAX_HEADER_BYTES];
    over[..prefix.len()].copy_from_slice(prefix);
    over[prefix.len()..prefix.len() + 64].copy_from_slice(&tok);
    let (b9, l9, ok9) = run(&over);
    assert_eq!((l9, ok9), (MAX_HEADER_BYTES, false));
    assert!(
        b9[prefix.len()..MAX_HEADER_BYTES]
            .iter()
            .all(|&c| c == b'x')
    );

    // 10. Multi-KiB request (> 10 KiB headers) succeeds cleanly under 16 KiB MAX_HEADER_BYTES
    let big_hdr = format!(
        "GET / HTTP/1.1\r\nHost: example.com\r\nCookie: {}\r\nX-Origin-Verify: {}\r\n\r\n",
        "c".repeat(12_000),
        core::str::from_utf8(&tok).unwrap()
    );
    let (b10, l10, ok10) = run(big_hdr.as_bytes());
    assert!(ok10);
    assert_eq!(l10, big_hdr.len());
    assert_eq!(parse_request_ranges(&b10[..l10]).status, PARSE_OK);
}

#[test]
fn origin_verify_redaction_and_auth_fuzz_differential() {
    extern crate alloc;
    use alloc::string::String;
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let mut seed: u64 = 0x517cc1b7_27220a95u64;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let seps: [&[u8]; 4] = [b"\r\n", b"\n", b"\r", b"\r\n"];
    for iter in 0..2500 {
        let mut raw = Vec::<u8>::with_capacity(MAX_HEADER_BYTES);
        raw.extend_from_slice(b"GET /");
        let path_chars = (next_u64() % 12) as usize;
        for _ in 0..path_chars {
            raw.push(b'a' + (next_u64() % 26) as u8);
        }
        raw.extend_from_slice(b" HTTP/1.1");
        raw.extend_from_slice(seps[(next_u64() % 4) as usize]);

        let n_hdrs = (next_u64() % 6) as usize;
        for _ in 0..n_hdrs {
            let mode = next_u64() % 8;
            if mode == 0 {
                raw.extend_from_slice(b"Host: example.com\r\n");
            } else if mode <= 5 {
                if (next_u64() % 5) == 0 {
                    raw.extend_from_slice(b" ");
                }
                for &ch in b"x-origin-verify" {
                    let flip = ((next_u64() % 2) == 0) && ch.is_ascii_alphabetic();
                    raw.push(if flip { ch.to_ascii_uppercase() } else { ch });
                }
                if (next_u64() % 5) == 0 {
                    raw.extend_from_slice(b"\t");
                }
                raw.push(b':');
                if (next_u64() % 2) == 0 {
                    raw.extend_from_slice(b" \t");
                }
                match mode {
                    1 => raw.extend_from_slice(&tok),
                    2 => {
                        let mut bad = tok;
                        bad[(next_u64() % 64) as usize] ^= 1;
                        raw.extend_from_slice(&bad);
                    }
                    3 => {
                        raw.extend_from_slice(&tok[..32]);
                        raw.push(b' ');
                        raw.extend_from_slice(&tok[32..]);
                    }
                    4 => raw.extend_from_slice(&tok[..63]),
                    _ => {
                        raw.extend_from_slice(&tok[..10]);
                        raw.push(b'\r');
                        raw.extend_from_slice(&tok[10..]);
                    }
                }
                if (next_u64() % 3) == 0 {
                    raw.extend_from_slice(b"  ");
                }
                raw.extend_from_slice(seps[(next_u64() % 4) as usize]);
            } else {
                raw.extend_from_slice(b"X-Other: ");
                let k = (next_u64() % 24) as usize;
                for _ in 0..k {
                    raw.push(b'0' + (next_u64() % 10) as u8);
                }
                raw.extend_from_slice(b"\r\n");
            }
        }
        let finish_mode = next_u64() % 5;
        if finish_mode != 0 {
            raw.extend_from_slice(b"\r\n");
        }
        if finish_mode == 2 {
            // Append pipelined 2nd request carrying the real token
            raw.extend_from_slice(b"GET /next HTTP/1.1\r\nX-Origin-Verify: ");
            raw.extend_from_slice(&tok);
            raw.extend_from_slice(b"\r\n\r\n");
        } else if finish_mode == 3 && iter < 64 {
            // Pad to full MAX_HEADER_BYTES without \r\n\r\n
            raw.resize(MAX_HEADER_BYTES, b'z');
        }
        let len = raw.len().min(MAX_HEADER_BYTES);
        let mut actual_buf = [0u8; MAX_HEADER_BYTES];
        actual_buf[..len].copy_from_slice(&raw[..len]);
        let ref_orig = actual_buf;

        let (act_len, act_ok) =
            authenticate_and_redact_origin_verify_ct(&mut actual_buf, len, &tok);
        let (exp_buf, exp_len, exp_ok) = ref_authenticate_and_redact(&ref_orig, len, &tok);

        assert_eq!(
            (act_len, act_ok),
            (exp_len, exp_ok),
            "len/ok mismatch for len={len} input={:?}",
            String::from_utf8_lossy(&raw[..len])
        );
        assert_eq!(actual_buf, exp_buf);
        if !raw[..len].contains(&b'\r')
            || raw[..len]
                .windows(2)
                .all(|w| w[0] != b'\r' || w[1] == b'\n')
        {
            assert!(
                !actual_buf[..act_len]
                    .windows(8)
                    .any(|w| tok.windows(8).any(|tw| w == tw)),
                "token byte window leaked in actual_buf[..{act_len}]: {:?}",
                String::from_utf8_lossy(&actual_buf[..act_len])
            );
        }
    }
}

#[test]
fn http10_connection_close_is_sticky() {
    let req_close_then_ka =
        b"GET / HTTP/1.0\r\nConnection: close\r\nConnection: keep-alive\r\n\r\n";
    let parsed = parse_request(req_close_then_ka);
    assert_eq!(parsed.status, PARSE_OK);
    assert!(!parsed.keep_alive);

    let req_ka_then_close =
        b"GET / HTTP/1.0\r\nConnection: keep-alive\r\nConnection: close\r\n\r\n";
    let parsed2 = parse_request(req_ka_then_close);
    assert_eq!(parsed2.status, PARSE_OK);
    assert!(!parsed2.keep_alive);

    let req_ka_only = b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n";
    let parsed3 = parse_request(req_ka_only);
    assert_eq!(parsed3.status, PARSE_OK);
    assert!(parsed3.keep_alive);
}

#[test]
fn synthetic_error_responses_include_nosniff() {
    let only_idx = encode(&[EncodeEntry {
        path: b"/index.html",
        headers: b"Content-Type: text/html; charset=utf-8\r\nETag: \"idx\"\r\n",
        identity: b"hi",
        gzip: None,
        br: None,
    }])
    .unwrap();
    let content = Content::parse(&only_idx).unwrap();
    let tok: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let nosniff = b"X-Content-Type-Options: nosniff\r\n";

    let cases: &[(&[u8], bool, u16)] = &[
        (b"GET /../bad HTTP/1.1\r\nHost: a\r\n\r\n", false, 400),
        (b"GET / HTTP/1.1\r\nHost: a\r\n\r\n", true, 403),
        (b"GET /missing HTTP/1.1\r\nHost: a\r\n\r\n", false, 404),
        (
            b"GET /missing HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n",
            false,
            404,
        ),
        (b"POST / HTTP/1.1\r\nHost: a\r\n\r\n", false, 405),
    ];

    for &(raw, require_tok, status) in cases {
        let req_tok = if require_tok { Some(&tok) } else { None };
        let parsed = parse_request(raw);
        let plan = plan_response_authenticated(&content, &parsed, req_tok);
        let cached = plan_cached_response_authenticated(&content, &parsed, req_tok);
        let ranges = parse_request_ranges(raw);
        let cached_range =
            plan_cached_response_from_ranges(&content, raw, &ranges, require_tok, &tok);
        for (label, wire, code, inlined) in [
            ("plan", collect_streamed(&plan, 32), plan.status_code, true),
            (
                "cached",
                collect_cached(&cached, &content, 32),
                cached.status_code,
                cached.hdr_inlined,
            ),
            (
                "range",
                collect_cached(&cached_range, &content, 32),
                cached_range.status_code,
                cached_range.hdr_inlined,
            ),
        ] {
            assert_eq!(code, status, "{label} status");
            assert!(inlined, "{label} must inline headers inside CACHED_HDR_CAP");
            assert!(
                wire.windows(nosniff.len()).any(|w| w == nosniff),
                "{label} {status} missing nosniff header: {:?}",
                core::str::from_utf8(&wire)
            );
        }
    }
}

#[test]
fn cached_response_check_wf_exec_accepts_valid_and_rejects_corrupted() {
    assert_eq!(core::mem::size_of::<CachedResponse>(), 408);
    assert!(core::mem::size_of::<CachedResponse>() <= 416);

    let blob = sample_content_blob();
    let content = Content::parse(&blob).unwrap();

    // Valid inlined 200 (br), 200 (gzip), 200 (identity), HEAD, 304, 404, 400.
    for raw in [
        &b"GET / HTTP/1.1\r\nHost: e\r\nAccept-Encoding: br\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: e\r\nAccept-Encoding: gzip\r\n\r\n"[..],
        &b"GET / HTTP/1.1\r\nHost: e\r\n\r\n"[..],
        &b"HEAD / HTTP/1.1\r\nHost: e\r\n\r\n"[..],
        &b"GET /index.html HTTP/1.1\r\nHost: e\r\nIf-None-Match: \"abc123etag\"\r\n\r\n"[..],
        &b"GET /missing HTTP/1.1\r\nHost: e\r\n\r\n"[..],
        &b"GET /../secret HTTP/1.1\r\nHost: e\r\n\r\n"[..],
    ] {
        let req = parse_request(raw);
        let cr = plan_cached_response(&content, &req);
        assert!(
            cr.check_wf_exec(&content),
            "expected valid cached response for {:?}",
            core::str::from_utf8(raw)
        );
    }

    // Valid non-inlined long-header fallback.
    let long_hdrs = [b'H'; 300];
    let mut hdr_vec = Vec::from(&b"X-Long: "[..]);
    hdr_vec.extend_from_slice(&long_hdrs);
    hdr_vec.extend_from_slice(b"\r\n");
    let long_blob = encode(&[EncodeEntry {
        path: b"/long",
        headers: &hdr_vec,
        identity: b"LONG_BODY",
        gzip: None,
        br: None,
    }])
    .unwrap();
    let long_content = Content::parse(&long_blob).unwrap();
    let long_req = parse_request(b"GET /long HTTP/1.1\r\nHost: e\r\n\r\n");
    let long_cr = plan_cached_response(&long_content, &long_req);
    assert!(!long_cr.hdr_inlined);
    assert!(long_cr.check_wf_exec(&long_content));

    // Untrusted buddy buffer corruption rejections on inlined response.
    let base_req = parse_request(b"GET / HTTP/1.1\r\nHost: e\r\nAccept-Encoding: br\r\n\r\n");
    let base = plan_cached_response(&content, &base_req);
    assert!(base.check_wf_exec(&content));

    let mut bad = base;
    bad.hdr_len = CACHED_HDR_CAP + 1;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.len_header_len = 37;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.body_encoding = BODY_ENC_BR + 1;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.body_len = 0x2000_0001;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.total_len = 0x4000_0001;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.has_body = false;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.has_entry = false;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.has_entry = false;
    bad.has_body = false;
    bad.body_len = 0;
    bad.hdr_inlined = false;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.total_len = bad.total_len.wrapping_add(1);
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.entry_idx = content.len();
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.entry_idx = usize::MAX;
    assert!(!bad.check_wf_exec(&content));

    let mut bad = base;
    bad.body_len -= 1;
    bad.total_len -= 1;
    assert!(!bad.check_wf_exec(&content));

    // Corruption on non-inlined long-header response.
    let mut bad_long = long_cr;
    bad_long.total_len += 1;
    assert!(!bad_long.check_wf_exec(&long_content));

    let mut bad_long = long_cr;
    bad_long.entry_idx = long_content.len();
    assert!(!bad_long.check_wf_exec(&long_content));

    // Zeroed CachedResponse is valid (has_entry = false, hdr_inlined = false -> rejected!).
    assert!(!CachedResponse::zeroed().check_wf_exec(&content));
}
