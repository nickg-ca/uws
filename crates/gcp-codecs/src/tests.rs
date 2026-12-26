use crate::{
    base64_decode_strict_ct, encode_tls_secret_bundle_v2, parse_tls_secret_bundle_v2,
    sm_bundle_v2_public_ranges, validate_tls_secret_bundle_hdr_v2_ct,
};

fn test_xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

#[test]
fn base64_decode_strict_ct_rejects_over_1000_invalid_vectors() {
    let mut count = 0usize;
    let mut rng: u64 = 0x1234_5678_9abc_def0;

    // 1. Non-canonical pad bits for 2-char and 3-char final groups.
    for lo_bits in 1u8..16u8 {
        // 1-byte output with non-zero lower 4 bits in 2nd char: e.g. 'Z' (25) -> idx 25+lo_bits if canonical changed.
        let c1 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
            [(0b01_0000usize | (lo_bits as usize)) & 63];
        let src = [b'Z', c1, b'=', b'='];
        let mut out = [0u8; 8];
        assert_eq!(base64_decode_strict_ct(&src, 4, &mut out), (false, 0));
        count += 1;
    }
    for lo_bits in 1u8..4u8 {
        let c2 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
            [(0b10_1100usize | (lo_bits as usize)) & 63];
        let src = [b'Z', b'm', c2, b'='];
        let mut out = [0u8; 8];
        assert_eq!(base64_decode_strict_ct(&src, 4, &mut out), (false, 0));
        count += 1;
    }

    // 2. Structural padding/whitespace/base64url/non-mod4 edge cases.
    let fixed_bad: &[(&[u8], usize)] = &[
        (b"Zg==Zm8=", 8),
        (b"Zg=a", 4),
        (b"Z===", 4),
        (b"====", 4),
        (b"Zm=v", 4),
        (b"=m9v", 4),
        (b"Zm8=Zg==", 8),
        (b"Zm9 v", 4),
        (b"Zm9\nv", 4),
        (b"Zm9\rv", 4),
        (b"Zm9\tv", 4),
        (b"Zm9v\n", 4),
        (b"-__-", 4),
        (b"Zg__    ", 4),
    ];
    for &(raw, slen) in fixed_bad {
        let mut buf = [b'A'; 16];
        buf[..raw.len()].copy_from_slice(raw);
        let mut out = [0u8; 16];
        let res = base64_decode_strict_ct(&buf, slen, &mut out);
        if raw == b"Zm9v\n" {
            assert_eq!(res, (true, 3));
        } else {
            assert_eq!(
                res,
                (false, 0),
                "should reject {:?}",
                core::str::from_utf8(raw)
            );
        }
        count += 1;
    }

    // 3. Non-multiple-of-4 secret_len inside a mod-4 buffer.
    for slen in [1usize, 2, 3, 5, 6, 7, 9, 10, 11] {
        let mut buf = [b'A'; 16];
        buf[slen..].fill(b'A');
        let mut out = [0u8; 16];
        assert_eq!(base64_decode_strict_ct(&buf, slen, &mut out), (false, 0));
        count += 1;
    }

    // 4. >= 1,050 PRNG invalid vectors (mutated byte / base64url / mid-'=' / bad pad).
    for iter in 0..1100usize {
        let g = (iter % 16) + 1;
        let slen = g * 4;
        let mut src = [b'A'; 80];
        for b in &mut src[..slen] {
            let v = (test_xorshift64(&mut rng) % 64) as usize;
            *b = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"[v];
        }
        let pos = (test_xorshift64(&mut rng) as usize) % slen;
        match iter % 5 {
            0 => src[pos] = b'-',
            1 => src[pos] = b'_',
            2 => src[pos] = b' ',
            3 => src[pos] = b'\n',
            _ => {
                // Mid-string '=' or non-final-group '='.
                let eq_pos = if slen > 4 { pos % (slen - 2) } else { 0 };
                src[eq_pos] = b'=';
            }
        }
        let mut out = [0u8; 64];
        assert_eq!(
            base64_decode_strict_ct(&src[..slen + 4], slen, &mut out),
            (false, 0),
            "iter {iter} passed unexpectedly"
        );
        count += 1;
    }
    assert!(count > 1000);
}

#[test]
fn validate_tls_secret_bundle_hdr_v2_ct_matches_parser() {
    let cert_priv = [0x11u8; 48];
    let acct_priv = [0x22u8; 48];
    let chain_entries = [0x00, 0x00, 0x00, 0x03, 0x30, 0x82, 0x01];
    let not_after = 0x0102_0304_0506_0708u64;
    let mut small = [0u8; 6258];
    let written = encode_tls_secret_bundle_v2(
        &cert_priv,
        &acct_priv,
        not_after,
        &chain_entries,
        &mut small,
    )
    .unwrap();
    let mut fixed = [0u8; 8192];
    fixed[..written].copy_from_slice(&small[..written]);

    assert!(validate_tls_secret_bundle_hdr_v2_ct(&fixed, written));
    assert!(parse_tls_secret_bundle_v2(&fixed[..written]).is_some());

    // Every magic byte flip (including 0x32 -> 0x31 i.e. UWSTLS01) must be rejected by v2 check.
    for idx in 0..8 {
        fixed[idx] ^= 0x03;
        assert!(parse_tls_secret_bundle_v2(&fixed[..written]).is_none());
        fixed[idx] ^= 0x03;
    }

    // Short / mismatched exact lengths and out-of-range chain lengths must be rejected.
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, 0));
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, 114));
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, written - 1));
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, written + 1));
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, 8192));

    let saved112 = fixed[112];
    let saved113 = fixed[113];
    fixed[112] = 0;
    fixed[113] = 0;
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, 114));
    fixed[112] = (6145 >> 8) as u8;
    fixed[113] = (6145 & 0xff) as u8;
    assert!(!validate_tls_secret_bundle_hdr_v2_ct(&fixed, 114 + 6145));
    fixed[112] = (6144 >> 8) as u8;
    fixed[113] = (6144 & 0xff) as u8;
    assert!(validate_tls_secret_bundle_hdr_v2_ct(&fixed, 114 + 6144));
    fixed[112] = saved112;
    fixed[113] = saved113;
    assert!(validate_tls_secret_bundle_hdr_v2_ct(&fixed, written));

    let ((na_lo, na_hi), (cc_lo, cc_hi)) = sm_bundle_v2_public_ranges(written);
    assert_eq!((na_lo, na_hi), (104, 112));
    assert_eq!((cc_lo, cc_hi), (114, written));
    assert!(na_lo >= 104 && cc_lo >= 104 && na_hi <= written && cc_hi <= written);
}

#[test]
fn uwstls02_golden_vector() {
    let mut cert_priv = [0u8; 48];
    for (i, b) in cert_priv.iter_mut().enumerate() {
        *b = (0x11 + i) as u8;
    }
    let acct_priv = [0u8; 48];
    let not_after: u64 = 1_900_000_000;
    // Two TLS 1.3 CertificateEntry items: [len24(3), 0x30, 0x82, 0x01, ext16(0)] + [len24(2), 0x30, 0x00, ext16(0)]
    let chain_entries = [
        0x00, 0x00, 0x03, 0x30, 0x82, 0x01, 0x00, 0x00, 0x00, 0x00, 0x02, 0x30, 0x00, 0x00, 0x00,
    ];
    let mut buf = [0u8; 6258];
    let written =
        encode_tls_secret_bundle_v2(&cert_priv, &acct_priv, not_after, &chain_entries, &mut buf)
            .unwrap();
    assert_eq!(written, 114 + chain_entries.len());
    assert_eq!(&buf[..8], b"UWSTLS02");
    assert_eq!(&buf[8..56], &cert_priv);
    assert_eq!(&buf[56..104], &acct_priv);
    assert_eq!(&buf[104..112], &not_after.to_be_bytes());
    assert_eq!(&buf[112..114], &(chain_entries.len() as u16).to_be_bytes());
    assert_eq!(&buf[114..written], &chain_entries);

    let mut padded = [0u8; 8192];
    padded[..written].copy_from_slice(&buf[..written]);
    assert!(validate_tls_secret_bundle_hdr_v2_ct(&padded, written));
    let hdr = parse_tls_secret_bundle_v2(&buf[..written]).unwrap();
    assert_eq!(hdr.cert_priv_scalar, cert_priv);
    assert_eq!(hdr.acct_priv_scalar, acct_priv);
    assert_eq!(hdr.not_after_unix_secs, not_after);
    assert_eq!(hdr.cert_chain_offset, 114);
    assert_eq!(hdr.cert_chain_len, chain_entries.len());
}

#[test]
fn uwstls02_accepts_absent_zero_account_key() {
    let cert_priv = [0x42u8; 48];
    let acct_priv = [0u8; 48];
    let not_after: u64 = 1_950_000_000;
    let chain_entries = [0x00, 0x00, 0x03, 0x30, 0x82, 0x01, 0x00, 0x00];
    let mut buf = [0u8; 6258];
    let written =
        encode_tls_secret_bundle_v2(&cert_priv, &acct_priv, not_after, &chain_entries, &mut buf)
            .unwrap();
    let mut padded = [0u8; 8192];
    padded[..written].copy_from_slice(&buf[..written]);
    assert!(validate_tls_secret_bundle_hdr_v2_ct(&padded, written));
    let hdr = parse_tls_secret_bundle_v2(&buf[..written]).unwrap();
    assert_eq!(hdr.cert_priv_scalar, cert_priv);
    assert_eq!(hdr.acct_priv_scalar, [0u8; 48]);
    assert_eq!(hdr.not_after_unix_secs, not_after);
    assert_eq!(hdr.cert_chain_len, chain_entries.len());
    let ((na_lo, na_hi), (cc_lo, cc_hi)) = sm_bundle_v2_public_ranges(written);
    assert_eq!((na_lo, na_hi), (104, 112));
    assert_eq!((cc_lo, cc_hi), (114, written));
}

#[test]
fn json_extract_string_field_ct_handles_escaped_quotes_in_keys_and_values() {
    let cases: [&[u8]; 8] = [
        br#"{"a\"data":"FAKE","data":"REAL"}"#,
        br#"{"da\"ta":"FAKE","data":"REAL"}"#,
        br#"{"ignore":"foo\"data":"FAKE","data":"REAL"}"#,
        br#"{"data\"":"FAKE","data":"REAL"}"#,
        br#"{"a":"","data":"REAL"}"#,
        br#"{"da":"x","data":"REAL"}"#,
        br#"{"":"","data":"REAL"}"#,
        br#"{"da":"foo\"data\":\"FAKE\"","data":"REAL"}"#,
    ];
    for json in cases {
        let mut out = [0u8; 64];
        let mut work = [0u8; 256];
        let mut shift = [0u16; 256];
        let (found, len) = crate::json_extract_string_field_ct(
            json,
            json.len(),
            b"data",
            &mut out,
            &mut work[..json.len()],
            &mut shift[..json.len()],
        );
        assert!(
            found,
            "expected to find data in {:?}",
            core::str::from_utf8(json)
        );
        assert_eq!(&out[..len], b"REAL");
    }
}

#[test]
fn build_secret_manager_access_request_rejects_invalid_bearer_token() {
    let mut out = [0u8; 2560];
    assert!(
        crate::build_secret_manager_access_request(
            b"proj-1",
            b"tls-cert",
            b"ya29.valid_token-123",
            &mut out
        )
        .is_some()
    );
    // Reject CR, LF, space, CTL, DEL, and non-ASCII bytes to prevent header injection.
    for bad in [
        b"tok\r\nX-Injected: 1".as_slice(),
        b"tok\nval".as_slice(),
        b"tok val".as_slice(),
        b"tok\x00val".as_slice(),
        b"tok\x1fval".as_slice(),
        b"tok\x7fval".as_slice(),
        b"tok\x80val".as_slice(),
    ] {
        assert_eq!(
            crate::build_secret_manager_access_request(b"proj-1", b"tls-cert", bad, &mut out),
            None,
            "expected rejection for bearer token {:?}",
            bad
        );
    }
}

#[test]
fn json_extract_string_field_ct_decodes_t_b_f_escapes() {
    let json = br#"{"k":"a\tb\bc\fd\ne\rf"}"#;
    let mut out = [0u8; 64];
    let mut work = [0u8; 64];
    let mut shift = [0u16; 64];
    let (found, len) = crate::json_extract_string_field_ct(
        json,
        json.len(),
        b"k",
        &mut out,
        &mut work[..json.len()],
        &mut shift[..json.len()],
    );
    assert!(found);
    assert_eq!(&out[..len], b"a\tb\x08c\x0cd\ne\rf");
}

#[test]
fn http_deframe_ct_strict_framing_and_status_line() {
    // Valid HTTP/1.1 Content-Length response
    let ok_cl = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello";
    let d = crate::http_deframe_ct(ok_cl, ok_cl.len(), false);
    assert!(d.valid && d.complete);
    assert_eq!(d.status_code, 200);
    assert_eq!(d.body_total_len, 5);

    // Valid HTTP/1.0 and empty reason phrase (CR at byte 12)
    let ok_v10_cr = b"HTTP/1.0 200\r\nContent-Length: 2 \t\r\n\r\nhi";
    let d = crate::http_deframe_ct(ok_v10_cr, ok_v10_cr.len(), false);
    assert!(d.valid && d.complete);
    assert_eq!(d.status_code, 200);
    assert_eq!(d.body_total_len, 2);

    // Valid trimmed Transfer-Encoding: chunked (mixed case + OWS)
    let ok_te = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: \t ChUnKeD \r\n\r\n5\r\nhello\r\n0\r\n\r\n";
    let d = crate::http_deframe_ct(ok_te, ok_te.len(), false);
    assert!(d.valid && d.complete && d.is_chunked);
    assert_eq!(d.body_total_len, 5);

    // Reject invalid HTTP minor version at byte 7
    let bad_ver = b"HTTP/1.2 200 OK\r\nContent-Length: 0\r\n\r\n";
    let d = crate::http_deframe_ct(bad_ver, bad_ver.len(), false);
    assert!(!d.valid && !d.complete);
    assert_eq!(d.status_code, 0);

    // Reject invalid byte 12 (neither ' ' nor '\r')
    let bad_b12 = b"HTTP/1.1 2000\r\nContent-Length: 0\r\n\r\n";
    let d = crate::http_deframe_ct(bad_b12, bad_b12.len(), false);
    assert!(!d.valid && !d.complete);
    assert_eq!(d.status_code, 0);

    // Reject internal whitespace in Content-Length ("1 2")
    let bad_cl_ws = b"HTTP/1.1 200 OK\r\nContent-Length: 1 2\r\n\r\n012345678901";
    let d = crate::http_deframe_ct(bad_cl_ws, bad_cl_ws.len(), false);
    assert!(!d.valid && !d.complete);

    // Reject substring "unchunked" or compound Transfer-Encoding
    for bad_te in [
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: unchunked\r\n\r\n0\r\n\r\n".as_slice(),
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\n0\r\n\r\n".as_slice(),
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n".as_slice(),
    ] {
        let d = crate::http_deframe_ct(bad_te, bad_te.len(), false);
        assert!(
            !d.valid && !d.complete,
            "should reject {:?}",
            core::str::from_utf8(bad_te)
        );
    }

    // Reject duplicate Content-Length (both identical and conflicting)
    for dup_cl in [
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 5\r\n\r\nhello".as_slice(),
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 3\r\n\r\nhello".as_slice(),
    ] {
        let d = crate::http_deframe_ct(dup_cl, dup_cl.len(), false);
        assert!(!d.valid && !d.complete);
    }

    // Reject duplicate Transfer-Encoding
    let dup_te = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
    let d = crate::http_deframe_ct(dup_te, dup_te.len(), false);
    assert!(!d.valid && !d.complete);

    // Reject conflicting Transfer-Encoding + Content-Length (in either order)
    for conflict in [
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n5\r\nhello\r\n0\r\n\r\n".as_slice(),
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n".as_slice(),
    ] {
        let d = crate::http_deframe_ct(conflict, conflict.len(), false);
        assert!(!d.valid && !d.complete);
    }
}
