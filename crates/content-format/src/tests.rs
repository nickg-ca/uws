extern crate std;

use alloc::vec;
use alloc::vec::Vec;

use crate::*;

fn sample() -> Vec<u8> {
    encode(&[
        EncodeEntry {
            path: b"/style.css",
            headers: b"Content-Type: text/css\r\n",
            identity: b"body{}",
            gzip: None,
            br: Some(b"\x0b\x02\x80body{}\x03"),
        },
        EncodeEntry {
            path: b"/",
            headers: b"Content-Type: text/html\r\n",
            identity: b"<h1>hi</h1>",
            gzip: Some(b"gz"),
            br: None,
        },
        EncodeEntry {
            path: b"/posts/a/",
            headers: b"",
            identity: b"",
            gzip: None,
            br: None,
        },
    ])
    .unwrap()
}

#[test]
fn round_trip() {
    let blob = sample();
    let c = Content::parse(&blob).expect("valid");
    assert_eq!(c.len(), 3);
    let i = c.find(b"/").unwrap();
    let e = c.entry(i);
    assert_eq!(e.path, b"/");
    assert_eq!(e.identity, b"<h1>hi</h1>");
    assert_eq!(e.gzip, Some(&b"gz"[..]));
    assert_eq!(e.br, None);
    let e = c.entry(c.find(b"/style.css").unwrap());
    assert_eq!(e.headers, b"Content-Type: text/css\r\n");
    assert!(e.br.is_some());
    let e = c.entry(c.find(b"/posts/a/").unwrap());
    assert_eq!(e.identity, b"");
    assert_eq!(c.find(b"/nope"), None);
    assert_eq!(c.find(b""), None);
    assert_eq!(c.find(b"/style.cs"), None);
    assert_eq!(c.find(b"/style.css2"), None);
}

#[test]
fn empty_table() {
    let blob = encode(&[]).unwrap();
    let c = Content::parse(&blob).unwrap();
    assert!(c.is_empty());
    assert_eq!(c.find(b"/"), None);
}

#[test]
fn encoder_rejects_bad_input() {
    let e = |path: &'static [u8]| EncodeEntry {
        path,
        headers: b"",
        identity: b"",
        gzip: None,
        br: None,
    };
    assert!(matches!(encode(&[e(b"x")]), Err(EncodeError::BadPath(_))));
    assert!(matches!(encode(&[e(b"")]), Err(EncodeError::BadPath(_))));
    assert!(matches!(
        encode(&[e(b"/a"), e(b"/a")]),
        Err(EncodeError::Duplicate(_))
    ));
}

#[test]
fn parser_rejects_corruption() {
    let blob = sample();
    // Truncations never panic and are rejected.
    for n in 0..blob.len() {
        let _ = Content::parse(&blob[..n]);
    }
    assert!(Content::parse(&blob[..HEADER_LEN + 39]).is_none());
    // Every single-byte flip in the header + table either parses or is rejected; never panics.
    let table_end = HEADER_LEN + 3 * ENTRY_LEN;
    for i in 0..table_end {
        for v in [0u8, 1, 0x2f, 0x7f, 0xff] {
            let mut b = blob.clone();
            b[i] = v;
            if let Some(c) = Content::parse(&b) {
                for k in 0..c.len() {
                    let _ = c.entry(k);
                }
            }
        }
    }
    // Unsorted tables are rejected: swap the first two entries' path ranges.
    let mut b = blob.clone();
    let (p0, p1) = (HEADER_LEN, HEADER_LEN + ENTRY_LEN);
    let tmp: Vec<u8> = b[p0..p0 + 8].to_vec();
    b.copy_within(p1..p1 + 8, p0);
    b[p1..p1 + 8].copy_from_slice(&tmp);
    assert!(Content::parse(&b).is_none());
    // Bad magic.
    let mut b = blob.clone();
    b[0] = b'X';
    assert!(Content::parse(&b).is_none());
    // Path not starting with '/'.
    let mut b = blob;
    let off = u32::from_le_bytes(b[p0..p0 + 4].try_into().unwrap()) as usize;
    b[off] = b'x';
    assert!(Content::parse(&b).is_none());
}

#[test]
fn compare_matches_slice_ord() {
    let words: Vec<&[u8]> = vec![b"", b"/", b"/a", b"/a/", b"/ab", b"/b", b"\xff", b"a"];
    for a in &words {
        for b in &words {
            let expected = match a.cmp(b) {
                core::cmp::Ordering::Less => -1,
                core::cmp::Ordering::Equal => 0,
                core::cmp::Ordering::Greater => 1,
            };
            assert_eq!(compare(a, b), expected, "{a:?} vs {b:?}");
        }
    }
}
