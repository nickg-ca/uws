//! Unit tests for the Keccak / SHA-3 / SHAKE module (NIST ACVP vectors + streaming checks).

use super::*;

const VECTORS: &str = include_str!("../../test_vectors/sha3_shake_acvp.txt");

fn hex_val(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => panic!("bad hex digit"),
    }
}

/// Decode hex (`-` means empty) into `out`, returning the byte length.
fn unhex(s: &str, out: &mut [u8]) -> usize {
    if s == "-" {
        return 0;
    }
    let b = s.as_bytes();
    assert!(b.len() % 2 == 0);
    let n = b.len() / 2;
    assert!(n <= out.len());
    let mut i = 0;
    while i < n {
        out[i] = (hex_val(b[2 * i]) << 4) | hex_val(b[2 * i + 1]);
        i += 1;
    }
    n
}

struct Vector {
    alg: &'static str,
    msg: [u8; 4096],
    msg_len: usize,
    md: [u8; 4096],
    md_len: usize,
}

fn alg_name(a: &str) -> &'static str {
    match a {
        "SHA3-256" => "SHA3-256",
        "SHA3-512" => "SHA3-512",
        "SHAKE-128" => "SHAKE-128",
        "SHAKE-256" => "SHAKE-256",
        _ => panic!("unknown algorithm"),
    }
}

fn for_each_vector(mut f: impl FnMut(&Vector)) -> usize {
    let mut count = 0;
    for line in VECTORS.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let mut it = line.split_whitespace();
        let alg = it.next().unwrap();
        let _tc = it.next().unwrap();
        let msg = it.next().unwrap();
        let md = it.next().unwrap();
        assert!(it.next().is_none());
        let mut v = Vector {
            alg: alg_name(alg),
            msg: [0u8; 4096],
            msg_len: 0,
            md: [0u8; 4096],
            md_len: 0,
        };
        v.msg_len = unhex(msg, &mut v.msg);
        v.md_len = unhex(md, &mut v.md);
        f(&v);
        count += 1;
    }
    count
}

fn one_shot(v: &Vector, out: &mut [u8; 4096]) {
    let msg = &v.msg[..v.msg_len];
    match v.alg {
        "SHA3-256" => out[..32].copy_from_slice(&sha3_256(msg)),
        "SHA3-512" => out[..64].copy_from_slice(&sha3_512(msg)),
        "SHAKE-128" => shake128(msg, &mut out[..v.md_len]),
        "SHAKE-256" => shake256(msg, &mut out[..v.md_len]),
        _ => unreachable!(),
    }
}

#[test]
fn acvp_vectors_cover_every_algorithm() {
    let mut counts = [0usize; 4];
    let total = for_each_vector(|v| match v.alg {
        "SHA3-256" => counts[0] += 1,
        "SHA3-512" => counts[1] += 1,
        "SHAKE-128" => counts[2] += 1,
        "SHAKE-256" => counts[3] += 1,
        _ => unreachable!(),
    });
    assert!(total > 0);
    for c in counts {
        assert!(c >= 7, "too few vectors for an algorithm: {c}");
    }
}

#[test]
fn acvp_one_shot() {
    let n = for_each_vector(|v| {
        let mut out = [0u8; 4096];
        one_shot(v, &mut out);
        assert_eq!(&out[..v.md_len], &v.md[..v.md_len], "{}", v.alg);
    });
    assert!(n > 0);
}

#[test]
fn acvp_streaming_chunks() {
    let n = for_each_vector(|v| {
        let rate = match v.alg {
            "SHA3-256" | "SHAKE-256" => 136,
            "SHA3-512" => 72,
            _ => 168,
        };
        let msg = &v.msg[..v.msg_len];
        for chunk in [1usize, 7, rate - 1, rate, rate + 1, 4096] {
            let mut out = [0u8; 4096];
            match v.alg {
                "SHA3-256" => {
                    let mut h = Sha3_256::new();
                    for c in msg.chunks(chunk) {
                        h.update(c);
                    }
                    out[..32].copy_from_slice(&h.finalize());
                }
                "SHA3-512" => {
                    let mut h = Sha3_512::new();
                    for c in msg.chunks(chunk) {
                        h.update(c);
                    }
                    out[..64].copy_from_slice(&h.finalize());
                }
                "SHAKE-128" => {
                    let mut h = Shake128::new();
                    for c in msg.chunks(chunk) {
                        h.update(c);
                    }
                    let mut x = h.finalize_xof();
                    x.squeeze(&mut out[..v.md_len]);
                }
                _ => {
                    let mut h = Shake256::new();
                    for c in msg.chunks(chunk) {
                        h.update(c);
                    }
                    let mut x = h.finalize_xof();
                    x.squeeze(&mut out[..v.md_len]);
                }
            }
            assert_eq!(
                &out[..v.md_len],
                &v.md[..v.md_len],
                "{} chunk {}",
                v.alg,
                chunk
            );
        }
    });
    assert!(n > 0);
}

#[test]
fn shake_incremental_squeeze_matches_one_shot() {
    let msg = b"incremental squeeze test message for SHAKE";
    let mut want128 = [0u8; 1000];
    shake128(msg, &mut want128);
    let mut want256 = [0u8; 1000];
    shake256(msg, &mut want256);

    for chunk in [1usize, 3, 167, 168, 169, 500] {
        let mut h = Shake128::new();
        h.update(msg);
        let mut x = h.finalize_xof();
        let mut got = [0u8; 1000];
        let mut off = 0;
        while off < got.len() {
            let n = chunk.min(got.len() - off);
            x.squeeze(&mut got[off..off + n]);
            off += n;
        }
        assert_eq!(got, want128, "shake128 chunk {chunk}");

        let mut h = Shake256::new();
        h.update(msg);
        let mut x = h.finalize_xof();
        let mut got = [0u8; 1000];
        let mut off = 0;
        while off < got.len() {
            let n = chunk.min(got.len() - off);
            x.squeeze(&mut got[off..off + n]);
            off += n;
        }
        assert_eq!(got, want256, "shake256 chunk {chunk}");
    }

    // squeeze_block: whole 168-byte rate blocks.
    let mut h = Shake128::new();
    h.update(msg);
    let mut x = h.finalize_xof();
    let mut blk = [0u8; 168];
    for i in 0..5 {
        x.squeeze_block(&mut blk);
        assert_eq!(&blk[..], &want128[i * 168..(i + 1) * 168], "block {i}");
    }
}

#[test]
fn fips202_sanity_values() {
    let d = sha3_256(b"");
    assert_eq!(
        d,
        [
            0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66, 0x51, 0xc1, 0x47, 0x56, 0xa0, 0x61,
            0xd6, 0x62, 0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa, 0x82, 0xd8, 0x0a, 0x4b,
            0x80, 0xf8, 0x43, 0x4a
        ]
    );
    let mut s = [0u8; 32];
    shake128(b"", &mut s);
    assert_eq!(
        s,
        [
            0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d, 0x61, 0x60, 0x45, 0x50, 0x76, 0x05,
            0x85, 0x3e, 0xd7, 0x3b, 0x80, 0x93, 0xf6, 0xef, 0xbc, 0x88, 0xeb, 0x1a, 0x6e, 0xac,
            0xfa, 0x66, 0xef, 0x26
        ]
    );
    // Zero-length output is allowed.
    shake256(b"abc", &mut []);
}

#[test]
fn keccak_f1600_zero_state_vector() {
    // First lane of Keccak-f[1600] applied once to the all-zero state
    // (well-known intermediate value: F1258F7940E1DDE7 ...).
    let mut st = [0u64; 25];
    keccak_f1600(&mut st);
    assert_eq!(st[0], 0xF1258F7940E1DDE7);
    assert_eq!(st[1], 0x84D5CCF933C0478A);
}

#[test]
fn zeroize_clears_everything() {
    let mut st = [0x0123_4567_89ab_cdefu64; 25];
    zeroize_keccak_state(&mut st);
    assert_eq!(st, [0u64; 25]);

    let mut h = Shake128::new();
    h.update(&[0xa5u8; 300]);
    assert!(h.inner.buf_len > 0);
    h.inner.zeroize();
    assert_eq!(h.inner.state, [0u64; 25]);
    assert_eq!(h.inner.buf, [0u8; 168]);
    assert_eq!(h.inner.buf_len, 0);

    // finalize scrubs the absorbing state.
    let mut h = Sha3_256::new();
    h.update(b"secret");
    let _ = h.finalize();
    assert_eq!(h.inner.state, [0u64; 25]);
    assert_eq!(h.inner.buf, [0u8; 168]);

    let mut h = Shake256::new();
    h.update(b"secret");
    let mut x = h.finalize_xof();
    let mut o = [0u8; 10];
    x.squeeze(&mut o);
    x.zeroize();
    assert_eq!(x.inner.state, [0u64; 25]);
    assert_eq!(x.inner.buf, [0u8; 168]);
    assert_eq!(h.inner.state, [0u64; 25]);
}
