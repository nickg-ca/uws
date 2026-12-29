//! Verus-verified AEAD primitives for TLS 1.3 (RFC 8446):
//! * `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`, RFC 8439)
//! * `TLS_AES_128_GCM_SHA256` (`0x1301`, FIPS 197 + NIST SP 800-38D)
//! * Constant-time 16-byte tag verification and RFC 8446 §5.3 per-record nonce XOR.

use vstd::prelude::*;

use crate::sha256::u32_add;

verus! {

pub const TLS_AES_128_GCM_SHA256: u16 = 0x1301;
pub const TLS_CHACHA20_POLY1305_SHA256: u16 = 0x1303;

pub open spec fn spec_rotl32(x: u32, n: u32) -> u32 {
    (x << n) | (x >> ((32 - (n as int)) as u32))
}

pub open spec fn spec_u32_add(a: u32, b: u32) -> u32 {
    (((a as int) + (b as int)) % 0x1_0000_0000) as u32
}

pub open spec fn spec_u32_wrapping_add(a: u32, b: int) -> u32 {
    (((a as int) + b) % 0x1_0000_0000) as u32
}

pub open spec fn spec_read_u32_le(b: Seq<u8>, off: int) -> u32 {
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub open spec fn spec_u32_le_byte(v: u32, idx: int) -> u8 {
    if idx == 0 {
        (v & 0xffu32) as u8
    } else if idx == 1 {
        ((v >> 8u32) & 0xffu32) as u8
    } else if idx == 2 {
        ((v >> 16u32) & 0xffu32) as u8
    } else {
        ((v >> 24u32) & 0xffu32) as u8
    }
}

pub open spec fn spec_read_u64_be(b: Seq<u8>, off: int) -> u64 {
    ((b[off] as u64) << 56u64)
        | ((b[off + 1] as u64) << 48u64)
        | ((b[off + 2] as u64) << 40u64)
        | ((b[off + 3] as u64) << 32u64)
        | ((b[off + 4] as u64) << 24u64)
        | ((b[off + 5] as u64) << 16u64)
        | ((b[off + 6] as u64) << 8u64)
        | (b[off + 7] as u64)
}

pub open spec fn spec_u64_be_byte(v: u64, idx: int) -> u8 {
    if idx == 0 {
        ((v >> 56u64) & 0xffu64) as u8
    } else if idx == 1 {
        ((v >> 48u64) & 0xffu64) as u8
    } else if idx == 2 {
        ((v >> 40u64) & 0xffu64) as u8
    } else if idx == 3 {
        ((v >> 32u64) & 0xffu64) as u8
    } else if idx == 4 {
        ((v >> 24u64) & 0xffu64) as u8
    } else if idx == 5 {
        ((v >> 16u64) & 0xffu64) as u8
    } else if idx == 6 {
        ((v >> 8u64) & 0xffu64) as u8
    } else {
        (v & 0xffu64) as u8
    }
}

#[inline]
pub fn rotl32(x: u32, n: u32) -> (r: u32)
    requires
        1 <= n <= 31,
    ensures
        r == spec_rotl32(x, n),
{
    (x << n) | (x >> (32 - n))
}

#[inline]
pub fn read_u32_le(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        r == spec_read_u32_le(b@, off as int),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

#[inline]
pub fn write_u32_le(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == spec_u32_le_byte(v, 0),
        final(b)@[(off + 1) as int] == spec_u32_le_byte(v, 1),
        final(b)@[(off + 2) as int] == spec_u32_le_byte(v, 2),
        final(b)@[(off + 3) as int] == spec_u32_le_byte(v, 3),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 4)
                ==> final(b)@[k] == old(b)@[k],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

#[inline]
pub fn read_u64_be(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b@.len(),
    ensures
        r == spec_read_u64_be(b@, off as int),
{
    ((b[off] as u64) << 56)
        | ((b[off + 1] as u64) << 48)
        | ((b[off + 2] as u64) << 40)
        | ((b[off + 3] as u64) << 32)
        | ((b[off + 4] as u64) << 24)
        | ((b[off + 5] as u64) << 16)
        | ((b[off + 6] as u64) << 8)
        | (b[off + 7] as u64)
}

#[inline]
pub fn write_u64_be(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == spec_u64_be_byte(v, 0),
        final(b)@[(off + 1) as int] == spec_u64_be_byte(v, 1),
        final(b)@[(off + 2) as int] == spec_u64_be_byte(v, 2),
        final(b)@[(off + 3) as int] == spec_u64_be_byte(v, 3),
        final(b)@[(off + 4) as int] == spec_u64_be_byte(v, 4),
        final(b)@[(off + 5) as int] == spec_u64_be_byte(v, 5),
        final(b)@[(off + 6) as int] == spec_u64_be_byte(v, 6),
        final(b)@[(off + 7) as int] == spec_u64_be_byte(v, 7),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 8)
                ==> final(b)@[k] == old(b)@[k],
{
    b[off] = ((v >> 56) & 0xff) as u8;
    b[off + 1] = ((v >> 48) & 0xff) as u8;
    b[off + 2] = ((v >> 40) & 0xff) as u8;
    b[off + 3] = ((v >> 32) & 0xff) as u8;
    b[off + 4] = ((v >> 24) & 0xff) as u8;
    b[off + 5] = ((v >> 16) & 0xff) as u8;
    b[off + 6] = ((v >> 8) & 0xff) as u8;
    b[off + 7] = (v & 0xff) as u8;
}

pub use crate::primitives::{
    ct_barrier_u8, ct_barrier_u64, ct_release_bool, ct_release_slice, ct_release_usize,
    observe_zeroized_12, observe_zeroized_16, observe_zeroized_32, observe_zeroized_64,
    observe_zeroized_slice,
};

/// DCE-resistant constant-time byte-slice zeroization.
pub fn zeroize_slice(buf: &mut [u8])
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < final(buf)@.len() ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_slice(buf);
}

/// DCE-resistant constant-time 12-byte IV zeroization.
#[inline]
pub fn zeroize_12(buf: &mut [u8; 12])
    ensures
        forall|k: int| 0 <= k < 12 ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_12(buf);
}

/// DCE-resistant constant-time 16-byte key/tag zeroization.
#[inline]
pub fn zeroize_16(buf: &mut [u8; 16])
    ensures
        forall|k: int| 0 <= k < 16 ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_16(buf);
}

/// DCE-resistant constant-time 32-byte secret zeroization.
#[inline]
/// @ct_contract(id = AeadZeroize32, nonvol = param)
pub fn zeroize_32(buf: &mut [u8; 32])
    ensures
        forall|k: int| 0 <= k < 32 ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_32(buf);
}

/// DCE-resistant constant-time 64-byte block zeroization.
/// @ct_contract(m3, layer = L0, nonvol = param, m2_secret(buf))
#[inline(never)]
pub fn zeroize_64(buf: &mut [u8; 64])
    ensures
        forall|k: int| 0 <= k < 64 ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_64(buf);
}

proof fn lemma_u8_or_xor_zero(d: u8, ai: u8, bi: u8)
    ensures
        ((d | (ai ^ bi)) == 0u8) <==> (d == 0u8 && ai == bi),
{
    assert(((d | (ai ^ bi)) == 0u8) <==> (d == 0u8 && ai == bi)) by (bit_vector);
}

proof fn lemma_u8_or_zero(d: u8, ai: u8)
    ensures
        ((d | ai) == 0u8) <==> (d == 0u8 && ai == 0u8),
{
    assert(((d | ai) == 0u8) <==> (d == 0u8 && ai == 0u8)) by (bit_vector);
}

/// Constant-time 16-byte authentication tag equality check.
#[inline(never)]
pub fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> (eq: bool)
    ensures
        eq <==> (a@ == b@),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases 16 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        proof {
            lemma_u8_or_xor_zero(prev, ai, bi);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u8(prev | (ai ^ bi));
        i += 1;
    }
    proof {
        if diff == 0u8 {
            assert(a@ =~= b@);
        }
    }
    diff == 0
}

/// Constant-time 32-byte verify_data equality check.
#[inline(never)]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> (eq: bool)
    ensures
        eq <==> (a@ == b@),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases 32 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        proof {
            lemma_u8_or_xor_zero(prev, ai, bi);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u8(prev | (ai ^ bi));
        i += 1;
    }
    proof {
        if diff == 0u8 {
            assert(a@ =~= b@);
        }
    }
    diff == 0
}

/// Constant-time 32-byte all-zero check (used for RFC 8446 §7.4.2 X25519 shared-secret validation).
#[inline(never)]
pub fn ct_is_zero_32(a: &[u8; 32]) -> (zero: bool)
    ensures
        zero <==> (forall|k: int| 0 <= k < 32 ==> a@[k] == 0u8),
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            (acc == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == 0u8),
        decreases 32 - i,
    {
        let prev = acc;
        let ai = a[i];
        proof {
            lemma_u8_or_zero(prev, ai);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        acc = ct_barrier_u8(prev | ai);
        i += 1;
    }
    acc == 0
}

/// Branchless constant-time byte selector: returns `a` when `choice == 0` and `b` when `choice == 1`.
#[inline]
pub fn ct_select_u8(a: u8, b: u8, choice: u8) -> (out: u8)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out == a,
        choice == 1 ==> out == b,
        out == a || out == b,
{
    // CT: prevent branch on secret mask/selection.
    let mask: u8 = ct_barrier_u8(0xffu8 * choice);
    let out: u8 = a ^ (mask & (a ^ b));
    assert((choice == 0u8 ==> out == a) && (choice == 1u8 ==> out == b)) by (bit_vector)
        requires
            mask == mul(0xffu8, choice),
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

/// Branchless constant-time 64-bit selector: returns `a` when `choice == 0` and `b` when `choice == 1`.
#[inline]
pub fn ct_select_u64(a: u64, b: u64, choice: u64) -> (out: u64)
    requires
        choice <= 1,
    ensures
        choice == 0 ==> out == a,
        choice == 1 ==> out == b,
        out == a || out == b,
{
    // CT: prevent branch on secret mask/selection.
    let mask: u64 = ct_barrier_u64(0xffff_ffff_ffff_ffffu64 * choice);
    let out: u64 = a ^ (mask & (a ^ b));
    assert((choice == 0u64 ==> out == a) && (choice == 1u64 ==> out == b)) by (bit_vector)
        requires
            mask == mul(0xffff_ffff_ffff_ffffu64, choice),
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

/// RFC 8446 §5.3 per-record nonce construction spec: `iv XOR pad64_be(seq)`.
pub open spec fn spec_tls13_record_nonce(iv: Seq<u8>, seq: u64) -> Seq<u8> {
    Seq::new(
        12,
        |k: int|
            if k < 4 {
                iv[k]
            } else {
                iv[k] ^ spec_u64_be_byte(seq, k - 4)
            },
    )
}

/// Injectivity of RFC 8446 §5.3 per-record nonces under a fixed 12-byte IV:
/// distinct 64-bit sequence numbers always produce distinct nonces.
pub proof fn lemma_tls13_record_nonce_injective(iv: Seq<u8>, seq1: u64, seq2: u64)
    requires
        iv.len() == 12,
        seq1 != seq2,
    ensures
        spec_tls13_record_nonce(iv, seq1) != spec_tls13_record_nonce(iv, seq2),
{
    if spec_tls13_record_nonce(iv, seq1) == spec_tls13_record_nonce(iv, seq2) {
        let n1 = spec_tls13_record_nonce(iv, seq1);
        let n2 = spec_tls13_record_nonce(iv, seq2);
        let b0 = spec_u64_be_byte(seq1, 0);
        let b1 = spec_u64_be_byte(seq1, 1);
        let b2 = spec_u64_be_byte(seq1, 2);
        let b3 = spec_u64_be_byte(seq1, 3);
        let b4 = spec_u64_be_byte(seq1, 4);
        let b5 = spec_u64_be_byte(seq1, 5);
        let b6 = spec_u64_be_byte(seq1, 6);
        let b7 = spec_u64_be_byte(seq1, 7);
        let c0 = spec_u64_be_byte(seq2, 0);
        let c1 = spec_u64_be_byte(seq2, 1);
        let c2 = spec_u64_be_byte(seq2, 2);
        let c3 = spec_u64_be_byte(seq2, 3);
        let c4 = spec_u64_be_byte(seq2, 4);
        let c5 = spec_u64_be_byte(seq2, 5);
        let c6 = spec_u64_be_byte(seq2, 6);
        let c7 = spec_u64_be_byte(seq2, 7);
        let iv4 = iv[4];
        let iv5 = iv[5];
        let iv6 = iv[6];
        let iv7 = iv[7];
        let iv8 = iv[8];
        let iv9 = iv[9];
        let iv10 = iv[10];
        let iv11 = iv[11];
        assert(n1[4] == n2[4] && n1[5] == n2[5] && n1[6] == n2[6] && n1[7] == n2[7]);
        assert(n1[8] == n2[8] && n1[9] == n2[9] && n1[10] == n2[10] && n1[11] == n2[11]);
        assert((b0 == c0) && (b1 == c1) && (b2 == c2) && (b3 == c3)
            && (b4 == c4) && (b5 == c5) && (b6 == c6) && (b7 == c7)) by (bit_vector)
            requires
                (iv4 ^ b0) == (iv4 ^ c0),
                (iv5 ^ b1) == (iv5 ^ c1),
                (iv6 ^ b2) == (iv6 ^ c2),
                (iv7 ^ b3) == (iv7 ^ c3),
                (iv8 ^ b4) == (iv8 ^ c4),
                (iv9 ^ b5) == (iv9 ^ c5),
                (iv10 ^ b6) == (iv10 ^ c6),
                (iv11 ^ b7) == (iv11 ^ c7),
        ;
        assert(seq1 == seq2) by (bit_vector)
            requires
                ((seq1 >> 56u64) & 0xffu64) as u8 == ((seq2 >> 56u64) & 0xffu64) as u8,
                ((seq1 >> 48u64) & 0xffu64) as u8 == ((seq2 >> 48u64) & 0xffu64) as u8,
                ((seq1 >> 40u64) & 0xffu64) as u8 == ((seq2 >> 40u64) & 0xffu64) as u8,
                ((seq1 >> 32u64) & 0xffu64) as u8 == ((seq2 >> 32u64) & 0xffu64) as u8,
                ((seq1 >> 24u64) & 0xffu64) as u8 == ((seq2 >> 24u64) & 0xffu64) as u8,
                ((seq1 >> 16u64) & 0xffu64) as u8 == ((seq2 >> 16u64) & 0xffu64) as u8,
                ((seq1 >> 8u64) & 0xffu64) as u8 == ((seq2 >> 8u64) & 0xffu64) as u8,
                (seq1 & 0xffu64) as u8 == (seq2 & 0xffu64) as u8,
        ;
    }
}

/// RFC 8446 §5.3 per-record nonce construction: `iv XOR pad64_be(seq)`.
pub fn tls13_record_nonce(iv: &[u8; 12], seq: u64) -> (nonce: [u8; 12])
    ensures
        nonce@ == spec_tls13_record_nonce(iv@, seq),
{
    let mut nonce = *iv;
    nonce[4] = nonce[4] ^ (((seq >> 56) & 0xff) as u8);
    nonce[5] = nonce[5] ^ (((seq >> 48) & 0xff) as u8);
    nonce[6] = nonce[6] ^ (((seq >> 40) & 0xff) as u8);
    nonce[7] = nonce[7] ^ (((seq >> 32) & 0xff) as u8);
    nonce[8] = nonce[8] ^ (((seq >> 24) & 0xff) as u8);
    nonce[9] = nonce[9] ^ (((seq >> 16) & 0xff) as u8);
    nonce[10] = nonce[10] ^ (((seq >> 8) & 0xff) as u8);
    nonce[11] = nonce[11] ^ ((seq & 0xff) as u8);
    proof {
        assert(nonce@ =~= spec_tls13_record_nonce(iv@, seq));
    }
    nonce
}


} // verus!

pub mod aes128_gcm;
pub mod chacha20_poly1305;

pub use aes128_gcm::*;
pub use chacha20_poly1305::*;
