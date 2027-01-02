//! AES-128-GCM (FIPS 197 + NIST SP 800-38D) AEAD implementation and Verus proofs.

#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg(verus_only)]
use super::chacha20_poly1305::lemma_u8_xor_self_cancel;
use super::*;

verus! {

// ---------------------------------------------------------------------------
// 2. AES-128-GCM (FIPS 197 + NIST SP 800-38D, TLS_AES_128_GCM_SHA256 = 0x1301)
// ---------------------------------------------------------------------------

pub use crate::primitives::observe_zeroized_176;
use crate::primitives::{SIMD_CAP_AESNI_PCLMUL, tls_simd_caps};
use crate::simd_aead::{
    aes128_ctr_ghash_stitched_aesni, aes128_ctr_xor_aesni, aes128_expand_key_aesni,
    ghash_update_padded_pclmul,
};

#[inline(always)]
fn has_aes_gcm_vex() -> bool {
    (tls_simd_caps() & SIMD_CAP_AESNI_PCLMUL) != 0
}

proof fn lemma_zero_xor_u8(x: u8)
    ensures
        (0u8 ^ x) == x,
{
    assert((0u8 ^ x) == x) by (bit_vector);
}

proof fn lemma_u64_be_byte_zero()
    ensures
        forall|k: int| 0 <= k < 8 ==> spec_u64_be_byte(0u64, k) == 0u8,
{
    assert(
        ((0u64 >> 56u64) & 0xffu64) == 0u64
        && ((0u64 >> 48u64) & 0xffu64) == 0u64
        && ((0u64 >> 40u64) & 0xffu64) == 0u64
        && ((0u64 >> 32u64) & 0xffu64) == 0u64
        && ((0u64 >> 24u64) & 0xffu64) == 0u64
        && ((0u64 >> 16u64) & 0xffu64) == 0u64
        && ((0u64 >> 8u64) & 0xffu64) == 0u64
        && (0u64 & 0xffu64) == 0u64
    ) by (bit_vector);
}

proof fn lemma_aes128_rounds_from_len(s: Seq<u8>, rk: Seq<u8>, round: nat)
    requires
        s.len() == 16,
    ensures
        spec_aes128_rounds_from(s, rk, round).len() == 16,
    decreases 11 - round,
{
    if round <= 10 {
        let next = spec_aes128_round(s, rk, round);
        assert(next.len() == 16) by {
            reveal(spec_aes128_round);
        };
        lemma_aes128_rounds_from_len(next, rk, round + 1);
    }
}

proof fn lemma_aes128_encrypt_block_len(rk: Seq<u8>, block: Seq<u8>)
    ensures
        spec_aes128_encrypt_block(rk, block).len() == 16,
{
    let init = Seq::new(16, |i: int| block[i] ^ rk[i]);
    lemma_aes128_rounds_from_len(init, rk, 1);
}

proof fn lemma_read_u64_be_write_u64_be(v0: u64, v1: u64)
    ensures
        ({
            let b = Seq::new(16, |k: int|
                if k < 8 { spec_u64_be_byte(v0, k) } else { spec_u64_be_byte(v1, k - 8) });
            spec_read_u64_be(b, 0) == v0 && spec_read_u64_be(b, 8) == v1
        }),
{
    let b = Seq::new(16, |k: int|
        if k < 8 { spec_u64_be_byte(v0, k) } else { spec_u64_be_byte(v1, k - 8) });
    assert(
        ((((((v0 >> 56u64) & 0xffu64) as u8) as u64) << 56u64)
        | (((((v0 >> 48u64) & 0xffu64) as u8) as u64) << 48u64)
        | (((((v0 >> 40u64) & 0xffu64) as u8) as u64) << 40u64)
        | (((((v0 >> 32u64) & 0xffu64) as u8) as u64) << 32u64)
        | (((((v0 >> 24u64) & 0xffu64) as u8) as u64) << 24u64)
        | (((((v0 >> 16u64) & 0xffu64) as u8) as u64) << 16u64)
        | (((((v0 >> 8u64) & 0xffu64) as u8) as u64) << 8u64)
        | (((v0 & 0xffu64) as u8) as u64)) == v0
    ) by (bit_vector);
    assert(
        ((((((v1 >> 56u64) & 0xffu64) as u8) as u64) << 56u64)
        | (((((v1 >> 48u64) & 0xffu64) as u8) as u64) << 48u64)
        | (((((v1 >> 40u64) & 0xffu64) as u8) as u64) << 40u64)
        | (((((v1 >> 32u64) & 0xffu64) as u8) as u64) << 32u64)
        | (((((v1 >> 24u64) & 0xffu64) as u8) as u64) << 24u64)
        | (((((v1 >> 16u64) & 0xffu64) as u8) as u64) << 16u64)
        | (((((v1 >> 8u64) & 0xffu64) as u8) as u64) << 8u64)
        | (((v1 & 0xffu64) as u8) as u64)) == v1
    ) by (bit_vector);
    assert(spec_read_u64_be(b, 0) == v0);
    assert(spec_read_u64_be(b, 8) == v1);
}

#[inline]
pub fn zeroize_176(buf: &mut [u8; 176])
    ensures
        forall|k: int| 0 <= k < 176 ==> final(buf)@[k] == 0u8,
{
    observe_zeroized_176(buf);
}

pub open spec fn spec_rotl8(x: u8, n: u8) -> u8 {
    (x << n) | (x >> ((8 - (n as int)) as u8))
}

pub open spec fn spec_gf256_xtime(x: u8) -> u8 {
    if (x & 0x80u8) != 0u8 {
        (x << 1u8) ^ 0x1bu8
    } else {
        x << 1u8
    }
}

pub open spec fn spec_gf256_mul_steps(cur_a: u8, cur_b: u8, rem: nat) -> u8
    decreases rem,
{
    if rem == 0 {
        0u8
    } else {
        let term: u8 = if (cur_b & 1u8) != 0u8 { cur_a } else { 0u8 };
        term ^ spec_gf256_mul_steps(spec_gf256_xtime(cur_a), cur_b >> 1u8, (rem - 1) as nat)
    }
}

/// Mathematical polynomial multiplication in `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)`.
pub open spec fn spec_gf256_mul(a: u8, b: u8) -> u8 {
    spec_gf256_mul_steps(a, b, 8)
}

pub open spec fn spec_gf256_inv(x: u8) -> u8 {
    let x2 = spec_gf256_mul(x, x);
    let x3 = spec_gf256_mul(x2, x);
    let x6 = spec_gf256_mul(x3, x3);
    let x12 = spec_gf256_mul(x6, x6);
    let x15 = spec_gf256_mul(x12, x3);
    let x30 = spec_gf256_mul(x15, x15);
    let x60 = spec_gf256_mul(x30, x30);
    let x120 = spec_gf256_mul(x60, x60);
    let x126 = spec_gf256_mul(x120, x6);
    let x127 = spec_gf256_mul(x126, x);
    spec_gf256_mul(x127, x127)
}

pub open spec fn spec_aes_sbox_raw(x: u8) -> u8 {
    let s = spec_gf256_inv(x);
    s ^ spec_rotl8(s, 1u8) ^ spec_rotl8(s, 2u8) ^ spec_rotl8(s, 3u8) ^ spec_rotl8(s, 4u8) ^ 0x63u8
}

#[verifier::opaque]
pub open spec fn spec_aes_sbox(x: u8) -> u8 {
    spec_aes_sbox_raw(x)
}

/// Canonical 256-entry NIST FIPS 197 Figure 7 S-Box lookup entry.
pub open spec fn spec_fips197_sbox_entry(x: u8) -> u8 {
    match x {
        0x00 => 0x63, 0x01 => 0x7c, 0x02 => 0x77, 0x03 => 0x7b, 0x04 => 0xf2, 0x05 => 0x6b, 0x06 => 0x6f, 0x07 => 0xc5, 0x08 => 0x30, 0x09 => 0x01, 0x0a => 0x67, 0x0b => 0x2b, 0x0c => 0xfe, 0x0d => 0xd7, 0x0e => 0xab, 0x0f => 0x76,
        0x10 => 0xca, 0x11 => 0x82, 0x12 => 0xc9, 0x13 => 0x7d, 0x14 => 0xfa, 0x15 => 0x59, 0x16 => 0x47, 0x17 => 0xf0, 0x18 => 0xad, 0x19 => 0xd4, 0x1a => 0xa2, 0x1b => 0xaf, 0x1c => 0x9c, 0x1d => 0xa4, 0x1e => 0x72, 0x1f => 0xc0,
        0x20 => 0xb7, 0x21 => 0xfd, 0x22 => 0x93, 0x23 => 0x26, 0x24 => 0x36, 0x25 => 0x3f, 0x26 => 0xf7, 0x27 => 0xcc, 0x28 => 0x34, 0x29 => 0xa5, 0x2a => 0xe5, 0x2b => 0xf1, 0x2c => 0x71, 0x2d => 0xd8, 0x2e => 0x31, 0x2f => 0x15,
        0x30 => 0x04, 0x31 => 0xc7, 0x32 => 0x23, 0x33 => 0xc3, 0x34 => 0x18, 0x35 => 0x96, 0x36 => 0x05, 0x37 => 0x9a, 0x38 => 0x07, 0x39 => 0x12, 0x3a => 0x80, 0x3b => 0xe2, 0x3c => 0xeb, 0x3d => 0x27, 0x3e => 0xb2, 0x3f => 0x75,
        0x40 => 0x09, 0x41 => 0x83, 0x42 => 0x2c, 0x43 => 0x1a, 0x44 => 0x1b, 0x45 => 0x6e, 0x46 => 0x5a, 0x47 => 0xa0, 0x48 => 0x52, 0x49 => 0x3b, 0x4a => 0xd6, 0x4b => 0xb3, 0x4c => 0x29, 0x4d => 0xe3, 0x4e => 0x2f, 0x4f => 0x84,
        0x50 => 0x53, 0x51 => 0xd1, 0x52 => 0x00, 0x53 => 0xed, 0x54 => 0x20, 0x55 => 0xfc, 0x56 => 0xb1, 0x57 => 0x5b, 0x58 => 0x6a, 0x59 => 0xcb, 0x5a => 0xbe, 0x5b => 0x39, 0x5c => 0x4a, 0x5d => 0x4c, 0x5e => 0x58, 0x5f => 0xcf,
        0x60 => 0xd0, 0x61 => 0xef, 0x62 => 0xaa, 0x63 => 0xfb, 0x64 => 0x43, 0x65 => 0x4d, 0x66 => 0x33, 0x67 => 0x85, 0x68 => 0x45, 0x69 => 0xf9, 0x6a => 0x02, 0x6b => 0x7f, 0x6c => 0x50, 0x6d => 0x3c, 0x6e => 0x9f, 0x6f => 0xa8,
        0x70 => 0x51, 0x71 => 0xa3, 0x72 => 0x40, 0x73 => 0x8f, 0x74 => 0x92, 0x75 => 0x9d, 0x76 => 0x38, 0x77 => 0xf5, 0x78 => 0xbc, 0x79 => 0xb6, 0x7a => 0xda, 0x7b => 0x21, 0x7c => 0x10, 0x7d => 0xff, 0x7e => 0xf3, 0x7f => 0xd2,
        0x80 => 0xcd, 0x81 => 0x0c, 0x82 => 0x13, 0x83 => 0xec, 0x84 => 0x5f, 0x85 => 0x97, 0x86 => 0x44, 0x87 => 0x17, 0x88 => 0xc4, 0x89 => 0xa7, 0x8a => 0x7e, 0x8b => 0x3d, 0x8c => 0x64, 0x8d => 0x5d, 0x8e => 0x19, 0x8f => 0x73,
        0x90 => 0x60, 0x91 => 0x81, 0x92 => 0x4f, 0x93 => 0xdc, 0x94 => 0x22, 0x95 => 0x2a, 0x96 => 0x90, 0x97 => 0x88, 0x98 => 0x46, 0x99 => 0xee, 0x9a => 0xb8, 0x9b => 0x14, 0x9c => 0xde, 0x9d => 0x5e, 0x9e => 0x0b, 0x9f => 0xdb,
        0xa0 => 0xe0, 0xa1 => 0x32, 0xa2 => 0x3a, 0xa3 => 0x0a, 0xa4 => 0x49, 0xa5 => 0x06, 0xa6 => 0x24, 0xa7 => 0x5c, 0xa8 => 0xc2, 0xa9 => 0xd3, 0xaa => 0xac, 0xab => 0x62, 0xac => 0x91, 0xad => 0x95, 0xae => 0xe4, 0xaf => 0x79,
        0xb0 => 0xe7, 0xb1 => 0xc8, 0xb2 => 0x37, 0xb3 => 0x6d, 0xb4 => 0x8d, 0xb5 => 0xd5, 0xb6 => 0x4e, 0xb7 => 0xa9, 0xb8 => 0x6c, 0xb9 => 0x56, 0xba => 0xf4, 0xbb => 0xea, 0xbc => 0x65, 0xbd => 0x7a, 0xbe => 0xae, 0xbf => 0x08,
        0xc0 => 0xba, 0xc1 => 0x78, 0xc2 => 0x25, 0xc3 => 0x2e, 0xc4 => 0x1c, 0xc5 => 0xa6, 0xc6 => 0xb4, 0xc7 => 0xc6, 0xc8 => 0xe8, 0xc9 => 0xdd, 0xca => 0x74, 0xcb => 0x1f, 0xcc => 0x4b, 0xcd => 0xbd, 0xce => 0x8b, 0xcf => 0x8a,
        0xd0 => 0x70, 0xd1 => 0x3e, 0xd2 => 0xb5, 0xd3 => 0x66, 0xd4 => 0x48, 0xd5 => 0x03, 0xd6 => 0xf6, 0xd7 => 0x0e, 0xd8 => 0x61, 0xd9 => 0x35, 0xda => 0x57, 0xdb => 0xb9, 0xdc => 0x86, 0xdd => 0xc1, 0xde => 0x1d, 0xdf => 0x9e,
        0xe0 => 0xe1, 0xe1 => 0xf8, 0xe2 => 0x98, 0xe3 => 0x11, 0xe4 => 0x69, 0xe5 => 0xd9, 0xe6 => 0x8e, 0xe7 => 0x94, 0xe8 => 0x9b, 0xe9 => 0x1e, 0xea => 0x87, 0xeb => 0xe9, 0xec => 0xce, 0xed => 0x55, 0xee => 0x28, 0xef => 0xdf,
        0xf0 => 0x8c, 0xf1 => 0xa1, 0xf2 => 0x89, 0xf3 => 0x0d, 0xf4 => 0xbf, 0xf5 => 0xe6, 0xf6 => 0x42, 0xf7 => 0x68, 0xf8 => 0x41, 0xf9 => 0x99, 0xfa => 0x2d, 0xfb => 0x0f, 0xfc => 0xb0, 0xfd => 0x54, 0xfe => 0xbb, _ => 0x16,
    }
}

/// Canonical 256-entry NIST FIPS 197 Figure 7 S-Box sequence.
pub open spec fn spec_fips197_sbox_table() -> Seq<u8> {
    Seq::new(256, |i: int| spec_fips197_sbox_entry(i as u8))
}

pub open spec fn spec_gf256_inv_ok_at(x: u8) -> bool {
    if x == 0u8 {
        spec_gf256_inv(x) == 0u8
    } else {
        spec_gf256_mul(x, spec_gf256_inv(x)) == 1u8
    }
}

pub open spec fn spec_all_u8_inv_ok_range(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        spec_gf256_inv_ok_at(lo as u8)
    } else {
        let mid: nat = (lo + hi) / 2;
        spec_all_u8_inv_ok_range(lo, mid) && spec_all_u8_inv_ok_range(mid + 1, hi)
    }
}

proof fn lemma_inv_ok_range_extract(lo: nat, hi: nat, target: nat)
    requires
        lo <= target <= hi,
        hi <= 255,
        spec_all_u8_inv_ok_range(lo, hi),
    ensures
        spec_gf256_inv_ok_at(target as u8),
    decreases hi - lo,
{
    if lo < hi {
        let mid: nat = (lo + hi) / 2;
        if target <= mid {
            lemma_inv_ok_range_extract(lo, mid, target);
        } else {
            lemma_inv_ok_range_extract(mid + 1, hi, target);
        }
    }
}

/// Theorem: `spec_gf256_inv` computes the multiplicative inverse in `GF(2^8)` (`0 -> 0`,
/// and `x * inv(x) == 1` for all `x != 0`).
pub proof fn lemma_gf256_inv_correct(x: u8)
    ensures
        x == 0u8 ==> spec_gf256_inv(x) == 0u8,
        x != 0u8 ==> spec_gf256_mul(x, spec_gf256_inv(x)) == 1u8,
{
    assert(spec_all_u8_inv_ok_range(0, 255)) by (compute_only);
    lemma_inv_ok_range_extract(0, 255, x as nat);
    assert(((x as nat) as u8) == x);
}

pub open spec fn spec_sbox_matches_fips197_range(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        spec_aes_sbox_raw(lo as u8) == spec_fips197_sbox_entry(lo as u8)
    } else {
        let mid: nat = (lo + hi) / 2;
        spec_sbox_matches_fips197_range(lo, mid) && spec_sbox_matches_fips197_range(mid + 1, hi)
    }
}

proof fn lemma_sbox_matches_range_extract(lo: nat, hi: nat, target: nat)
    requires
        lo <= target <= hi,
        hi <= 255,
        spec_sbox_matches_fips197_range(lo, hi),
    ensures
        spec_aes_sbox_raw(target as u8) == spec_fips197_sbox_entry(target as u8),
    decreases hi - lo,
{
    if lo < hi {
        let mid: nat = (lo + hi) / 2;
        if target <= mid {
            lemma_sbox_matches_range_extract(lo, mid, target);
        } else {
            lemma_sbox_matches_range_extract(mid + 1, hi, target);
        }
    }
}

/// Theorem: The table-free constant-time algebraic S-Box `spec_aes_sbox(x)` is extensionally
/// identical to the 256-entry NIST FIPS 197 Figure 7 S-Box table for all `x: u8`.
pub proof fn lemma_aes_sbox_matches_fips197(x: u8)
    ensures
        spec_aes_sbox(x) == spec_fips197_sbox_entry(x),
        spec_aes_sbox(x) == spec_fips197_sbox_table()[x as int],
{
    assert(spec_sbox_matches_fips197_range(0, 255)) by (compute_only);
    lemma_sbox_matches_range_extract(0, 255, x as nat);
    assert(((x as nat) as u8) == x);
    reveal(spec_aes_sbox);
    assert(spec_fips197_sbox_table()[x as int] == spec_fips197_sbox_entry((x as int) as u8));
}

proof fn lemma_gf256_mul_steps_distrib_right(cur_a: u8, b: u8, c: u8, rem: nat)
    ensures
        spec_gf256_mul_steps(cur_a, b ^ c, rem)
            == (spec_gf256_mul_steps(cur_a, b, rem) ^ spec_gf256_mul_steps(cur_a, c, rem)),
    decreases rem,
{
    if rem == 0 {
        assert((0u8 ^ 0u8) == 0u8) by (bit_vector);
    } else {
        let next_a = spec_gf256_xtime(cur_a);
        assert(((b ^ c) >> 1u8) == ((b >> 1u8) ^ (c >> 1u8))) by (bit_vector);
        lemma_gf256_mul_steps_distrib_right(next_a, b >> 1u8, c >> 1u8, (rem - 1) as nat);
        let tb: u8 = if (b & 1u8) != 0u8 { cur_a } else { 0u8 };
        let tc: u8 = if (c & 1u8) != 0u8 { cur_a } else { 0u8 };
        let tbc: u8 = if ((b ^ c) & 1u8) != 0u8 { cur_a } else { 0u8 };
        let rb = spec_gf256_mul_steps(next_a, b >> 1u8, (rem - 1) as nat);
        let rc = spec_gf256_mul_steps(next_a, c >> 1u8, (rem - 1) as nat);
        assert(
            ((((b ^ c) & 1u8) != 0u8) <==> (((b & 1u8) != 0u8) != ((c & 1u8) != 0u8)))
            && ((cur_a ^ cur_a) == 0u8)
            && ((cur_a ^ 0u8) == cur_a)
            && ((0u8 ^ cur_a) == cur_a)
            && ((0u8 ^ 0u8) == 0u8)
        ) by (bit_vector);
        assert(tbc == (tb ^ tc));
        assert(((tb ^ tc) ^ (rb ^ rc)) == ((tb ^ rb) ^ (tc ^ rc))) by (bit_vector);
    }
}

/// Theorem: `GF(2^8)` multiplication distributes over `F_2` addition (`^`).
pub proof fn lemma_gf256_mul_distrib_right(a: u8, b: u8, c: u8)
    ensures
        spec_gf256_mul(a, b ^ c) == (spec_gf256_mul(a, b) ^ spec_gf256_mul(a, c)),
{
    lemma_gf256_mul_steps_distrib_right(a, b, c, 8);
}

#[inline]
pub fn rotl8(x: u8, n: u8) -> (r: u8)
    requires
        1 <= n <= 7,
    ensures
        r == spec_rotl8(x, n),
{
    (x << n) | (x >> (8 - n))
}

#[inline]
pub fn aes_xtime(x: u8) -> (out: u8)
    ensures
        out == spec_gf256_xtime(x),
{
    let hi: u8 = (x >> 7) & 1;
    assert(hi <= 1u8) by (bit_vector)
        requires
            hi == ((x >> 7u8) & 1u8),
    ;
    let mask = ct_select_u8(0u8, 0x1bu8, hi);
    let out = (x << 1) ^ mask;
    assert(
        ((((x >> 7u8) & 1u8) == 1u8) <==> ((x & 0x80u8) != 0u8))
        && ((((x >> 7u8) & 1u8) == 0u8) <==> ((x & 0x80u8) == 0u8))
        && (((x << 1u8) ^ 0u8) == (x << 1u8))
    ) by (bit_vector);
    out
}

/// Constant-time multiplication in `GF(2^8) = F_2[x] / (x^8 + x^4 + x^3 + x + 1)`.
#[inline]
pub fn gf256_mul(a: u8, b: u8) -> (res: u8)
    ensures
        res == spec_gf256_mul(a, b),
{
    let mut p: u8 = 0;
    let mut cur_a: u8 = a;
    let mut cur_b: u8 = b;
    let mut i: usize = 0;
    proof {
        let s0 = spec_gf256_mul_steps(a, b, 8);
        assert((0u8 ^ s0) == s0) by (bit_vector);
    }
    while i < 8
        invariant
            0 <= i <= 8,
            (p ^ spec_gf256_mul_steps(cur_a, cur_b, (8 - i) as nat)) == spec_gf256_mul(a, b),
        decreases 8 - i,
    {
        let bit: u8 = cur_b & 1;
        assert(bit <= 1u8) by (bit_vector)
            requires
                bit == (cur_b & 1u8),
        ;
        let term = ct_select_u8(0u8, cur_a, bit);
        let prev_p = p;
        let prev_a = cur_a;
        let prev_b = cur_b;
        p = prev_p ^ term;
        cur_a = aes_xtime(prev_a);
        cur_b = prev_b >> 1;
        proof {
            let rem_next = (8 - (i + 1)) as nat;
            let rest = spec_gf256_mul_steps(cur_a, cur_b, rem_next);
            assert((((prev_b & 1u8) == 1u8) <==> ((prev_b & 1u8) != 0u8))
                && (((prev_b & 1u8) == 0u8) <==> ((prev_b & 1u8) == 0u8))) by (bit_vector);
            assert(((prev_p ^ term) ^ rest) == (prev_p ^ (term ^ rest))) by (bit_vector);
        }
        i += 1;
    }
    proof {
        assert((p ^ 0u8) == p) by (bit_vector);
    }
    p
}

/// Constant-time multiplicative inversion `x^254` in `GF(2^8)` (with `0 -> 0`).
#[inline]
pub fn gf256_inv(x: u8) -> (inv: u8)
    ensures
        inv == spec_gf256_inv(x),
        x == 0u8 ==> inv == 0u8,
        x != 0u8 ==> spec_gf256_mul(x, inv) == 1u8,
{
    let x2 = gf256_mul(x, x);
    let x3 = gf256_mul(x2, x);
    let x6 = gf256_mul(x3, x3);
    let x12 = gf256_mul(x6, x6);
    let x15 = gf256_mul(x12, x3);
    let x30 = gf256_mul(x15, x15);
    let x60 = gf256_mul(x30, x30);
    let x120 = gf256_mul(x60, x60);
    let x126 = gf256_mul(x120, x6);
    let x127 = gf256_mul(x126, x);
    let inv = gf256_mul(x127, x127);
    proof {
        lemma_gf256_inv_correct(x);
    }
    inv
}

/// Constant-time, table-free FIPS 197 §5.1.1 AES S-Box (`GF(2^8)` inversion + affine transform).
/// Uses zero memory lookup tables and zero secret-dependent branches.
#[inline(never)]
pub fn aes_sbox_ct(x: u8) -> (out: u8)
    ensures
        out == spec_aes_sbox(x),
        out == spec_fips197_sbox_entry(x),
        out == spec_fips197_sbox_table()[x as int],
{
    let s = gf256_inv(x);
    let out = s ^ rotl8(s, 1) ^ rotl8(s, 2) ^ rotl8(s, 3) ^ rotl8(s, 4) ^ 0x63u8;
    proof {
        reveal(spec_aes_sbox);
        lemma_aes_sbox_matches_fips197(x);
    }
    out
}

pub open spec fn spec_aes128_rcon(idx: int) -> u8 {
    if idx == 0 {
        0x01
    } else if idx == 1 {
        0x02
    } else if idx == 2 {
        0x04
    } else if idx == 3 {
        0x08
    } else if idx == 4 {
        0x10
    } else if idx == 5 {
        0x20
    } else if idx == 6 {
        0x40
    } else if idx == 7 {
        0x80
    } else if idx == 8 {
        0x1b
    } else {
        0x36
    }
}

#[verifier::opaque]
pub open spec fn spec_aes128_expand_step(rk: Seq<u8>, word: nat) -> Seq<u8> {
    let w = word as int;
    let prev = (w - 1) * 4;
    let p0 = rk[prev];
    let p1 = rk[prev + 1];
    let p2 = rk[prev + 2];
    let p3 = rk[prev + 3];
    let (t0, t1, t2, t3) = if w % 4 == 0 {
        (
            spec_aes_sbox(p1) ^ spec_aes128_rcon((w / 4) - 1),
            spec_aes_sbox(p2),
            spec_aes_sbox(p3),
            spec_aes_sbox(p0),
        )
    } else {
        (p0, p1, p2, p3)
    };
    let base = w * 4;
    let back = (w - 4) * 4;
    rk.update(base, rk[back] ^ t0)
        .update(base + 1, rk[back + 1] ^ t1)
        .update(base + 2, rk[back + 2] ^ t2)
        .update(base + 3, rk[back + 3] ^ t3)
}

pub open spec fn spec_aes128_expand_from(rk: Seq<u8>, word: nat) -> Seq<u8>
    decreases 44 - word,
{
    if word >= 44 {
        rk
    } else {
        spec_aes128_expand_from(spec_aes128_expand_step(rk, word), word + 1)
    }
}

pub open spec fn spec_aes128_expand_key(key: Seq<u8>) -> Seq<u8> {
    let init = Seq::new(176, |i: int| if i < 16 { key[i] } else { 0u8 });
    spec_aes128_expand_from(init, 4)
}

#[inline(never)]
/// @ct_contract(id = AeadAes128ExpandKey, secret(key))
pub fn aes128_expand_key(key: &[u8; 16]) -> (rk: [u8; 176])
    ensures
        rk@ == spec_aes128_expand_key(key@),
{
    let rcon: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
    let mut rk = [0u8; 176];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i ==> rk@[k] == key@[k],
            forall|k: int| i <= k < 176 ==> rk@[k] == 0u8,
        decreases 16 - i,
    {
        rk[i] = key[i];
        i += 1;
    }
    let ghost init_rk = rk@;
    proof {
        assert(init_rk =~= Seq::new(176, |k: int| if k < 16 { key@[k] } else { 0u8 }));
    }

    let mut word: usize = 4;
    while word < 44
        invariant
            4 <= word <= 44,
            rk@.len() == 176,
            rcon@ == seq![0x01u8, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36],
            spec_aes128_expand_from(rk@, word as nat) == spec_aes128_expand_from(init_rk, 4),
        decreases 44 - word,
    {
        let ghost prev_rk = rk@;
        let prev = (word - 1) * 4;
        let mut t0 = rk[prev];
        let mut t1 = rk[prev + 1];
        let mut t2 = rk[prev + 2];
        let mut t3 = rk[prev + 3];
        if word % 4 == 0 {
            let rc_idx = (word / 4) - 1;
            let rc = rcon[rc_idx];
            proof {
                assert(rc == spec_aes128_rcon(((word as int) / 4) - 1));
            }
            let u0 = aes_sbox_ct(t1) ^ rc;
            let u1 = aes_sbox_ct(t2);
            let u2 = aes_sbox_ct(t3);
            let u3 = aes_sbox_ct(t0);
            t0 = u0;
            t1 = u1;
            t2 = u2;
            t3 = u3;
        }
        let base = word * 4;
        let back = (word - 4) * 4;
        rk[base] = rk[back] ^ t0;
        rk[base + 1] = rk[back + 1] ^ t1;
        rk[base + 2] = rk[back + 2] ^ t2;
        rk[base + 3] = rk[back + 3] ^ t3;
        proof {
            assert(rk@ == spec_aes128_expand_step(prev_rk, word as nat)) by {
                reveal(spec_aes128_expand_step);
            };
        }
        word += 1;
    }
    rk
}

#[verifier::opaque]
pub open spec fn spec_aes128_mix_col(s: Seq<u8>, c: int) -> Seq<u8> {
    let a0 = s[c];
    let a1 = s[c + 1];
    let a2 = s[c + 2];
    let a3 = s[c + 3];
    let t = a0 ^ a1 ^ a2 ^ a3;
    s.update(c, a0 ^ t ^ spec_gf256_xtime(a0 ^ a1))
        .update(c + 1, a1 ^ t ^ spec_gf256_xtime(a1 ^ a2))
        .update(c + 2, a2 ^ t ^ spec_gf256_xtime(a2 ^ a3))
        .update(c + 3, a3 ^ t ^ spec_gf256_xtime(a3 ^ a0))
}

#[verifier::opaque]
pub open spec fn spec_aes128_round(s: Seq<u8>, rk: Seq<u8>, round: nat) -> Seq<u8> {
    let sub = seq![
        spec_aes_sbox(s[0]), spec_aes_sbox(s[5]), spec_aes_sbox(s[10]), spec_aes_sbox(s[15]),
        spec_aes_sbox(s[4]), spec_aes_sbox(s[9]), spec_aes_sbox(s[14]), spec_aes_sbox(s[3]),
        spec_aes_sbox(s[8]), spec_aes_sbox(s[13]), spec_aes_sbox(s[2]), spec_aes_sbox(s[7]),
        spec_aes_sbox(s[12]), spec_aes_sbox(s[1]), spec_aes_sbox(s[6]), spec_aes_sbox(s[11]),
    ];
    let mixed = if round < 10 {
        let m0 = spec_aes128_mix_col(sub, 0);
        let m1 = spec_aes128_mix_col(m0, 4);
        let m2 = spec_aes128_mix_col(m1, 8);
        spec_aes128_mix_col(m2, 12)
    } else {
        sub
    };
    let roff = (round as int) * 16;
    Seq::new(16, |k: int| mixed[k] ^ rk[roff + k])
}

pub open spec fn spec_aes128_rounds_from(s: Seq<u8>, rk: Seq<u8>, round: nat) -> Seq<u8>
    decreases 11 - round,
{
    if round > 10 {
        s
    } else {
        spec_aes128_rounds_from(spec_aes128_round(s, rk, round), rk, round + 1)
    }
}

pub open spec fn spec_aes128_encrypt_block(rk: Seq<u8>, block: Seq<u8>) -> Seq<u8> {
    let init = Seq::new(16, |i: int| block[i] ^ rk[i]);
    spec_aes128_rounds_from(init, rk, 1)
}

pub open spec fn spec_is_byte_shift(sh: u64) -> bool {
    sh == 0u64
        || sh == 8u64
        || sh == 16u64
        || sh == 24u64
        || sh == 32u64
        || sh == 40u64
        || sh == 48u64
        || sh == 56u64
}

#[inline(always)]
fn aes_xtime_u64(x: u64) -> (out: u64)
    ensures
        forall|sh: u64|
            #[trigger] spec_is_byte_shift(sh)
                ==> ((out >> sh) as u8) == spec_gf256_xtime((x >> sh) as u8),
{
    let hb: u64 = (x >> 7) & 0x0101_0101_0101_0101u64;
    let red: u64 = hb ^ (hb << 1) ^ (hb << 3) ^ (hb << 4);
    let out: u64 = ((x & 0x7f7f_7f7f_7f7f_7f7fu64) << 1) ^ red;
    proof {
        assert forall|sh: u64| #[trigger] spec_is_byte_shift(sh) implies ((out >> sh) as u8)
            == spec_gf256_xtime((x >> sh) as u8) by {
            let xb: u8 = (x >> sh) as u8;
            let ob: u8 = (out >> sh) as u8;
            assert(ob == (if (xb & 0x80u8) != 0u8 { (xb << 1u8) ^ 0x1bu8 } else { xb << 1u8 }))
                by (bit_vector)
                requires
                    sh == 0u64
                        || sh == 8u64
                        || sh == 16u64
                        || sh == 24u64
                        || sh == 32u64
                        || sh == 40u64
                        || sh == 48u64
                        || sh == 56u64,
                    hb == ((x >> 7u64) & 0x0101_0101_0101_0101u64),
                    red == (hb ^ (hb << 1u64) ^ (hb << 3u64) ^ (hb << 4u64)),
                    out == (((x & 0x7f7f_7f7f_7f7f_7f7fu64) << 1u64) ^ red),
                    xb == ((x >> sh) as u8),
                    ob == ((out >> sh) as u8),
            ;
        };
    }
    out
}

#[inline(always)]
fn gf256_mul_step_u64(p: u64, cur_a: u64, cur_b: u64, Ghost(rem): Ghost<nat>) -> (res: (u64, u64, u64))
    requires
        rem >= 1,
    ensures
        forall|sh: u64|
            #[trigger] spec_is_byte_shift(sh)
                ==> (((res.0 >> sh) as u8)
                    ^ spec_gf256_mul_steps(
                        (res.1 >> sh) as u8,
                        (res.2 >> sh) as u8,
                        (rem - 1) as nat,
                    ))
                    == (((p >> sh) as u8)
                        ^ spec_gf256_mul_steps((cur_a >> sh) as u8, (cur_b >> sh) as u8, rem)),
{
    let bb: u64 = cur_b & 0x0101_0101_0101_0101u64;
    assert(bb <= 0x0101_0101_0101_0101u64) by (bit_vector)
        requires
            bb == (cur_b & 0x0101_0101_0101_0101u64),
    ;
    let mask: u64 = bb * 0xffu64;
    let next_p: u64 = p ^ (cur_a & mask);
    let next_a: u64 = aes_xtime_u64(cur_a);
    let next_b: u64 = (cur_b >> 1) & 0x7f7f_7f7f_7f7f_7f7fu64;
    proof {
        assert forall|sh: u64| #[trigger] spec_is_byte_shift(sh) implies (((next_p >> sh) as u8)
            ^ spec_gf256_mul_steps(
                (next_a >> sh) as u8,
                (next_b >> sh) as u8,
                (rem - 1) as nat,
            ))
            == (((p >> sh) as u8)
                ^ spec_gf256_mul_steps((cur_a >> sh) as u8, (cur_b >> sh) as u8, rem)) by {
            let pb: u8 = (p >> sh) as u8;
            let ab: u8 = (cur_a >> sh) as u8;
            let bbyte: u8 = (cur_b >> sh) as u8;
            let npb: u8 = (next_p >> sh) as u8;
            let nbbyte: u8 = (next_b >> sh) as u8;
            let term: u8 = if (bbyte & 1u8) != 0u8 { ab } else { 0u8 };
            assert(
                npb == (pb ^ term) && nbbyte == (bbyte >> 1u8)
            ) by (bit_vector)
                requires
                    sh == 0u64
                        || sh == 8u64
                        || sh == 16u64
                        || sh == 24u64
                        || sh == 32u64
                        || sh == 40u64
                        || sh == 48u64
                        || sh == 56u64,
                    bb == (cur_b & 0x0101_0101_0101_0101u64),
                    mask == mul(bb, 0xffu64),
                    next_p == (p ^ (cur_a & mask)),
                    next_b == ((cur_b >> 1u64) & 0x7f7f_7f7f_7f7f_7f7fu64),
                    pb == ((p >> sh) as u8),
                    ab == ((cur_a >> sh) as u8),
                    bbyte == ((cur_b >> sh) as u8),
                    npb == ((next_p >> sh) as u8),
                    nbbyte == ((next_b >> sh) as u8),
                    term == (if (bbyte & 1u8) != 0u8 { ab } else { 0u8 }),
            ;
            let rest = spec_gf256_mul_steps((next_a >> sh) as u8, nbbyte, (rem - 1) as nat);
            assert(((pb ^ term) ^ rest) == (pb ^ (term ^ rest))) by (bit_vector);
        };
    }
    (next_p, next_a, next_b)
}

#[inline(always)]
fn gf256_mul_u64(a: u64, b: u64) -> (p: u64)
    ensures
        forall|sh: u64|
            #[trigger] spec_is_byte_shift(sh)
                ==> ((p >> sh) as u8) == spec_gf256_mul((a >> sh) as u8, (b >> sh) as u8),
{
    let (p1, a1, b1) = gf256_mul_step_u64(0u64, a, b, Ghost(8));
    let (p2, a2, b2) = gf256_mul_step_u64(p1, a1, b1, Ghost(7));
    let (p3, a3, b3) = gf256_mul_step_u64(p2, a2, b2, Ghost(6));
    let (p4, a4, b4) = gf256_mul_step_u64(p3, a3, b3, Ghost(5));
    let (p5, a5, b5) = gf256_mul_step_u64(p4, a4, b4, Ghost(4));
    let (p6, a6, b6) = gf256_mul_step_u64(p5, a5, b5, Ghost(3));
    let (p7, a7, b7) = gf256_mul_step_u64(p6, a6, b6, Ghost(2));
    let (p8, _a8, _b8) = gf256_mul_step_u64(p7, a7, b7, Ghost(1));
    proof {
        assert forall|sh: u64| #[trigger] spec_is_byte_shift(sh) implies ((p8 >> sh) as u8)
            == spec_gf256_mul((a >> sh) as u8, (b >> sh) as u8) by {
            let p8b: u8 = (p8 >> sh) as u8;
            let zb: u8 = (0u64 >> sh) as u8;
            let rhs: u8 = spec_gf256_mul((a >> sh) as u8, (b >> sh) as u8);
            assert((p8b ^ 0u8) == p8b && zb == 0u8 && (0u8 ^ rhs) == rhs) by (bit_vector)
                requires
                    zb == ((0u64 >> sh) as u8),
            ;
        };
    }
    p8
}

#[inline(always)]
fn gf256_inv_u64(x: u64) -> (inv: u64)
    ensures
        forall|sh: u64|
            #[trigger] spec_is_byte_shift(sh)
                ==> ((inv >> sh) as u8) == spec_gf256_inv((x >> sh) as u8),
{
    let x2 = gf256_mul_u64(x, x);
    let x3 = gf256_mul_u64(x2, x);
    let x6 = gf256_mul_u64(x3, x3);
    let x12 = gf256_mul_u64(x6, x6);
    let x15 = gf256_mul_u64(x12, x3);
    let x30 = gf256_mul_u64(x15, x15);
    let x60 = gf256_mul_u64(x30, x30);
    let x120 = gf256_mul_u64(x60, x60);
    let x126 = gf256_mul_u64(x120, x6);
    let x127 = gf256_mul_u64(x126, x);
    gf256_mul_u64(x127, x127)
}

#[inline(always)]
fn pack_u64_le8(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> (w: u64)
    ensures
        (w as u8) == b0,
        ((w >> 8u64) as u8) == b1,
        ((w >> 16u64) as u8) == b2,
        ((w >> 24u64) as u8) == b3,
        ((w >> 32u64) as u8) == b4,
        ((w >> 40u64) as u8) == b5,
        ((w >> 48u64) as u8) == b6,
        ((w >> 56u64) as u8) == b7,
{
    let w: u64 = (b0 as u64)
        | ((b1 as u64) << 8)
        | ((b2 as u64) << 16)
        | ((b3 as u64) << 24)
        | ((b4 as u64) << 32)
        | ((b5 as u64) << 40)
        | ((b6 as u64) << 48)
        | ((b7 as u64) << 56);
    assert(
        ((w >> 0u64) as u8) == b0
        && ((w >> 8u64) as u8) == b1
        && ((w >> 16u64) as u8) == b2
        && ((w >> 24u64) as u8) == b3
        && ((w >> 32u64) as u8) == b4
        && ((w >> 40u64) as u8) == b5
        && ((w >> 48u64) as u8) == b6
        && ((w >> 56u64) as u8) == b7
    ) by (bit_vector)
        requires
            w == ((b0 as u64)
                | ((b1 as u64) << 8u64)
                | ((b2 as u64) << 16u64)
                | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64)
                | ((b6 as u64) << 48u64)
                | ((b7 as u64) << 56u64)),
    ;
    assert((w as u8) == ((w >> 0u64) as u8)) by (bit_vector);
    w
}

/// 8-lane SWAR `u64` constant-time table-free AES S-Box (`GF(2^8)` inversion + affine transform
/// across 8 bytes simultaneously with zero memory lookup tables and zero secret branches).
#[inline(always)]
pub fn aes_sbox_u64_x8(x: u64) -> (out: u64)
    ensures
        ((out >> 0u64) as u8) == spec_aes_sbox((x >> 0u64) as u8),
        ((out >> 8u64) as u8) == spec_aes_sbox((x >> 8u64) as u8),
        ((out >> 16u64) as u8) == spec_aes_sbox((x >> 16u64) as u8),
        ((out >> 24u64) as u8) == spec_aes_sbox((x >> 24u64) as u8),
        ((out >> 32u64) as u8) == spec_aes_sbox((x >> 32u64) as u8),
        ((out >> 40u64) as u8) == spec_aes_sbox((x >> 40u64) as u8),
        ((out >> 48u64) as u8) == spec_aes_sbox((x >> 48u64) as u8),
        ((out >> 56u64) as u8) == spec_aes_sbox((x >> 56u64) as u8),
{
    let s = gf256_inv_u64(x);
    let r1 = ((s & 0x7f7f_7f7f_7f7f_7f7fu64) << 1) | ((s >> 7) & 0x0101_0101_0101_0101u64);
    let r2 = ((s & 0x3f3f_3f3f_3f3f_3f3fu64) << 2) | ((s >> 6) & 0x0303_0303_0303_0303u64);
    let r3 = ((s & 0x1f1f_1f1f_1f1f_1f1fu64) << 3) | ((s >> 5) & 0x0707_0707_0707_0707u64);
    let r4 = ((s & 0x0f0f_0f0f_0f0f_0f0fu64) << 4) | ((s >> 4) & 0x0f0f_0f0f_0f0f_0f0fu64);
    let out = s ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x6363_6363_6363_6363u64;
    proof {
        reveal(spec_aes_sbox);
        assert forall|sh: u64| #[trigger] spec_is_byte_shift(sh) implies ((out >> sh) as u8)
            == spec_aes_sbox((x >> sh) as u8) by {
            let sb: u8 = (s >> sh) as u8;
            let ob: u8 = (out >> sh) as u8;
            assert(
                ob == (sb
                    ^ ((sb << 1u8) | (sb >> 7u8))
                    ^ ((sb << 2u8) | (sb >> 6u8))
                    ^ ((sb << 3u8) | (sb >> 5u8))
                    ^ ((sb << 4u8) | (sb >> 4u8))
                    ^ 0x63u8)
            ) by (bit_vector)
                requires
                    sh == 0u64
                        || sh == 8u64
                        || sh == 16u64
                        || sh == 24u64
                        || sh == 32u64
                        || sh == 40u64
                        || sh == 48u64
                        || sh == 56u64,
                    r1 == (((s & 0x7f7f_7f7f_7f7f_7f7fu64) << 1u64)
                        | ((s >> 7u64) & 0x0101_0101_0101_0101u64)),
                    r2 == (((s & 0x3f3f_3f3f_3f3f_3f3fu64) << 2u64)
                        | ((s >> 6u64) & 0x0303_0303_0303_0303u64)),
                    r3 == (((s & 0x1f1f_1f1f_1f1f_1f1fu64) << 3u64)
                        | ((s >> 5u64) & 0x0707_0707_0707_0707u64)),
                    r4 == (((s & 0x0f0f_0f0f_0f0f_0f0fu64) << 4u64)
                        | ((s >> 4u64) & 0x0f0f_0f0f_0f0f_0f0fu64)),
                    out == (s ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x6363_6363_6363_6363u64),
                    sb == ((s >> sh) as u8),
                    ob == ((out >> sh) as u8),
            ;
            assert(((8 - (1u8 as int)) as u8) == 7u8);
            assert(((8 - (2u8 as int)) as u8) == 6u8);
            assert(((8 - (3u8 as int)) as u8) == 5u8);
            assert(((8 - (4u8 as int)) as u8) == 4u8);
        };
        assert(spec_is_byte_shift(0u64));
        assert(spec_is_byte_shift(8u64));
        assert(spec_is_byte_shift(16u64));
        assert(spec_is_byte_shift(24u64));
        assert(spec_is_byte_shift(32u64));
        assert(spec_is_byte_shift(40u64));
        assert(spec_is_byte_shift(48u64));
        assert(spec_is_byte_shift(56u64));
    }
    out
}

/// Tower-field `GF(2^2)` normal-basis multiplication over single-bit `u8` wires (`0` or `1`).
pub open spec fn spec_canright_gf4_mul(a1: u8, a0: u8, b1: u8, b0: u8) -> (u8, u8) {
    let p: u8 = (a1 ^ a0) & (b1 ^ b0);
    (p ^ (a1 & b1), p ^ (a0 & b0))
}

/// Tower-field `GF(2^4)` normal-basis multiplication over single-bit `u8` wires.
pub open spec fn spec_canright_gf16_mul(
    a3: u8,
    a2: u8,
    a1: u8,
    a0: u8,
    b3: u8,
    b2: u8,
    b1: u8,
    b0: u8,
) -> (u8, u8, u8, u8) {
    let (p1, p0) = spec_canright_gf4_mul(a3 ^ a1, a2 ^ a0, b3 ^ b1, b2 ^ b0);
    let pn1: u8 = p0;
    let pn0: u8 = p1 ^ p0;
    let (q1, q0) = spec_canright_gf4_mul(a3, a2, b3, b2);
    let (r1, r0) = spec_canright_gf4_mul(a1, a0, b1, b0);
    (q1 ^ pn1, q0 ^ pn0, r1 ^ pn1, r0 ^ pn0)
}

/// Tower-field `GF(2^4)` normal-basis inversion (`0 -> 0`) over single-bit `u8` wires.
pub open spec fn spec_canright_gf16_inv(a3: u8, a2: u8, a1: u8, a0: u8) -> (u8, u8, u8, u8) {
    let s1: u8 = a3 ^ a1;
    let s0: u8 = a2 ^ a0;
    let sn1: u8 = s1;
    let sn0: u8 = s0 ^ s1;
    let (m1, m0) = spec_canright_gf4_mul(a3, a2, a1, a0);
    let d1: u8 = sn1 ^ m1;
    let d0: u8 = sn0 ^ m0;
    let (c3, c2) = spec_canright_gf4_mul(a1, a0, d0, d1);
    let (c1, c0) = spec_canright_gf4_mul(a3, a2, d0, d1);
    (c3, c2, c1, c0)
}

/// Canright (CHES 2005) `GF(((2^2)^2)^2)` normal-basis boolean S-Box circuit over 8 single-bit wires.
pub open spec fn spec_canright_sbox_bits(
    u0: u8,
    u1: u8,
    u2: u8,
    u3: u8,
    u4: u8,
    u5: u8,
    u6: u8,
    u7: u8,
    one: u8,
) -> (u8, u8, u8, u8, u8, u8, u8, u8) {
    let g0: u8 = u0 ^ u7;
    let g1: u8 = u0 ^ u1 ^ u2 ^ u4 ^ u6;
    let g2: u8 = u0 ^ u1 ^ u2;
    let g3: u8 = u0 ^ u3 ^ u5 ^ u6;
    let g4: u8 = u0 ^ u2 ^ u3 ^ u4 ^ u6;
    let g5: u8 = u0 ^ u3 ^ u4 ^ u6;
    let g6: u8 = u0 ^ u2 ^ u5 ^ u7;
    let g7: u8 = u0 ^ u3 ^ u4 ^ u5 ^ u7;

    let s3: u8 = g7 ^ g3;
    let s2: u8 = g6 ^ g2;
    let s1: u8 = g5 ^ g1;
    let s0: u8 = g4 ^ g0;
    let sl3: u8 = s3;
    let sl2: u8 = s3 ^ s2;
    let sl1: u8 = s3 ^ s2 ^ s1 ^ s0;
    let sl0: u8 = s2 ^ s0;

    let (m3, m2, m1, m0) = spec_canright_gf16_mul(g7, g6, g5, g4, g3, g2, g1, g0);
    let d3: u8 = sl3 ^ m3;
    let d2: u8 = sl2 ^ m2;
    let d1: u8 = sl1 ^ m1;
    let d0: u8 = sl0 ^ m0;
    let (i3, i2, i1, i0) = spec_canright_gf16_inv(d3, d2, d1, d0);
    let (r7, r6, r5, r4) = spec_canright_gf16_mul(g3, g2, g1, g0, i3, i2, i1, i0);
    let (r3, r2, r1, r0) = spec_canright_gf16_mul(g7, g6, g5, g4, i3, i2, i1, i0);

    let o0: u8 = r1 ^ r2 ^ r4 ^ r5 ^ r6 ^ one;
    let o1: u8 = r2 ^ r4 ^ r7 ^ one;
    let o2: u8 = r0 ^ r2 ^ r4 ^ r6 ^ r7;
    let o3: u8 = r0 ^ r1 ^ r5;
    let o4: u8 = r2 ^ r4 ^ r5 ^ r6 ^ r7;
    let o5: u8 = r1 ^ r3 ^ one;
    let o6: u8 = r1 ^ r2 ^ r3 ^ r5 ^ r6 ^ r7 ^ one;
    let o7: u8 = r4 ^ r6;
    (o0, o1, o2, o3, o4, o5, o6, o7)
}

pub open spec fn spec_canright_sbox_u8(x: u8) -> u8 {
    let (o0, o1, o2, o3, o4, o5, o6, o7) = spec_canright_sbox_bits(
        (x >> 0u8) & 1u8,
        (x >> 1u8) & 1u8,
        (x >> 2u8) & 1u8,
        (x >> 3u8) & 1u8,
        (x >> 4u8) & 1u8,
        (x >> 5u8) & 1u8,
        (x >> 6u8) & 1u8,
        (x >> 7u8) & 1u8,
        1u8,
    );
    o0 | (o1 << 1u8) | (o2 << 2u8) | (o3 << 3u8) | (o4 << 4u8) | (o5 << 5u8) | (o6 << 6u8)
        | (o7 << 7u8)
}

pub open spec fn spec_canright_matches_fips197_range(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if lo >= hi {
        spec_canright_sbox_u8(lo as u8) == spec_fips197_sbox_entry(lo as u8)
    } else {
        let mid: nat = (lo + hi) / 2;
        spec_canright_matches_fips197_range(lo, mid)
            && spec_canright_matches_fips197_range(mid + 1, hi)
    }
}

proof fn lemma_canright_matches_range_extract(lo: nat, hi: nat, target: nat)
    requires
        lo <= target <= hi,
        hi <= 255,
        spec_canright_matches_fips197_range(lo, hi),
    ensures
        spec_canright_sbox_u8(target as u8) == spec_fips197_sbox_entry(target as u8),
    decreases hi - lo,
{
    if lo < hi {
        let mid: nat = (lo + hi) / 2;
        if target <= mid {
            lemma_canright_matches_range_extract(lo, mid, target);
        } else {
            lemma_canright_matches_range_extract(mid + 1, hi, target);
        }
    }
}

/// Theorem: The Canright normal-basis tower-field boolean circuit `spec_canright_sbox_u8(x)`
/// equals `spec_aes_sbox(x)` and `spec_fips197_sbox_entry(x)` for every `x: u8`.
pub proof fn lemma_canright_sbox_matches_aes(x: u8)
    ensures
        spec_canright_sbox_u8(x) == spec_fips197_sbox_entry(x),
        spec_canright_sbox_u8(x) == spec_aes_sbox(x),
{
    assert(spec_canright_matches_fips197_range(0, 255)) by (compute_only);
    lemma_canright_matches_range_extract(0, 255, x as nat);
    assert(((x as nat) as u8) == x);
    lemma_aes_sbox_matches_fips197(x);
}

pub open spec fn spec_is_bit_idx64(k: u64) -> bool {
    k < 64u64
}

#[inline(always)]
fn canright_gf4_mul_u64(a1: u64, a0: u64, b1: u64, b0: u64) -> (res: (u64, u64))
    ensures
        forall|k: u64|
            #[trigger] spec_is_bit_idx64(k) ==> (
                ((res.0 >> k) & 1u64) as u8,
                ((res.1 >> k) & 1u64) as u8,
            ) == spec_canright_gf4_mul(
                ((a1 >> k) & 1u64) as u8,
                ((a0 >> k) & 1u64) as u8,
                ((b1 >> k) & 1u64) as u8,
                ((b0 >> k) & 1u64) as u8,
            ),
{
    let p = (a1 ^ a0) & (b1 ^ b0);
    let c1 = p ^ (a1 & b1);
    let c0 = p ^ (a0 & b0);
    proof {
        assert forall|k: u64| #[trigger] spec_is_bit_idx64(k) implies (
            ((c1 >> k) & 1u64) as u8,
            ((c0 >> k) & 1u64) as u8,
        ) == spec_canright_gf4_mul(
            ((a1 >> k) & 1u64) as u8,
            ((a0 >> k) & 1u64) as u8,
            ((b1 >> k) & 1u64) as u8,
            ((b0 >> k) & 1u64) as u8,
        ) by {
            let ua1: u8 = ((a1 >> k) & 1u64) as u8;
            let ua0: u8 = ((a0 >> k) & 1u64) as u8;
            let ub1: u8 = ((b1 >> k) & 1u64) as u8;
            let ub0: u8 = ((b0 >> k) & 1u64) as u8;
            let uc1: u8 = ((c1 >> k) & 1u64) as u8;
            let uc0: u8 = ((c0 >> k) & 1u64) as u8;
            assert(
                uc1 == (((ua1 ^ ua0) & (ub1 ^ ub0)) ^ (ua1 & ub1))
                && uc0 == (((ua1 ^ ua0) & (ub1 ^ ub0)) ^ (ua0 & ub0))
            ) by (bit_vector)
                requires
                    k < 64u64,
                    p == ((a1 ^ a0) & (b1 ^ b0)),
                    c1 == (p ^ (a1 & b1)),
                    c0 == (p ^ (a0 & b0)),
                    ua1 == (((a1 >> k) & 1u64) as u8),
                    ua0 == (((a0 >> k) & 1u64) as u8),
                    ub1 == (((b1 >> k) & 1u64) as u8),
                    ub0 == (((b0 >> k) & 1u64) as u8),
                    uc1 == (((c1 >> k) & 1u64) as u8),
                    uc0 == (((c0 >> k) & 1u64) as u8),
            ;
        };
    }
    (c1, c0)
}

proof fn lemma_u64_xor_bit_u8(a: u64, b: u64, k: u64)
    requires
        k < 64u64,
    ensures
        (((a ^ b) >> k) & 1u64) as u8 == ((((a >> k) & 1u64) as u8) ^ (((b >> k) & 1u64) as u8)),
{
    assert((((a ^ b) >> k) & 1u64) as u8 == ((((a >> k) & 1u64) as u8) ^ (((b >> k) & 1u64) as u8)))
        by (bit_vector)
        requires
            k < 64u64,
    ;
}

#[inline(always)]
fn canright_gf16_mul_u64(
    a3: u64,
    a2: u64,
    a1: u64,
    a0: u64,
    b3: u64,
    b2: u64,
    b1: u64,
    b0: u64,
) -> (res: (u64, u64, u64, u64))
    ensures
        forall|k: u64|
            #[trigger] spec_is_bit_idx64(k) ==> (
                ((res.0 >> k) & 1u64) as u8,
                ((res.1 >> k) & 1u64) as u8,
                ((res.2 >> k) & 1u64) as u8,
                ((res.3 >> k) & 1u64) as u8,
            ) == spec_canright_gf16_mul(
                ((a3 >> k) & 1u64) as u8,
                ((a2 >> k) & 1u64) as u8,
                ((a1 >> k) & 1u64) as u8,
                ((a0 >> k) & 1u64) as u8,
                ((b3 >> k) & 1u64) as u8,
                ((b2 >> k) & 1u64) as u8,
                ((b1 >> k) & 1u64) as u8,
                ((b0 >> k) & 1u64) as u8,
            ),
{
    let ax1 = a3 ^ a1;
    let ax0 = a2 ^ a0;
    let bx1 = b3 ^ b1;
    let bx0 = b2 ^ b0;
    let (p1, p0) = canright_gf4_mul_u64(ax1, ax0, bx1, bx0);
    let pn1 = p0;
    let pn0 = p1 ^ p0;
    let (q1, q0) = canright_gf4_mul_u64(a3, a2, b3, b2);
    let (r1, r0) = canright_gf4_mul_u64(a1, a0, b1, b0);
    let c3 = q1 ^ pn1;
    let c2 = q0 ^ pn0;
    let c1 = r1 ^ pn1;
    let c0 = r0 ^ pn0;
    proof {
        assert forall|k: u64| #[trigger] spec_is_bit_idx64(k) implies (
            ((c3 >> k) & 1u64) as u8,
            ((c2 >> k) & 1u64) as u8,
            ((c1 >> k) & 1u64) as u8,
            ((c0 >> k) & 1u64) as u8,
        ) == spec_canright_gf16_mul(
            ((a3 >> k) & 1u64) as u8,
            ((a2 >> k) & 1u64) as u8,
            ((a1 >> k) & 1u64) as u8,
            ((a0 >> k) & 1u64) as u8,
            ((b3 >> k) & 1u64) as u8,
            ((b2 >> k) & 1u64) as u8,
            ((b1 >> k) & 1u64) as u8,
            ((b0 >> k) & 1u64) as u8,
        ) by {
            lemma_u64_xor_bit_u8(a3, a1, k);
            lemma_u64_xor_bit_u8(a2, a0, k);
            lemma_u64_xor_bit_u8(b3, b1, k);
            lemma_u64_xor_bit_u8(b2, b0, k);
            lemma_u64_xor_bit_u8(p1, p0, k);
            lemma_u64_xor_bit_u8(q1, pn1, k);
            lemma_u64_xor_bit_u8(q0, pn0, k);
            lemma_u64_xor_bit_u8(r1, pn1, k);
            lemma_u64_xor_bit_u8(r0, pn0, k);
        };
    }
    (c3, c2, c1, c0)
}

#[inline(always)]
fn canright_gf16_inv_u64(a3: u64, a2: u64, a1: u64, a0: u64) -> (res: (u64, u64, u64, u64))
    ensures
        forall|k: u64|
            #[trigger] spec_is_bit_idx64(k) ==> (
                ((res.0 >> k) & 1u64) as u8,
                ((res.1 >> k) & 1u64) as u8,
                ((res.2 >> k) & 1u64) as u8,
                ((res.3 >> k) & 1u64) as u8,
            ) == spec_canright_gf16_inv(
                ((a3 >> k) & 1u64) as u8,
                ((a2 >> k) & 1u64) as u8,
                ((a1 >> k) & 1u64) as u8,
                ((a0 >> k) & 1u64) as u8,
            ),
{
    let s1 = a3 ^ a1;
    let s0 = a2 ^ a0;
    let sn1 = s1;
    let sn0 = s0 ^ s1;
    let (m1, m0) = canright_gf4_mul_u64(a3, a2, a1, a0);
    let d1 = sn1 ^ m1;
    let d0 = sn0 ^ m0;
    let (c3, c2) = canright_gf4_mul_u64(a1, a0, d0, d1);
    let (c1, c0) = canright_gf4_mul_u64(a3, a2, d0, d1);
    proof {
        assert forall|k: u64| #[trigger] spec_is_bit_idx64(k) implies (
            ((c3 >> k) & 1u64) as u8,
            ((c2 >> k) & 1u64) as u8,
            ((c1 >> k) & 1u64) as u8,
            ((c0 >> k) & 1u64) as u8,
        ) == spec_canright_gf16_inv(
            ((a3 >> k) & 1u64) as u8,
            ((a2 >> k) & 1u64) as u8,
            ((a1 >> k) & 1u64) as u8,
            ((a0 >> k) & 1u64) as u8,
        ) by {
            lemma_u64_xor_bit_u8(a3, a1, k);
            lemma_u64_xor_bit_u8(a2, a0, k);
            lemma_u64_xor_bit_u8(s0, s1, k);
            lemma_u64_xor_bit_u8(sn1, m1, k);
            lemma_u64_xor_bit_u8(sn0, m0, k);
        };
    }
    (c3, c2, c1, c0)
}

#[inline(always)]
fn canright_sbox_bits_u64(
    u0: u64,
    u1: u64,
    u2: u64,
    u3: u64,
    u4: u64,
    u5: u64,
    u6: u64,
    u7: u64,
    one: u64,
) -> (res: (u64, u64, u64, u64, u64, u64, u64, u64))
    ensures
        forall|k: u64|
            #[trigger] spec_is_bit_idx64(k) ==> (
                ((res.0 >> k) & 1u64) as u8,
                ((res.1 >> k) & 1u64) as u8,
                ((res.2 >> k) & 1u64) as u8,
                ((res.3 >> k) & 1u64) as u8,
                ((res.4 >> k) & 1u64) as u8,
                ((res.5 >> k) & 1u64) as u8,
                ((res.6 >> k) & 1u64) as u8,
                ((res.7 >> k) & 1u64) as u8,
            ) == spec_canright_sbox_bits(
                ((u0 >> k) & 1u64) as u8,
                ((u1 >> k) & 1u64) as u8,
                ((u2 >> k) & 1u64) as u8,
                ((u3 >> k) & 1u64) as u8,
                ((u4 >> k) & 1u64) as u8,
                ((u5 >> k) & 1u64) as u8,
                ((u6 >> k) & 1u64) as u8,
                ((u7 >> k) & 1u64) as u8,
                ((one >> k) & 1u64) as u8,
            ),
{
    let u01 = u0 ^ u1;
    let u012 = u01 ^ u2;
    let u34 = u3 ^ u4;
    let u346 = u34 ^ u6;
    let g0 = u0 ^ u7;
    let g1 = u012 ^ u4 ^ u6;
    let g2 = u012;
    let g3 = u0 ^ u3 ^ u5 ^ u6;
    let g4 = u0 ^ u2 ^ u346;
    let g5 = u0 ^ u346;
    let g6 = u0 ^ u2 ^ u5 ^ u7;
    let g7 = u0 ^ u34 ^ u5 ^ u7;

    let s3 = g7 ^ g3;
    let s2 = g6 ^ g2;
    let s1 = g5 ^ g1;
    let s0 = g4 ^ g0;
    let sl3 = s3;
    let sl2 = s3 ^ s2;
    let sl0 = s2 ^ s0;
    let sl1 = sl2 ^ s1 ^ s0;

    let (m3, m2, m1, m0) = canright_gf16_mul_u64(g7, g6, g5, g4, g3, g2, g1, g0);
    let d3 = sl3 ^ m3;
    let d2 = sl2 ^ m2;
    let d1 = sl1 ^ m1;
    let d0 = sl0 ^ m0;
    let (i3, i2, i1, i0) = canright_gf16_inv_u64(d3, d2, d1, d0);
    let (r7, r6, r5, r4) = canright_gf16_mul_u64(g3, g2, g1, g0, i3, i2, i1, i0);
    let (r3, r2, r1, r0) = canright_gf16_mul_u64(g7, g6, g5, g4, i3, i2, i1, i0);

    let r24 = r2 ^ r4;
    let r56 = r5 ^ r6;
    let r2456 = r24 ^ r56;
    let o0 = r1 ^ r2456 ^ one;
    let o1 = r24 ^ r7 ^ one;
    let o2 = r0 ^ r24 ^ r6 ^ r7;
    let o3 = r0 ^ r1 ^ r5;
    let o4 = r2456 ^ r7;
    let o5 = r1 ^ r3 ^ one;
    let o6 = r1 ^ r3 ^ r2456 ^ r4 ^ r7 ^ one;
    let o7 = r4 ^ r6;
    proof {
        assert forall|k: u64| #[trigger] spec_is_bit_idx64(k) implies (
            ((o0 >> k) & 1u64) as u8,
            ((o1 >> k) & 1u64) as u8,
            ((o2 >> k) & 1u64) as u8,
            ((o3 >> k) & 1u64) as u8,
            ((o4 >> k) & 1u64) as u8,
            ((o5 >> k) & 1u64) as u8,
            ((o6 >> k) & 1u64) as u8,
            ((o7 >> k) & 1u64) as u8,
        ) == spec_canright_sbox_bits(
            ((u0 >> k) & 1u64) as u8,
            ((u1 >> k) & 1u64) as u8,
            ((u2 >> k) & 1u64) as u8,
            ((u3 >> k) & 1u64) as u8,
            ((u4 >> k) & 1u64) as u8,
            ((u5 >> k) & 1u64) as u8,
            ((u6 >> k) & 1u64) as u8,
            ((u7 >> k) & 1u64) as u8,
            ((one >> k) & 1u64) as u8,
        ) by {
            let bu0: u8 = ((u0 >> k) & 1u64) as u8;
            let bu1: u8 = ((u1 >> k) & 1u64) as u8;
            let bu2: u8 = ((u2 >> k) & 1u64) as u8;
            let bu3: u8 = ((u3 >> k) & 1u64) as u8;
            let bu4: u8 = ((u4 >> k) & 1u64) as u8;
            let bu5: u8 = ((u5 >> k) & 1u64) as u8;
            let bu6: u8 = ((u6 >> k) & 1u64) as u8;
            let bu7: u8 = ((u7 >> k) & 1u64) as u8;
            let bg0: u8 = ((g0 >> k) & 1u64) as u8;
            let bg1: u8 = ((g1 >> k) & 1u64) as u8;
            let bg2: u8 = ((g2 >> k) & 1u64) as u8;
            let bg3: u8 = ((g3 >> k) & 1u64) as u8;
            let bg4: u8 = ((g4 >> k) & 1u64) as u8;
            let bg5: u8 = ((g5 >> k) & 1u64) as u8;
            let bg6: u8 = ((g6 >> k) & 1u64) as u8;
            let bg7: u8 = ((g7 >> k) & 1u64) as u8;
            let bsl3: u8 = ((sl3 >> k) & 1u64) as u8;
            let bsl2: u8 = ((sl2 >> k) & 1u64) as u8;
            let bsl1: u8 = ((sl1 >> k) & 1u64) as u8;
            let bsl0: u8 = ((sl0 >> k) & 1u64) as u8;
            assert(
                bg0 == (bu0 ^ bu7)
                && bg1 == (bu0 ^ bu1 ^ bu2 ^ bu4 ^ bu6)
                && bg2 == (bu0 ^ bu1 ^ bu2)
                && bg3 == (bu0 ^ bu3 ^ bu5 ^ bu6)
                && bg4 == (bu0 ^ bu2 ^ bu3 ^ bu4 ^ bu6)
                && bg5 == (bu0 ^ bu3 ^ bu4 ^ bu6)
                && bg6 == (bu0 ^ bu2 ^ bu5 ^ bu7)
                && bg7 == (bu0 ^ bu3 ^ bu4 ^ bu5 ^ bu7)
                && bsl3 == (bg7 ^ bg3)
                && bsl2 == ((bg7 ^ bg3) ^ (bg6 ^ bg2))
                && bsl1 == ((bg7 ^ bg3) ^ (bg6 ^ bg2) ^ (bg5 ^ bg1) ^ (bg4 ^ bg0))
                && bsl0 == ((bg6 ^ bg2) ^ (bg4 ^ bg0))
            ) by (bit_vector)
                requires
                    k < 64u64,
                    u01 == (u0 ^ u1),
                    u012 == (u01 ^ u2),
                    u34 == (u3 ^ u4),
                    u346 == (u34 ^ u6),
                    g0 == (u0 ^ u7),
                    g1 == (u012 ^ u4 ^ u6),
                    g2 == u012,
                    g3 == (u0 ^ u3 ^ u5 ^ u6),
                    g4 == (u0 ^ u2 ^ u346),
                    g5 == (u0 ^ u346),
                    g6 == (u0 ^ u2 ^ u5 ^ u7),
                    g7 == (u0 ^ u34 ^ u5 ^ u7),
                    s3 == (g7 ^ g3),
                    s2 == (g6 ^ g2),
                    s1 == (g5 ^ g1),
                    s0 == (g4 ^ g0),
                    sl3 == s3,
                    sl2 == (s3 ^ s2),
                    sl0 == (s2 ^ s0),
                    sl1 == (sl2 ^ s1 ^ s0),
                    bu0 == (((u0 >> k) & 1u64) as u8),
                    bu1 == (((u1 >> k) & 1u64) as u8),
                    bu2 == (((u2 >> k) & 1u64) as u8),
                    bu3 == (((u3 >> k) & 1u64) as u8),
                    bu4 == (((u4 >> k) & 1u64) as u8),
                    bu5 == (((u5 >> k) & 1u64) as u8),
                    bu6 == (((u6 >> k) & 1u64) as u8),
                    bu7 == (((u7 >> k) & 1u64) as u8),
                    bg0 == (((g0 >> k) & 1u64) as u8),
                    bg1 == (((g1 >> k) & 1u64) as u8),
                    bg2 == (((g2 >> k) & 1u64) as u8),
                    bg3 == (((g3 >> k) & 1u64) as u8),
                    bg4 == (((g4 >> k) & 1u64) as u8),
                    bg5 == (((g5 >> k) & 1u64) as u8),
                    bg6 == (((g6 >> k) & 1u64) as u8),
                    bg7 == (((g7 >> k) & 1u64) as u8),
                    bsl3 == (((sl3 >> k) & 1u64) as u8),
                    bsl2 == (((sl2 >> k) & 1u64) as u8),
                    bsl1 == (((sl1 >> k) & 1u64) as u8),
                    bsl0 == (((sl0 >> k) & 1u64) as u8),
            ;
            lemma_u64_xor_bit_u8(sl3, m3, k);
            lemma_u64_xor_bit_u8(sl2, m2, k);
            lemma_u64_xor_bit_u8(sl1, m1, k);
            lemma_u64_xor_bit_u8(sl0, m0, k);
            let br0: u8 = ((r0 >> k) & 1u64) as u8;
            let br1: u8 = ((r1 >> k) & 1u64) as u8;
            let br2: u8 = ((r2 >> k) & 1u64) as u8;
            let br3: u8 = ((r3 >> k) & 1u64) as u8;
            let br4: u8 = ((r4 >> k) & 1u64) as u8;
            let br5: u8 = ((r5 >> k) & 1u64) as u8;
            let br6: u8 = ((r6 >> k) & 1u64) as u8;
            let br7: u8 = ((r7 >> k) & 1u64) as u8;
            let bone: u8 = ((one >> k) & 1u64) as u8;
            let bo0: u8 = ((o0 >> k) & 1u64) as u8;
            let bo1: u8 = ((o1 >> k) & 1u64) as u8;
            let bo2: u8 = ((o2 >> k) & 1u64) as u8;
            let bo3: u8 = ((o3 >> k) & 1u64) as u8;
            let bo4: u8 = ((o4 >> k) & 1u64) as u8;
            let bo5: u8 = ((o5 >> k) & 1u64) as u8;
            let bo6: u8 = ((o6 >> k) & 1u64) as u8;
            let bo7: u8 = ((o7 >> k) & 1u64) as u8;
            assert(
                bo0 == (br1 ^ br2 ^ br4 ^ br5 ^ br6 ^ bone)
                && bo1 == (br2 ^ br4 ^ br7 ^ bone)
                && bo2 == (br0 ^ br2 ^ br4 ^ br6 ^ br7)
                && bo3 == (br0 ^ br1 ^ br5)
                && bo4 == (br2 ^ br4 ^ br5 ^ br6 ^ br7)
                && bo5 == (br1 ^ br3 ^ bone)
                && bo6 == (br1 ^ br2 ^ br3 ^ br5 ^ br6 ^ br7 ^ bone)
                && bo7 == (br4 ^ br6)
            ) by (bit_vector)
                requires
                    k < 64u64,
                    r24 == (r2 ^ r4),
                    r56 == (r5 ^ r6),
                    r2456 == (r24 ^ r56),
                    o0 == (r1 ^ r2456 ^ one),
                    o1 == (r24 ^ r7 ^ one),
                    o2 == (r0 ^ r24 ^ r6 ^ r7),
                    o3 == (r0 ^ r1 ^ r5),
                    o4 == (r2456 ^ r7),
                    o5 == (r1 ^ r3 ^ one),
                    o6 == (r1 ^ r3 ^ r2456 ^ r4 ^ r7 ^ one),
                    o7 == (r4 ^ r6),
                    br0 == (((r0 >> k) & 1u64) as u8),
                    br1 == (((r1 >> k) & 1u64) as u8),
                    br2 == (((r2 >> k) & 1u64) as u8),
                    br3 == (((r3 >> k) & 1u64) as u8),
                    br4 == (((r4 >> k) & 1u64) as u8),
                    br5 == (((r5 >> k) & 1u64) as u8),
                    br6 == (((r6 >> k) & 1u64) as u8),
                    br7 == (((r7 >> k) & 1u64) as u8),
                    bone == (((one >> k) & 1u64) as u8),
                    bo0 == (((o0 >> k) & 1u64) as u8),
                    bo1 == (((o1 >> k) & 1u64) as u8),
                    bo2 == (((o2 >> k) & 1u64) as u8),
                    bo3 == (((o3 >> k) & 1u64) as u8),
                    bo4 == (((o4 >> k) & 1u64) as u8),
                    bo5 == (((o5 >> k) & 1u64) as u8),
                    bo6 == (((o6 >> k) & 1u64) as u8),
                    bo7 == (((o7 >> k) & 1u64) as u8),
            ;
        };
    }
    (o0, o1, o2, o3, o4, o5, o6, o7)
}

/// 16-lane interleaved SWAR bitsliced AES S-Box (`Canright GF(((2^2)^2)^2)` boolean circuit).
/// Evaluates all 16 AES state bytes simultaneously in 64-bit registers using zero memory lookups,
/// zero branches, and zero multiplies.
#[inline(always)]
pub fn aes_sbox_u64_x16(in_lo: u64, in_hi: u64) -> (res: (u64, u64))
    ensures
        ((res.0 >> 0u64) as u8) == spec_aes_sbox((in_lo >> 0u64) as u8),
        ((res.0 >> 8u64) as u8) == spec_aes_sbox((in_lo >> 8u64) as u8),
        ((res.0 >> 16u64) as u8) == spec_aes_sbox((in_lo >> 16u64) as u8),
        ((res.0 >> 24u64) as u8) == spec_aes_sbox((in_lo >> 24u64) as u8),
        ((res.0 >> 32u64) as u8) == spec_aes_sbox((in_lo >> 32u64) as u8),
        ((res.0 >> 40u64) as u8) == spec_aes_sbox((in_lo >> 40u64) as u8),
        ((res.0 >> 48u64) as u8) == spec_aes_sbox((in_lo >> 48u64) as u8),
        ((res.0 >> 56u64) as u8) == spec_aes_sbox((in_lo >> 56u64) as u8),
        ((res.1 >> 0u64) as u8) == spec_aes_sbox((in_hi >> 0u64) as u8),
        ((res.1 >> 8u64) as u8) == spec_aes_sbox((in_hi >> 8u64) as u8),
        ((res.1 >> 16u64) as u8) == spec_aes_sbox((in_hi >> 16u64) as u8),
        ((res.1 >> 24u64) as u8) == spec_aes_sbox((in_hi >> 24u64) as u8),
        ((res.1 >> 32u64) as u8) == spec_aes_sbox((in_hi >> 32u64) as u8),
        ((res.1 >> 40u64) as u8) == spec_aes_sbox((in_hi >> 40u64) as u8),
        ((res.1 >> 48u64) as u8) == spec_aes_sbox((in_hi >> 48u64) as u8),
        ((res.1 >> 56u64) as u8) == spec_aes_sbox((in_hi >> 56u64) as u8),
{
    let m0: u64 = 0x0101_0101_0101_0101u64;
    let m1: u64 = 0x0202_0202_0202_0202u64;
    let one: u64 = 0x0303_0303_0303_0303u64;
    let u0 = (in_lo & m0) | ((in_hi << 1) & m1);
    let u1 = ((in_lo >> 1) & m0) | (in_hi & m1);
    let u2 = ((in_lo >> 2) & m0) | ((in_hi >> 1) & m1);
    let u3 = ((in_lo >> 3) & m0) | ((in_hi >> 2) & m1);
    let u4 = ((in_lo >> 4) & m0) | ((in_hi >> 3) & m1);
    let u5 = ((in_lo >> 5) & m0) | ((in_hi >> 4) & m1);
    let u6 = ((in_lo >> 6) & m0) | ((in_hi >> 5) & m1);
    let u7 = ((in_lo >> 7) & m0) | ((in_hi >> 6) & m1);

    let (o0, o1, o2, o3, o4, o5, o6, o7) = canright_sbox_bits_u64(u0, u1, u2, u3, u4, u5, u6, u7, one);

    let out_lo = (o0 & m0)
        | ((o1 & m0) << 1)
        | ((o2 & m0) << 2)
        | ((o3 & m0) << 3)
        | ((o4 & m0) << 4)
        | ((o5 & m0) << 5)
        | ((o6 & m0) << 6)
        | ((o7 & m0) << 7);
    let out_hi = ((o0 >> 1) & m0)
        | (o1 & m1)
        | ((o2 & m1) << 1)
        | ((o3 & m1) << 2)
        | ((o4 & m1) << 3)
        | ((o5 & m1) << 4)
        | ((o6 & m1) << 5)
        | ((o7 & m1) << 6);

    proof {
        assert forall|sh: u64| #[trigger] spec_is_byte_shift(sh) implies ((out_lo >> sh) as u8)
            == spec_aes_sbox((in_lo >> sh) as u8)
            && ((out_hi >> sh) as u8) == spec_aes_sbox((in_hi >> sh) as u8) by {
            assert(sh < 64u64 && add(sh, 1u64) < 64u64) by (bit_vector)
                requires
                    sh == 0u64
                        || sh == 8u64
                        || sh == 16u64
                        || sh == 24u64
                        || sh == 32u64
                        || sh == 40u64
                        || sh == 48u64
                        || sh == 56u64,
            ;
            let sh1: u64 = add(sh, 1u64);
            assert(spec_is_bit_idx64(sh));
            assert(spec_is_bit_idx64(sh1));
            let xl: u8 = (in_lo >> sh) as u8;
            let xh: u8 = (in_hi >> sh) as u8;
            let yl: u8 = (out_lo >> sh) as u8;
            let yh: u8 = (out_hi >> sh) as u8;
            let lo0: u8 = ((o0 >> sh) & 1u64) as u8;
            let lo1: u8 = ((o1 >> sh) & 1u64) as u8;
            let lo2: u8 = ((o2 >> sh) & 1u64) as u8;
            let lo3: u8 = ((o3 >> sh) & 1u64) as u8;
            let lo4: u8 = ((o4 >> sh) & 1u64) as u8;
            let lo5: u8 = ((o5 >> sh) & 1u64) as u8;
            let lo6: u8 = ((o6 >> sh) & 1u64) as u8;
            let lo7: u8 = ((o7 >> sh) & 1u64) as u8;
            let hi0: u8 = ((o0 >> sh1) & 1u64) as u8;
            let hi1: u8 = ((o1 >> sh1) & 1u64) as u8;
            let hi2: u8 = ((o2 >> sh1) & 1u64) as u8;
            let hi3: u8 = ((o3 >> sh1) & 1u64) as u8;
            let hi4: u8 = ((o4 >> sh1) & 1u64) as u8;
            let hi5: u8 = ((o5 >> sh1) & 1u64) as u8;
            let hi6: u8 = ((o6 >> sh1) & 1u64) as u8;
            let hi7: u8 = ((o7 >> sh1) & 1u64) as u8;
            assert(
                (((u0 >> sh) & 1u64) as u8) == ((xl >> 0u8) & 1u8)
                && (((u1 >> sh) & 1u64) as u8) == ((xl >> 1u8) & 1u8)
                && (((u2 >> sh) & 1u64) as u8) == ((xl >> 2u8) & 1u8)
                && (((u3 >> sh) & 1u64) as u8) == ((xl >> 3u8) & 1u8)
                && (((u4 >> sh) & 1u64) as u8) == ((xl >> 4u8) & 1u8)
                && (((u5 >> sh) & 1u64) as u8) == ((xl >> 5u8) & 1u8)
                && (((u6 >> sh) & 1u64) as u8) == ((xl >> 6u8) & 1u8)
                && (((u7 >> sh) & 1u64) as u8) == ((xl >> 7u8) & 1u8)
                && (((one >> sh) & 1u64) as u8) == 1u8
                && yl == (lo0 | (lo1 << 1u8) | (lo2 << 2u8) | (lo3 << 3u8) | (lo4 << 4u8) | (lo5 << 5u8) | (lo6 << 6u8) | (lo7 << 7u8))
                && (((u0 >> sh1) & 1u64) as u8) == ((xh >> 0u8) & 1u8)
                && (((u1 >> sh1) & 1u64) as u8) == ((xh >> 1u8) & 1u8)
                && (((u2 >> sh1) & 1u64) as u8) == ((xh >> 2u8) & 1u8)
                && (((u3 >> sh1) & 1u64) as u8) == ((xh >> 3u8) & 1u8)
                && (((u4 >> sh1) & 1u64) as u8) == ((xh >> 4u8) & 1u8)
                && (((u5 >> sh1) & 1u64) as u8) == ((xh >> 5u8) & 1u8)
                && (((u6 >> sh1) & 1u64) as u8) == ((xh >> 6u8) & 1u8)
                && (((u7 >> sh1) & 1u64) as u8) == ((xh >> 7u8) & 1u8)
                && (((one >> sh1) & 1u64) as u8) == 1u8
                && yh == (hi0 | (hi1 << 1u8) | (hi2 << 2u8) | (hi3 << 3u8) | (hi4 << 4u8) | (hi5 << 5u8) | (hi6 << 6u8) | (hi7 << 7u8))
            ) by (bit_vector)
                requires
                    sh == 0u64
                        || sh == 8u64
                        || sh == 16u64
                        || sh == 24u64
                        || sh == 32u64
                        || sh == 40u64
                        || sh == 48u64
                        || sh == 56u64,
                    sh1 == add(sh, 1u64),
                    m0 == 0x0101_0101_0101_0101u64,
                    m1 == 0x0202_0202_0202_0202u64,
                    one == 0x0303_0303_0303_0303u64,
                    u0 == ((in_lo & m0) | ((in_hi << 1u64) & m1)),
                    u1 == (((in_lo >> 1u64) & m0) | (in_hi & m1)),
                    u2 == (((in_lo >> 2u64) & m0) | ((in_hi >> 1u64) & m1)),
                    u3 == (((in_lo >> 3u64) & m0) | ((in_hi >> 2u64) & m1)),
                    u4 == (((in_lo >> 4u64) & m0) | ((in_hi >> 3u64) & m1)),
                    u5 == (((in_lo >> 5u64) & m0) | ((in_hi >> 4u64) & m1)),
                    u6 == (((in_lo >> 6u64) & m0) | ((in_hi >> 5u64) & m1)),
                    u7 == (((in_lo >> 7u64) & m0) | ((in_hi >> 6u64) & m1)),
                    out_lo == ((o0 & m0)
                        | ((o1 & m0) << 1u64)
                        | ((o2 & m0) << 2u64)
                        | ((o3 & m0) << 3u64)
                        | ((o4 & m0) << 4u64)
                        | ((o5 & m0) << 5u64)
                        | ((o6 & m0) << 6u64)
                        | ((o7 & m0) << 7u64)),
                    out_hi == (((o0 >> 1u64) & m0)
                        | (o1 & m1)
                        | ((o2 & m1) << 1u64)
                        | ((o3 & m1) << 2u64)
                        | ((o4 & m1) << 3u64)
                        | ((o5 & m1) << 4u64)
                        | ((o6 & m1) << 5u64)
                        | ((o7 & m1) << 6u64)),
                    xl == ((in_lo >> sh) as u8),
                    xh == ((in_hi >> sh) as u8),
                    yl == ((out_lo >> sh) as u8),
                    yh == ((out_hi >> sh) as u8),
                    lo0 == (((o0 >> sh) & 1u64) as u8),
                    lo1 == (((o1 >> sh) & 1u64) as u8),
                    lo2 == (((o2 >> sh) & 1u64) as u8),
                    lo3 == (((o3 >> sh) & 1u64) as u8),
                    lo4 == (((o4 >> sh) & 1u64) as u8),
                    lo5 == (((o5 >> sh) & 1u64) as u8),
                    lo6 == (((o6 >> sh) & 1u64) as u8),
                    lo7 == (((o7 >> sh) & 1u64) as u8),
                    hi0 == (((o0 >> sh1) & 1u64) as u8),
                    hi1 == (((o1 >> sh1) & 1u64) as u8),
                    hi2 == (((o2 >> sh1) & 1u64) as u8),
                    hi3 == (((o3 >> sh1) & 1u64) as u8),
                    hi4 == (((o4 >> sh1) & 1u64) as u8),
                    hi5 == (((o5 >> sh1) & 1u64) as u8),
                    hi6 == (((o6 >> sh1) & 1u64) as u8),
                    hi7 == (((o7 >> sh1) & 1u64) as u8),
            ;
            assert(yl == spec_canright_sbox_u8(xl));
            assert(yh == spec_canright_sbox_u8(xh));
            lemma_canright_sbox_matches_aes(xl);
            lemma_canright_sbox_matches_aes(xh);
        };
        assert(spec_is_byte_shift(0u64));
        assert(spec_is_byte_shift(8u64));
        assert(spec_is_byte_shift(16u64));
        assert(spec_is_byte_shift(24u64));
        assert(spec_is_byte_shift(32u64));
        assert(spec_is_byte_shift(40u64));
        assert(spec_is_byte_shift(48u64));
        assert(spec_is_byte_shift(56u64));
    }
    (out_lo, out_hi)
}

#[verifier::rlimit(30)]
#[inline(never)]
/// @ct_contract(id = AeadAes128EncryptBlock, secret(rk, block))
pub fn aes128_encrypt_block(rk: &[u8; 176], block: &[u8; 16]) -> (out: [u8; 16])
    ensures
        out@ == spec_aes128_encrypt_block(rk@, block@),
{
    let mut s = *block;
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i ==> #[trigger] s@[k] == (block@[k] ^ rk@[k]),
            forall|k: int| i <= k < 16 ==> #[trigger] s@[k] == block@[k],
        decreases 16 - i,
    {
        s[i] = s[i] ^ rk[i];
        i += 1;
    }
    let ghost init_s = s@;
    proof {
        assert(init_s =~= Seq::new(16, |k: int| block@[k] ^ rk@[k]));
    }

    let mut round: usize = 1;
    while round <= 10
        invariant
            1 <= round <= 11,
            s@.len() == 16,
            spec_aes128_rounds_from(s@, rk@, round as nat) == spec_aes128_rounds_from(init_s, rk@, 1),
        decreases 11 - round,
    {
        let ghost prev_s = s@;
        // 16-lane interleaved bitsliced constant-time SubBytes + ShiftRows
        let in_lo = pack_u64_le8(s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3]);
        let in_hi = pack_u64_le8(s[8], s[13], s[2], s[7], s[12], s[1], s[6], s[11]);
        let (out_lo, out_hi) = aes_sbox_u64_x16(in_lo, in_hi);
        proof {
            assert(((in_lo >> 0u64) as u8) == (in_lo as u8)) by (bit_vector);
            assert(((in_hi >> 0u64) as u8) == (in_hi as u8)) by (bit_vector);
        }
        let b0 = (out_lo >> 0) as u8;
        let b1 = (out_lo >> 8) as u8;
        let b2 = (out_lo >> 16) as u8;
        let b3 = (out_lo >> 24) as u8;
        let b4 = (out_lo >> 32) as u8;
        let b5 = (out_lo >> 40) as u8;
        let b6 = (out_lo >> 48) as u8;
        let b7 = (out_lo >> 56) as u8;
        let b8 = (out_hi >> 0) as u8;
        let b9 = (out_hi >> 8) as u8;
        let b10 = (out_hi >> 16) as u8;
        let b11 = (out_hi >> 24) as u8;
        let b12 = (out_hi >> 32) as u8;
        let b13 = (out_hi >> 40) as u8;
        let b14 = (out_hi >> 48) as u8;
        let b15 = (out_hi >> 56) as u8;

        s = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15];
        let ghost sub_s = s@;
        proof {
            assert(sub_s =~= seq![
                spec_aes_sbox(prev_s[0]), spec_aes_sbox(prev_s[5]), spec_aes_sbox(prev_s[10]), spec_aes_sbox(prev_s[15]),
                spec_aes_sbox(prev_s[4]), spec_aes_sbox(prev_s[9]), spec_aes_sbox(prev_s[14]), spec_aes_sbox(prev_s[3]),
                spec_aes_sbox(prev_s[8]), spec_aes_sbox(prev_s[13]), spec_aes_sbox(prev_s[2]), spec_aes_sbox(prev_s[7]),
                spec_aes_sbox(prev_s[12]), spec_aes_sbox(prev_s[1]), spec_aes_sbox(prev_s[6]), spec_aes_sbox(prev_s[11]),
            ]);
        }

        if round < 10 {
            let in_xt_lo = pack_u64_le8(
                b0 ^ b1,
                b1 ^ b2,
                b2 ^ b3,
                b3 ^ b0,
                b4 ^ b5,
                b5 ^ b6,
                b6 ^ b7,
                b7 ^ b4,
            );
            let in_xt_hi = pack_u64_le8(
                b8 ^ b9,
                b9 ^ b10,
                b10 ^ b11,
                b11 ^ b8,
                b12 ^ b13,
                b13 ^ b14,
                b14 ^ b15,
                b15 ^ b12,
            );
            let xt_lo = aes_xtime_u64(in_xt_lo);
            let xt_hi = aes_xtime_u64(in_xt_hi);
            proof {
                assert(((in_xt_lo >> 0u64) as u8) == (in_xt_lo as u8)) by (bit_vector);
                assert(((in_xt_hi >> 0u64) as u8) == (in_xt_hi as u8)) by (bit_vector);
                assert(spec_is_byte_shift(0u64));
                assert(spec_is_byte_shift(8u64));
                assert(spec_is_byte_shift(16u64));
                assert(spec_is_byte_shift(24u64));
                assert(spec_is_byte_shift(32u64));
                assert(spec_is_byte_shift(40u64));
                assert(spec_is_byte_shift(48u64));
                assert(spec_is_byte_shift(56u64));
            }
            let t0 = b0 ^ b1 ^ b2 ^ b3;
            let t1 = b4 ^ b5 ^ b6 ^ b7;
            let t2 = b8 ^ b9 ^ b10 ^ b11;
            let t3 = b12 ^ b13 ^ b14 ^ b15;
            s = [
                b0 ^ t0 ^ ((xt_lo >> 0) as u8),
                b1 ^ t0 ^ ((xt_lo >> 8) as u8),
                b2 ^ t0 ^ ((xt_lo >> 16) as u8),
                b3 ^ t0 ^ ((xt_lo >> 24) as u8),
                b4 ^ t1 ^ ((xt_lo >> 32) as u8),
                b5 ^ t1 ^ ((xt_lo >> 40) as u8),
                b6 ^ t1 ^ ((xt_lo >> 48) as u8),
                b7 ^ t1 ^ ((xt_lo >> 56) as u8),
                b8 ^ t2 ^ ((xt_hi >> 0) as u8),
                b9 ^ t2 ^ ((xt_hi >> 8) as u8),
                b10 ^ t2 ^ ((xt_hi >> 16) as u8),
                b11 ^ t2 ^ ((xt_hi >> 24) as u8),
                b12 ^ t3 ^ ((xt_hi >> 32) as u8),
                b13 ^ t3 ^ ((xt_hi >> 40) as u8),
                b14 ^ t3 ^ ((xt_hi >> 48) as u8),
                b15 ^ t3 ^ ((xt_hi >> 56) as u8),
            ];
            proof {
                reveal(spec_aes128_mix_col);
                let m0 = spec_aes128_mix_col(sub_s, 0);
                let m1 = spec_aes128_mix_col(m0, 4);
                let m2 = spec_aes128_mix_col(m1, 8);
                let m3 = spec_aes128_mix_col(m2, 12);
                assert(s@ =~= m3);
            }
        }
        let ghost mixed_s = s@;

        let roff = round * 16;
        let mut k: usize = 0;
        while k < 16
            invariant
                0 <= k <= 16,
                roff == round * 16,
                round <= 10,
                forall|j: int| 0 <= j < k ==> #[trigger] s@[j] == (mixed_s[j] ^ rk@[roff + j]),
                forall|j: int| k <= j < 16 ==> #[trigger] s@[j] == mixed_s[j],
            decreases 16 - k,
        {
            s[k] = s[k] ^ rk[roff + k];
            k += 1;
        }
        proof {
            assert(s@ =~= Seq::new(16, |j: int| mixed_s[j] ^ rk@[(round as int) * 16 + j]));
            assert(s@ == spec_aes128_round(prev_s, rk@, round as nat)) by {
                reveal(spec_aes128_round);
            };
        }
        round += 1;
    }
    s
}

pub open spec fn spec_ghash_bit(x_hi: u64, x_lo: u64, i: nat) -> u64 {
    if i < 64 {
        (x_hi >> ((63 - i) as u64)) & 1u64
    } else {
        (x_lo >> ((127 - i) as u64)) & 1u64
    }
}

pub open spec fn spec_ghash_shift_v(v_hi: u64, v_lo: u64) -> (u64, u64) {
    let next_lo: u64 = (v_lo >> 1u64) | ((v_hi & 1u64) << 63u64);
    let next_hi: u64 = if (v_lo & 1u64) != 0u64 {
        (v_hi >> 1u64) ^ 0xe100_0000_0000_0000u64
    } else {
        v_hi >> 1u64
    };
    (next_hi, next_lo)
}

pub open spec fn spec_ghash_mul_from(
    x_hi: u64,
    x_lo: u64,
    v_hi: u64,
    v_lo: u64,
    i: nat,
) -> (u64, u64)
    decreases 128 - i,
{
    if i >= 128 {
        (0u64, 0u64)
    } else {
        let bit = spec_ghash_bit(x_hi, x_lo, i);
        let term_hi: u64 = if bit != 0u64 { v_hi } else { 0u64 };
        let term_lo: u64 = if bit != 0u64 { v_lo } else { 0u64 };
        let (nv_hi, nv_lo) = spec_ghash_shift_v(v_hi, v_lo);
        let (rest_hi, rest_lo) = spec_ghash_mul_from(x_hi, x_lo, nv_hi, nv_lo, i + 1);
        (term_hi ^ rest_hi, term_lo ^ rest_lo)
    }
}

/// Mathematical polynomial multiplication in `GF(2^128)` (`NIST SP 800-38D` §6.3).
pub open spec fn spec_ghash_mul(x_hi: u64, x_lo: u64, h_hi: u64, h_lo: u64) -> (u64, u64) {
    spec_ghash_mul_from(x_hi, x_lo, h_hi, h_lo, 0)
}

proof fn lemma_ghash_mul_from_zero_left(v_hi: u64, v_lo: u64, i: nat)
    requires
        i <= 128,
    ensures
        spec_ghash_mul_from(0u64, 0u64, v_hi, v_lo, i) == (0u64, 0u64),
    decreases 128 - i,
{
    if i < 128 {
        if i < 64 {
            let sh = (63 - i) as u64;
            assert(((0u64 >> sh) & 1u64) == 0u64) by (bit_vector);
        } else {
            let sh = (127 - i) as u64;
            assert(((0u64 >> sh) & 1u64) == 0u64) by (bit_vector);
        }
        let (nv_hi, nv_lo) = spec_ghash_shift_v(v_hi, v_lo);
        lemma_ghash_mul_from_zero_left(nv_hi, nv_lo, i + 1);
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    }
}

/// Theorem: `0 * H == 0` in `GF(2^128)` GHASH multiplication.
pub proof fn lemma_ghash_mul_zero_left(h_hi: u64, h_lo: u64)
    ensures
        spec_ghash_mul(0u64, 0u64, h_hi, h_lo) == (0u64, 0u64),
{
    lemma_ghash_mul_from_zero_left(h_hi, h_lo, 0);
}

proof fn lemma_ghash_mul_from_xor_left(
    x1_hi: u64,
    x1_lo: u64,
    x2_hi: u64,
    x2_lo: u64,
    v_hi: u64,
    v_lo: u64,
    i: nat,
)
    requires
        i <= 128,
    ensures
        ({
            let r1 = spec_ghash_mul_from(x1_hi, x1_lo, v_hi, v_lo, i);
            let r2 = spec_ghash_mul_from(x2_hi, x2_lo, v_hi, v_lo, i);
            spec_ghash_mul_from(x1_hi ^ x2_hi, x1_lo ^ x2_lo, v_hi, v_lo, i)
                == (r1.0 ^ r2.0, r1.1 ^ r2.1)
        }),
    decreases 128 - i,
{
    if i == 128 {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    } else {
        if i < 64 {
            let sh = (63 - i) as u64;
            assert(((((x1_hi ^ x2_hi) >> sh) & 1u64) != 0u64)
                <==> ((((x1_hi >> sh) & 1u64) != 0u64) != (((x2_hi >> sh) & 1u64) != 0u64)))
                by (bit_vector);
        } else {
            let sh = (127 - i) as u64;
            assert(((((x1_lo ^ x2_lo) >> sh) & 1u64) != 0u64)
                <==> ((((x1_lo >> sh) & 1u64) != 0u64) != (((x2_lo >> sh) & 1u64) != 0u64)))
                by (bit_vector);
        }
        let (nv_hi, nv_lo) = spec_ghash_shift_v(v_hi, v_lo);
        lemma_ghash_mul_from_xor_left(x1_hi, x1_lo, x2_hi, x2_lo, nv_hi, nv_lo, i + 1);
        let b1 = spec_ghash_bit(x1_hi, x1_lo, i) != 0u64;
        let b2 = spec_ghash_bit(x2_hi, x2_lo, i) != 0u64;
        let t1_hi: u64 = if b1 { v_hi } else { 0u64 };
        let t2_hi: u64 = if b2 { v_hi } else { 0u64 };
        let t12_hi: u64 = if b1 != b2 { v_hi } else { 0u64 };
        let t1_lo: u64 = if b1 { v_lo } else { 0u64 };
        let t2_lo: u64 = if b2 { v_lo } else { 0u64 };
        let t12_lo: u64 = if b1 != b2 { v_lo } else { 0u64 };
        let (r1_hi, r1_lo) = spec_ghash_mul_from(x1_hi, x1_lo, nv_hi, nv_lo, i + 1);
        let (r2_hi, r2_lo) = spec_ghash_mul_from(x2_hi, x2_lo, nv_hi, nv_lo, i + 1);
        assert(
            ((v_hi ^ v_hi) == 0u64)
            && ((v_hi ^ 0u64) == v_hi)
            && ((0u64 ^ v_hi) == v_hi)
            && ((0u64 ^ 0u64) == 0u64)
            && ((v_lo ^ v_lo) == 0u64)
            && ((v_lo ^ 0u64) == v_lo)
            && ((0u64 ^ v_lo) == v_lo)
        ) by (bit_vector);
        assert(t12_hi == (t1_hi ^ t2_hi));
        assert(t12_lo == (t1_lo ^ t2_lo));
        assert(((t1_hi ^ t2_hi) ^ (r1_hi ^ r2_hi)) == ((t1_hi ^ r1_hi) ^ (t2_hi ^ r2_hi)))
            by (bit_vector);
        assert(((t1_lo ^ t2_lo) ^ (r1_lo ^ r2_lo)) == ((t1_lo ^ r1_lo) ^ (t2_lo ^ r2_lo)))
            by (bit_vector);
    }
}

/// Theorem: `GF(2^128)` GHASH multiplication is `F_2`-linear in its left operand:
/// `(X_1 ^ X_2) * H == (X_1 * H) ^ (X_2 * H)`.
pub proof fn lemma_ghash_mul_xor_left(
    x1_hi: u64,
    x1_lo: u64,
    x2_hi: u64,
    x2_lo: u64,
    h_hi: u64,
    h_lo: u64,
)
    ensures
        ({
            let r1 = spec_ghash_mul(x1_hi, x1_lo, h_hi, h_lo);
            let r2 = spec_ghash_mul(x2_hi, x2_lo, h_hi, h_lo);
            spec_ghash_mul(x1_hi ^ x2_hi, x1_lo ^ x2_lo, h_hi, h_lo)
                == (r1.0 ^ r2.0, r1.1 ^ r2.1)
        }),
{
    lemma_ghash_mul_from_xor_left(x1_hi, x1_lo, x2_hi, x2_lo, h_hi, h_lo, 0);
}

/// Constant-time GF(2^128) multiplication for GHASH (`NIST SP 800-38D` §6.3).
#[inline(never)]
pub fn ghash_mul(x_hi: u64, x_lo: u64, h_hi: u64, h_lo: u64) -> (res: (u64, u64))
    ensures
        res == spec_ghash_mul(x_hi, x_lo, h_hi, h_lo),
{
    let mut z_hi: u64 = 0;
    let mut z_lo: u64 = 0;
    let mut v_hi: u64 = h_hi;
    let mut v_lo: u64 = h_lo;
    proof {
        let init_rem = spec_ghash_mul_from(x_hi, x_lo, h_hi, h_lo, 0);
        let r0 = init_rem.0;
        let r1 = init_rem.1;
        assert((0u64 ^ r0) == r0 && (0u64 ^ r1) == r1) by (bit_vector);
    }

    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            ({
                let (rem_hi, rem_lo) = spec_ghash_mul_from(x_hi, x_lo, v_hi, v_lo, i as nat);
                (z_hi ^ rem_hi, z_lo ^ rem_lo) == spec_ghash_mul(x_hi, x_lo, h_hi, h_lo)
            }),
        decreases 128 - i,
    {
        let bit_raw: u64 = if i < 64 {
            let sh = (63 - i) as u64;
            x_hi >> sh
        } else {
            let sh = (127 - i) as u64;
            x_lo >> sh
        };
        let bit: u64 = bit_raw & 1;
        assert(bit <= 1u64) by (bit_vector)
            requires
                bit == (bit_raw & 1u64),
        ;
        let prev_zhi = z_hi;
        let prev_zlo = z_lo;
        let prev_vhi = v_hi;
        let prev_vlo = v_lo;
        let bit_b: u64 = ct_barrier_u64(bit);
        let bit_mask: u64 = ct_barrier_u64(0xffff_ffff_ffff_ffffu64 * bit_b);
        let term_hi: u64 = prev_vhi & bit_mask;
        let term_lo: u64 = prev_vlo & bit_mask;
        assert(
            (bit == 0u64 ==> (term_hi == 0u64 && term_lo == 0u64))
                && (bit == 1u64 ==> (term_hi == prev_vhi && term_lo == prev_vlo))
        ) by (bit_vector)
            requires
                bit <= 1u64,
                bit_mask == mul(0xffff_ffff_ffff_ffffu64, bit),
                term_hi == (prev_vhi & bit_mask),
                term_lo == (prev_vlo & bit_mask),
        ;
        z_hi = prev_zhi ^ term_hi;
        z_lo = prev_zlo ^ term_lo;

        let lsb: u64 = prev_vlo & 1;
        assert(lsb <= 1u64) by (bit_vector)
            requires
                lsb == (prev_vlo & 1u64),
        ;
        let lsb_b: u64 = ct_barrier_u64(lsb);
        let lsb_e1: u64 = ct_barrier_u64(lsb_b * 0xe1u64);
        assert(lsb_e1 <= 0xe1u64) by (bit_vector)
            requires
                lsb <= 1u64,
                lsb_e1 == mul(lsb, 0xe1u64),
        ;
        let poly_mask: u64 = ct_barrier_u64(lsb_e1 << 56);
        assert(
            (lsb == 0u64 ==> poly_mask == 0u64)
                && (lsb == 1u64 ==> poly_mask == 0xe100_0000_0000_0000u64)
        ) by (bit_vector)
            requires
                lsb <= 1u64,
                lsb_e1 == mul(lsb, 0xe1u64),
                poly_mask == (lsb_e1 << 56u64),
        ;
        v_lo = (prev_vlo >> 1) | ((prev_vhi & 1) << 63);
        v_hi = (prev_vhi >> 1) ^ poly_mask;
        proof {
            assert(bit == spec_ghash_bit(x_hi, x_lo, i as nat));
            assert(
                ((bit == 1u64) <==> (bit != 0u64))
                && ((lsb == 1u64) <==> ((prev_vlo & 1u64) != 0u64))
                && (((prev_vhi >> 1u64) ^ 0u64) == (prev_vhi >> 1u64))
            ) by (bit_vector)
                requires
                    bit <= 1u64,
                    lsb == (prev_vlo & 1u64),
            ;
            assert((v_hi, v_lo) == spec_ghash_shift_v(prev_vhi, prev_vlo));
            let (rest_hi, rest_lo) = spec_ghash_mul_from(x_hi, x_lo, v_hi, v_lo, (i + 1) as nat);
            assert(((prev_zhi ^ term_hi) ^ rest_hi) == (prev_zhi ^ (term_hi ^ rest_hi)))
                by (bit_vector);
            assert(((prev_zlo ^ term_lo) ^ rest_lo) == (prev_zlo ^ (term_lo ^ rest_lo)))
                by (bit_vector);
        }
        i += 1;
    }
    proof {
        assert((z_hi ^ 0u64) == z_hi && (z_lo ^ 0u64) == z_lo) by (bit_vector);
    }
    (z_hi, z_lo)
}

pub open spec fn spec_ghash_update_from(
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    data: Seq<u8>,
    pos: nat,
) -> (u64, u64)
    decreases (data.len() - pos),
{
    if pos >= data.len() {
        (y_hi, y_lo)
    } else if data.len() - pos >= 16 {
        let p = pos as int;
        let b_hi = spec_read_u64_be(data, p);
        let b_lo = spec_read_u64_be(data, p + 8);
        let (nh, nl) = spec_ghash_mul(y_hi ^ b_hi, y_lo ^ b_lo, h_hi, h_lo);
        spec_ghash_update_from(nh, nl, h_hi, h_lo, data, pos + 16)
    } else {
        let rem = (data.len() - pos) as int;
        let pad = Seq::new(16, |k: int| if k < rem { data[(pos as int) + k] } else { 0u8 });
        let b_hi = spec_read_u64_be(pad, 0);
        let b_lo = spec_read_u64_be(pad, 8);
        spec_ghash_mul(y_hi ^ b_hi, y_lo ^ b_lo, h_hi, h_lo)
    }
}

pub open spec fn spec_ghash_update_padded(
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    data: Seq<u8>,
) -> (u64, u64) {
    spec_ghash_update_from(y_hi, y_lo, h_hi, h_lo, data, 0)
}

proof fn lemma_ghash_update_from_tail(
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    a: Seq<u8>,
    b: Seq<u8>,
    pos: nat,
)
    requires
        pos >= a.len(),
    ensures
        spec_ghash_update_from(y_hi, y_lo, h_hi, h_lo, a + b, pos)
            == spec_ghash_update_from(y_hi, y_lo, h_hi, h_lo, b, (pos - a.len()) as nat),
    decreases (a + b).len() - pos,
{
    let ab = a + b;
    let bpos = (pos - a.len()) as nat;
    if pos >= ab.len() {
        assert(bpos >= b.len());
    } else if ab.len() - pos >= 16 {
        assert(b.len() - bpos >= 16);
        let p = pos as int;
        let bp = bpos as int;
        assert forall|k: int| 0 <= k < 16 implies #[trigger] ab[p + k] == b[bp + k] by {};
        let b_hi = spec_read_u64_be(ab, p);
        let b_lo = spec_read_u64_be(ab, p + 8);
        assert(b_hi == spec_read_u64_be(b, bp));
        assert(b_lo == spec_read_u64_be(b, bp + 8));
        let (nh, nl) = spec_ghash_mul(y_hi ^ b_hi, y_lo ^ b_lo, h_hi, h_lo);
        lemma_ghash_update_from_tail(nh, nl, h_hi, h_lo, a, b, pos + 16);
    } else {
        let rem = (ab.len() - pos) as int;
        assert(rem == (b.len() - bpos) as int);
        let pad_ab = Seq::new(16, |k: int| if k < rem { ab[(pos as int) + k] } else { 0u8 });
        let pad_b = Seq::new(16, |k: int| if k < rem { b[(bpos as int) + k] } else { 0u8 });
        assert(pad_ab =~= pad_b);
    }
}

proof fn lemma_ghash_update_from_split_16(
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    a: Seq<u8>,
    b: Seq<u8>,
    pos: nat,
)
    requires
        a.len() % 16 == 0,
        pos <= a.len(),
        pos % 16 == 0,
    ensures
        ({
            let (m_hi, m_lo) = spec_ghash_update_from(y_hi, y_lo, h_hi, h_lo, a, pos);
            spec_ghash_update_from(y_hi, y_lo, h_hi, h_lo, a + b, pos)
                == spec_ghash_update_padded(m_hi, m_lo, h_hi, h_lo, b)
        }),
    decreases a.len() - pos,
{
    if pos == a.len() {
        lemma_ghash_update_from_tail(y_hi, y_lo, h_hi, h_lo, a, b, pos);
    } else {
        assert(a.len() - pos >= 16);
        let ab = a + b;
        assert(ab.len() - pos >= 16);
        let p = pos as int;
        assert forall|k: int| 0 <= k < 16 implies #[trigger] ab[p + k] == a[p + k] by {};
        let b_hi = spec_read_u64_be(a, p);
        let b_lo = spec_read_u64_be(a, p + 8);
        assert(spec_read_u64_be(ab, p) == b_hi);
        assert(spec_read_u64_be(ab, p + 8) == b_lo);
        let (nh, nl) = spec_ghash_mul(y_hi ^ b_hi, y_lo ^ b_lo, h_hi, h_lo);
        lemma_ghash_update_from_split_16(nh, nl, h_hi, h_lo, a, b, pos + 16);
    }
}

/// Theorem: `spec_ghash_update_padded` splits cleanly at any 16-byte-aligned prefix `a`.
pub proof fn lemma_ghash_update_padded_split_16(
    y_hi: u64,
    y_lo: u64,
    h_hi: u64,
    h_lo: u64,
    a: Seq<u8>,
    b: Seq<u8>,
)
    requires
        a.len() % 16 == 0,
    ensures
        ({
            let (m_hi, m_lo) = spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, a);
            spec_ghash_update_padded(y_hi, y_lo, h_hi, h_lo, a + b)
                == spec_ghash_update_padded(m_hi, m_lo, h_hi, h_lo, b)
        }),
{
    lemma_ghash_update_from_split_16(y_hi, y_lo, h_hi, h_lo, a, b, 0);
}

pub fn ghash_update_padded(
    y_hi: &mut u64,
    y_lo: &mut u64,
    h_hi: u64,
    h_lo: u64,
    data: &[u8],
)
    ensures
        (*final(y_hi), *final(y_lo))
            == spec_ghash_update_padded(*old(y_hi), *old(y_lo), h_hi, h_lo, data@),
{
    let n = data.len();
    let mut pos: usize = 0;
    while n - pos >= 16
        invariant
            0 <= pos <= n,
            n == data@.len(),
            spec_ghash_update_from(*y_hi, *y_lo, h_hi, h_lo, data@, pos as nat)
                == spec_ghash_update_from(*old(y_hi), *old(y_lo), h_hi, h_lo, data@, 0),
        decreases n - pos,
    {
        let b_hi = read_u64_be(data, pos);
        let b_lo = read_u64_be(data, pos + 8);
        let (nh, nl) = ghash_mul(*y_hi ^ b_hi, *y_lo ^ b_lo, h_hi, h_lo);
        *y_hi = nh;
        *y_lo = nl;
        pos = pos + 16;
    }
    let rem = n - pos;
    if rem > 0 {
        let mut pad = [0u8; 16];
        let mut i: usize = 0;
        while i < rem
            invariant
                0 <= i <= rem,
                rem < 16,
                pos + rem == n,
                n == data@.len(),
                forall|k: int| 0 <= k < i ==> pad@[k] == data@[pos + k],
                forall|k: int| i <= k < 16 ==> pad@[k] == 0u8,
            decreases rem - i,
        {
            pad[i] = data[pos + i];
            i += 1;
        }
        proof {
            assert(pad@ =~= Seq::new(16, |k: int| if k < (rem as int) { data@[(pos as int) + k] } else { 0u8 }));
        }
        let b_hi = read_u64_be(&pad, 0);
        let b_lo = read_u64_be(&pad, 8);
        let (nh, nl) = ghash_mul(*y_hi ^ b_hi, *y_lo ^ b_lo, h_hi, h_lo);
        *y_hi = nh;
        *y_lo = nl;
    }
}

pub open spec fn spec_aes128_ctr_block(nonce: Seq<u8>, ctr: u32) -> Seq<u8> {
    Seq::new(16, |k: int|
        if k < 12 {
            nonce[k]
        } else if k == 12 {
            ((ctr >> 24u32) & 0xffu32) as u8
        } else if k == 13 {
            ((ctr >> 16u32) & 0xffu32) as u8
        } else if k == 14 {
            ((ctr >> 8u32) & 0xffu32) as u8
        } else {
            (ctr & 0xffu32) as u8
        }
    )
}

pub open spec fn spec_aes128_ctr_stream_byte(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    initial_ctr: u32,
    byte_idx: int,
) -> u8 {
    let ctr = spec_u32_wrapping_add(initial_ctr, byte_idx / 16);
    let cb = spec_aes128_ctr_block(nonce, ctr);
    spec_aes128_encrypt_block(rk, cb)[byte_idx % 16]
}

/// Theorem: Shifting the AES-128-CTR stream index by `16 * blk_off` bytes equals advancing
/// `base_ctr` by `blk_off` blocks (when `base_ctr + blk_off <= u32::MAX`).
pub proof fn lemma_aes128_ctr_stream_offset_blocks(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    base_ctr: u32,
    blk_off: nat,
    j: nat,
)
    requires
        base_ctr as int + blk_off as int <= u32::MAX as int,
    ensures
        spec_aes128_ctr_stream_byte(rk, nonce, base_ctr, 16 * (blk_off as int) + (j as int))
            == spec_aes128_ctr_stream_byte(
                rk,
                nonce,
                ((base_ctr as int) + (blk_off as int)) as u32,
                j as int,
            ),
{
    let idx = 16 * (blk_off as int) + (j as int);
    assert(idx / 16 == (blk_off as int) + (j as int) / 16);
    assert(idx % 16 == (j as int) % 16);
    let c2 = ((base_ctr as int) + (blk_off as int)) as u32;
    assert(spec_u32_wrapping_add(base_ctr, idx / 16) == spec_u32_wrapping_add(c2, (j as int) / 16));
}

/// Round-trip involution proof for AES-128-CTR stream XOR: encrypting then decrypting
/// with the same `(rk, nonce, initial_ctr)` recovers `plaintext` byte-for-byte.
pub proof fn lemma_aes128_ctr_xor_involution(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    initial_ctr: u32,
    plaintext: Seq<u8>,
    ciphertext: Seq<u8>,
    decrypted: Seq<u8>,
)
    requires
        ciphertext.len() >= plaintext.len(),
        decrypted.len() >= plaintext.len(),
        forall|k: int|
            0 <= k < plaintext.len()
                ==> #[trigger] ciphertext[k]
                    == (plaintext[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, initial_ctr, k)),
        forall|k: int|
            0 <= k < plaintext.len()
                ==> #[trigger] decrypted[k]
                    == (ciphertext[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, initial_ctr, k)),
    ensures
        forall|k: int| 0 <= k < plaintext.len() ==> decrypted[k] == plaintext[k],
        decrypted.subrange(0, plaintext.len() as int) == plaintext,
{
    assert forall|k: int| 0 <= k < plaintext.len() implies decrypted[k] == plaintext[k] by {
        let s = spec_aes128_ctr_stream_byte(rk, nonce, initial_ctr, k);
        assert(ciphertext[k] == (plaintext[k] ^ s));
        assert(decrypted[k] == (ciphertext[k] ^ s));
        lemma_u8_xor_self_cancel(plaintext[k], s);
    };
    assert(decrypted.subrange(0, plaintext.len() as int) =~= plaintext);
}

pub fn aes128_ctr_xor(
    rk: &[u8; 176],
    nonce: &[u8; 12],
    initial_ctr: u32,
    input: &[u8],
    output: &mut [u8],
)
    requires
        input@.len() <= old(output)@.len(),
        input@.len() <= 0x1000_0000,
    ensures
        final(output)@.len() == old(output)@.len(),
        forall|k: int|
            0 <= k < input@.len()
                ==> #[trigger] final(output)@[k]
                    == (input@[k] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, initial_ctr, k)),
        forall|k: int|
            input@.len() <= k < final(output)@.len() ==> final(output)@[k] == old(output)@[k],
{
    let mut cb = [0u8; 16];
    let mut k: usize = 0;
    while k < 12
        invariant
            0 <= k <= 12,
            forall|j: int| 0 <= j < k ==> cb@[j] == nonce@[j],
        decreases 12 - k,
    {
        cb[k] = nonce[k];
        k += 1;
    }

    let n = input.len();
    let mut pos: usize = 0;
    let mut ctr: u32 = initial_ctr;
    while pos < n
        invariant
            0 <= pos <= n,
            n == input@.len(),
            n <= output@.len(),
            output@.len() == old(output)@.len(),
            forall|j: int| 0 <= j < 12 ==> cb@[j] == nonce@[j],
            pos < n ==> pos % 16 == 0,
            pos < n ==> ctr == spec_u32_wrapping_add(initial_ctr, (pos as int) / 16),
            forall|j: int|
                0 <= j < pos
                    ==> #[trigger] output@[j]
                        == (input@[j] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, initial_ctr, j)),
            forall|j: int|
                pos <= j < output@.len() ==> output@[j] == old(output)@[j],
        decreases n - pos,
    {
        let cur_ctr = ctr;
        cb[12] = ((cur_ctr >> 24) & 0xff) as u8;
        cb[13] = ((cur_ctr >> 16) & 0xff) as u8;
        cb[14] = ((cur_ctr >> 8) & 0xff) as u8;
        cb[15] = (cur_ctr & 0xff) as u8;
        ctr = u32_add(cur_ctr, 1);
        proof {
            assert(cb@ =~= spec_aes128_ctr_block(nonce@, cur_ctr));
        }

        let mut ks = aes128_encrypt_block(rk, &cb);
        let rem = n - pos;
        let chunk = if rem < 16 { rem } else { 16 };
        let mut i: usize = 0;
        while i < chunk
            invariant
                0 <= i <= chunk,
                chunk <= 16,
                pos + chunk <= n,
                pos % 16 == 0,
                cur_ctr == spec_u32_wrapping_add(initial_ctr, (pos as int) / 16),
                ks@ == spec_aes128_encrypt_block(rk@, spec_aes128_ctr_block(nonce@, cur_ctr)),
                n == input@.len(),
                n <= output@.len(),
                output@.len() == old(output)@.len(),
                forall|j: int|
                    0 <= j < pos + i
                        ==> #[trigger] output@[j]
                            == (input@[j] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, initial_ctr, j)),
                forall|j: int|
                    pos + i <= j < output@.len() ==> output@[j] == old(output)@[j],
            decreases chunk - i,
        {
            output[pos + i] = input[pos + i] ^ ks[i];
            proof {
                let idx = (pos + i) as int;
                assert(idx / 16 == (pos as int) / 16);
                assert(idx % 16 == i as int);
            }
            i += 1;
        }
        zeroize_16(&mut ks);
        proof {
            if pos + chunk < n {
                assert(chunk == 16);
                assert(((pos + 16) as int) / 16 == (pos as int) / 16 + 1);
                let x = (initial_ctr as int) + (pos as int) / 16;
                assert((((x % 0x1_0000_0000) + 1) % 0x1_0000_0000) == ((x + 1) % 0x1_0000_0000));
            }
        }
        pos = pos + chunk;
    }
    zeroize_16(&mut cb);
}

#[verifier::opaque]
pub open spec fn spec_aes128_gcm_tag(
    rk: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
) -> Seq<u8> {
    let zero_block = Seq::new(16, |_k: int| 0u8);
    let h_block = spec_aes128_encrypt_block(rk, zero_block);
    let h_hi = spec_read_u64_be(h_block, 0);
    let h_lo = spec_read_u64_be(h_block, 8);

    let (y1_hi, y1_lo) = spec_ghash_update_padded(0u64, 0u64, h_hi, h_lo, aad);
    let (y2_hi, y2_lo) = spec_ghash_update_padded(y1_hi, y1_lo, h_hi, h_lo, ciphertext);

    let aad_bits: u64 = ((aad.len() as u64) & 0x1fff_ffff_ffff_ffffu64) << 3u64;
    let ct_bits: u64 = ((ciphertext.len() as u64) & 0x1fff_ffff_ffff_ffffu64) << 3u64;
    let (nh, nl) = spec_ghash_mul(y2_hi ^ aad_bits, y2_lo ^ ct_bits, h_hi, h_lo);

    let j0 = Seq::new(16, |k: int| if k < 12 { nonce[k] } else if k < 15 { 0u8 } else { 1u8 });
    let s_block = spec_aes128_encrypt_block(rk, j0);
    let s_hi = spec_read_u64_be(s_block, 0);
    let s_lo = spec_read_u64_be(s_block, 8);

    let t_hi = nh ^ s_hi;
    let t_lo = nl ^ s_lo;
    Seq::new(16, |k: int| if k < 8 { spec_u64_be_byte(t_hi, k) } else { spec_u64_be_byte(t_lo, k - 8) })
}

/// @ct_contract(id = AeadAes128GcmTag, secret(rk, nonce, aad, ciphertext), len(aad = 0..=64, ciphertext = 0..=16640))
pub fn aes128_gcm_compute_tag(
    rk: &[u8; 176],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
) -> (tag: [u8; 16])
    ensures
        tag@ == spec_aes128_gcm_tag(rk@, nonce@, aad@, ciphertext@),
{
    let zero_block = [0u8; 16];
    proof {
        assert(zero_block@ =~= Seq::new(16, |_k: int| 0u8));
    }
    let aad_bits: u64 = ((aad.len() as u64) & 0x1fff_ffff_ffff_ffffu64) << 3;
    let ct_bits: u64 = ((ciphertext.len() as u64) & 0x1fff_ffff_ffff_ffffu64) << 3;

    if has_aes_gcm_vex() {
        let zero_nonce = [0u8; 12];
        let mut h_block = [0u8; 16];
        aes128_ctr_xor_aesni(rk, &zero_nonce, 0, &zero_block, &mut h_block);
        proof {
            let exp_h = spec_aes128_encrypt_block(rk@, zero_block@);
            lemma_aes128_encrypt_block_len(rk@, zero_block@);
            assert(
                ((0u32 >> 24u32) & 0xffu32) == 0u32
                && ((0u32 >> 16u32) & 0xffu32) == 0u32
                && ((0u32 >> 8u32) & 0xffu32) == 0u32
                && (0u32 & 0xffu32) == 0u32
            ) by (bit_vector);
            assert(spec_aes128_ctr_block(zero_nonce@, 0) =~= zero_block@);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] h_block@[k] == exp_h[k] by {
                lemma_zero_xor_u8(spec_aes128_ctr_stream_byte(rk@, zero_nonce@, 0, k));
                assert(k / 16 == 0 && k % 16 == k);
                assert(spec_u32_wrapping_add(0u32, 0) == 0u32);
            };
            assert(h_block@ =~= exp_h);
        }
        let ghost h_hi = spec_read_u64_be(h_block@, 0);
        let ghost h_lo = spec_read_u64_be(h_block@, 8);

        let mut y_bytes = [0u8; 16];
        proof {
            lemma_u64_be_byte_zero();
            let zb = Seq::new(16, |k: int|
                if k < 8 { spec_u64_be_byte(0u64, k) } else { spec_u64_be_byte(0u64, k - 8) });
            assert(y_bytes@ =~= zb);
            lemma_read_u64_be_write_u64_be(0u64, 0u64);
            assert(spec_read_u64_be(y_bytes@, 0) == 0u64 && spec_read_u64_be(y_bytes@, 8) == 0u64);
        }
        ghash_update_padded_pclmul(&h_block, &mut y_bytes, aad);
        let ghost y1_hi = spec_read_u64_be(y_bytes@, 0);
        let ghost y1_lo = spec_read_u64_be(y_bytes@, 8);
        ghash_update_padded_pclmul(&h_block, &mut y_bytes, ciphertext);
        let ghost y2_hi = spec_read_u64_be(y_bytes@, 0);
        let ghost y2_lo = spec_read_u64_be(y_bytes@, 8);

        let mut lens = [0u8; 16];
        write_u64_be(&mut lens, 0, aad_bits);
        write_u64_be(&mut lens, 8, ct_bits);
        proof {
            assert(lens@ =~= Seq::new(16, |k: int|
                if k < 8 { spec_u64_be_byte(aad_bits, k) } else { spec_u64_be_byte(ct_bits, k - 8) }));
            lemma_read_u64_be_write_u64_be(aad_bits, ct_bits);
            assert(spec_read_u64_be(lens@, 0) == aad_bits);
            assert(spec_read_u64_be(lens@, 8) == ct_bits);
        }
        ghash_update_padded_pclmul(&h_block, &mut y_bytes, &lens);
        zeroize_16(&mut h_block);
        let nh = read_u64_be(&y_bytes, 0);
        let nl = read_u64_be(&y_bytes, 8);
        zeroize_16(&mut y_bytes);
        proof {
            assert(spec_ghash_update_padded(y2_hi, y2_lo, h_hi, h_lo, lens@)
                == spec_ghash_mul(y2_hi ^ aad_bits, y2_lo ^ ct_bits, h_hi, h_lo)) by {
                reveal_with_fuel(spec_ghash_update_from, 2);
                assert(lens@.len() == 16);
            };
        }

        let mut s_block = [0u8; 16];
        aes128_ctr_xor_aesni(rk, nonce, 1, &zero_block, &mut s_block);
        proof {
            let j0 = Seq::new(16, |k: int| if k < 12 { nonce@[k] } else if k < 15 { 0u8 } else { 1u8 });
            let exp_s = spec_aes128_encrypt_block(rk@, j0);
            lemma_aes128_encrypt_block_len(rk@, j0);
            assert(
                ((1u32 >> 24u32) & 0xffu32) == 0u32
                && ((1u32 >> 16u32) & 0xffu32) == 0u32
                && ((1u32 >> 8u32) & 0xffu32) == 0u32
                && (1u32 & 0xffu32) == 1u32
            ) by (bit_vector);
            assert(spec_aes128_ctr_block(nonce@, 1) =~= j0);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] s_block@[k] == exp_s[k] by {
                lemma_zero_xor_u8(spec_aes128_ctr_stream_byte(rk@, nonce@, 1, k));
                assert(k / 16 == 0 && k % 16 == k);
                assert(spec_u32_wrapping_add(1u32, 0) == 1u32);
            };
            assert(s_block@ =~= exp_s);
        }
        let s_hi = read_u64_be(&s_block, 0);
        let s_lo = read_u64_be(&s_block, 8);
        zeroize_16(&mut s_block);

        let mut tag = [0u8; 16];
        write_u64_be(&mut tag, 0, nh ^ s_hi);
        write_u64_be(&mut tag, 8, nl ^ s_lo);
        proof {
            reveal(spec_aes128_gcm_tag);
            let t_hi = nh ^ s_hi;
            let t_lo = nl ^ s_lo;
            assert(tag@ =~= Seq::new(16, |k: int| if k < 8 { spec_u64_be_byte(t_hi, k) } else { spec_u64_be_byte(t_lo, k - 8) }));
        }
        return tag;
    }

    let mut h_block = aes128_encrypt_block(rk, &zero_block);
    let h_hi = read_u64_be(&h_block, 0);
    let h_lo = read_u64_be(&h_block, 8);
    zeroize_16(&mut h_block);

    let mut y_hi: u64 = 0;
    let mut y_lo: u64 = 0;
    ghash_update_padded(&mut y_hi, &mut y_lo, h_hi, h_lo, aad);
    ghash_update_padded(&mut y_hi, &mut y_lo, h_hi, h_lo, ciphertext);

    let (nh, nl) = ghash_mul(y_hi ^ aad_bits, y_lo ^ ct_bits, h_hi, h_lo);

    let mut j0 = [0u8; 16];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|k: int| 0 <= k < i ==> j0@[k] == nonce@[k],
            forall|k: int| i <= k < 16 ==> j0@[k] == 0u8,
        decreases 12 - i,
    {
        j0[i] = nonce[i];
        i += 1;
    }
    j0[15] = 1;
    proof {
        assert(j0@ =~= Seq::new(16, |k: int| if k < 12 { nonce@[k] } else if k < 15 { 0u8 } else { 1u8 }));
    }
    let mut s_block = aes128_encrypt_block(rk, &j0);
    zeroize_16(&mut j0);
    let s_hi = read_u64_be(&s_block, 0);
    let s_lo = read_u64_be(&s_block, 8);
    zeroize_16(&mut s_block);

    let mut tag = [0u8; 16];
    write_u64_be(&mut tag, 0, nh ^ s_hi);
    write_u64_be(&mut tag, 8, nl ^ s_lo);
    proof {
        reveal(spec_aes128_gcm_tag);
        let t_hi = nh ^ s_hi;
        let t_lo = nl ^ s_lo;
        assert(tag@ =~= Seq::new(16, |k: int| if k < 8 { spec_u64_be_byte(t_hi, k) } else { spec_u64_be_byte(t_lo, k - 8) }));
    }
    tag
}

#[inline(always)]
fn copy_tail_in(
    plaintext: &[u8],
    bulk_len: usize,
    plen: usize,
    tail_in: &mut [u8; 64],
    rem: usize,
)
    requires
        rem < 64,
        bulk_len + rem == plen,
        plen <= 0x1000_0000,
        plen == plaintext@.len(),
    ensures
        forall|j: int| 0 <= j < rem ==> #[trigger] final(tail_in)@[j] == plaintext@[bulk_len + j],
{
    let mut t: usize = 0;
    let mut pos: usize = bulk_len;
    while t < 64
        invariant
            0 <= t <= 64,
            rem < 64,
            bulk_len + rem == plen,
            plen <= 0x1000_0000,
            pos == bulk_len + t,
            plen == plaintext@.len(),
            forall|j: int|
                0 <= j < t && j < rem ==> #[trigger] tail_in@[j] == plaintext@[bulk_len + j],
        decreases 64 - t,
    {
        if t < rem && pos < plen {
            tail_in[t] = plaintext[pos];
        }
        t += 1;
        pos += 1;
    }
}

#[inline(always)]
fn copy_tail_bytes(
    out: &mut [u8],
    bulk_len: usize,
    plen: usize,
    tail_out: &[u8; 64],
    rem: usize,
)
    requires
        rem < 64,
        bulk_len + rem == plen,
        plen <= 0x1000_0000,
        plen <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|k: int| 0 <= k < bulk_len ==> #[trigger] final(out)@[k] == old(out)@[k],
        forall|j: int| 0 <= j < rem ==> final(out)@[bulk_len + j] == #[trigger] tail_out@[j],
{
    let mut t: usize = 0;
    let mut pos: usize = bulk_len;
    while t < 64
        invariant
            0 <= t <= 64,
            rem < 64,
            bulk_len + rem == plen,
            plen <= 0x1000_0000,
            pos == bulk_len + t,
            plen <= out@.len(),
            out@.len() == old(out)@.len(),
            forall|k: int| 0 <= k < bulk_len ==> #[trigger] out@[k] == old(out)@[k],
            forall|j: int|
                0 <= j < t && j < rem ==> out@[bulk_len + j] == #[trigger] tail_out@[j],
        decreases 64 - t,
    {
        if t < rem && pos < plen {
            out[pos] = tail_out[t];
        }
        t += 1;
        pos += 1;
    }
}

#[verifier::spinoff_prover]
#[inline(always)]
fn aes128_gcm_encrypt_payload_vex(
    rk: &[u8; 176],
    nonce: &[u8; 12],
    h_block: &[u8; 16],
    y_bytes: &mut [u8; 16],
    plaintext: &[u8],
    out: &mut [u8],
)
    requires
        plaintext@.len() <= 0x1000_0000,
        plaintext@.len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|k: int|
            0 <= k < plaintext@.len()
                ==> #[trigger] final(out)@[k]
                    == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, 2, k)),
        (spec_read_u64_be(final(y_bytes)@, 0), spec_read_u64_be(final(y_bytes)@, 8))
            == spec_ghash_update_padded(
                spec_read_u64_be(old(y_bytes)@, 0),
                spec_read_u64_be(old(y_bytes)@, 8),
                spec_read_u64_be(h_block@, 0),
                spec_read_u64_be(h_block@, 8),
                final(out)@.subrange(0, plaintext@.len() as int),
            ),
{
    let plen = plaintext.len();
    let ghost h_hi = spec_read_u64_be(h_block@, 0);
    let ghost h_lo = spec_read_u64_be(h_block@, 8);
    let ghost y1_hi = spec_read_u64_be(y_bytes@, 0);
    let ghost y1_lo = spec_read_u64_be(y_bytes@, 8);

    let rem: usize = plen % 64;
    let bulk_len: usize = plen - rem;
    proof {
        assert(bulk_len == (plen / 64) * 64);
        assert(bulk_len % 64 == 0 && bulk_len % 16 == 0);
        assert(plen >= 64 <==> bulk_len > 0);
    }
    if plen >= 64 {
        aes128_ctr_ghash_stitched_aesni(
            rk,
            nonce,
            h_block,
            y_bytes,
            &plaintext[..bulk_len],
            out,
        );
    }
    let ghost ct_bulk = out@.subrange(0, bulk_len as int);
    let ghost y_mid_hi = spec_read_u64_be(y_bytes@, 0);
    let ghost y_mid_lo = spec_read_u64_be(y_bytes@, 8);
    proof {
        assert(ct_bulk.len() == bulk_len as int && ct_bulk.len() % 16 == 0);
        if bulk_len == 0 {
            assert(ct_bulk =~= Seq::<u8>::empty());
            assert(spec_ghash_update_padded(y1_hi, y1_lo, h_hi, h_lo, ct_bulk) == (y1_hi, y1_lo));
        }
        assert((y_mid_hi, y_mid_lo) == spec_ghash_update_padded(y1_hi, y1_lo, h_hi, h_lo, ct_bulk));
    }

    if rem > 0 {
        let tail_ctr: u32 = 2u32 + (bulk_len / 16) as u32;
        let mut tail_in = [0u8; 64];
        copy_tail_in(plaintext, bulk_len, plen, &mut tail_in, rem);
        let mut tail_out = [0u8; 64];
        aes128_ctr_xor_aesni(
            rk,
            nonce,
            tail_ctr,
            &tail_in[..rem],
            &mut tail_out[..rem],
        );
        zeroize_64(&mut tail_in);
        ghash_update_padded_pclmul(h_block, y_bytes, &tail_out[..rem]);
        let ghost ct_tail = tail_out@.subrange(0, rem as int);
        copy_tail_bytes(out, bulk_len, plen, &tail_out, rem);
        proof {
            let ct_all = out@.subrange(0, plen as int);
            assert(ct_all =~= ct_bulk + ct_tail) by {
                assert forall|k: int| 0 <= k < plen implies #[trigger] ct_all[k] == (ct_bulk + ct_tail)[k] by {
                    if k < bulk_len as int {
                        assert(out@[k] == ct_bulk[k]);
                    } else {
                        let j = k - bulk_len as int;
                        assert(out@[bulk_len + j] == tail_out@[j]);
                    }
                };
            };
            lemma_ghash_update_padded_split_16(y1_hi, y1_lo, h_hi, h_lo, ct_bulk, ct_tail);
            assert forall|k: int| 0 <= k < plen implies #[trigger] out@[k]
                == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk@, nonce@, 2, k)) by {
                if k < bulk_len as int {
                    assert(out@[k] == ct_bulk[k]);
                } else {
                    let j = (k - bulk_len as int) as nat;
                    lemma_aes128_ctr_stream_offset_blocks(
                        rk@,
                        nonce@,
                        2u32,
                        (bulk_len / 16) as nat,
                        j,
                    );
                    assert(16 * ((bulk_len / 16) as int) + (j as int) == k);
                    assert(out@[bulk_len + j as int] == tail_out@[j as int]);
                }
            };
        }
        zeroize_64(&mut tail_out);
    } else {
        proof {
            assert(bulk_len == plen);
            assert(out@.subrange(0, plen as int) =~= ct_bulk);
        }
    }
}

#[verifier::spinoff_prover]
#[inline(always)]
fn aes128_gcm_encrypt_vex(
    key: &[u8; 16],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
    out: &mut [u8],
) -> (total_len: usize)
    requires
        plaintext@.len() <= 0x1000_0000,
        plaintext@.len() + 16 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        total_len == plaintext@.len() + 16,
        ({
            let rk = spec_aes128_expand_key(key@);
            &&& forall|k: int|
                0 <= k < plaintext@.len()
                    ==> #[trigger] final(out)@[k]
                        == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk, nonce@, 2, k))
            &&& final(out)@.subrange(plaintext@.len() as int, (plaintext@.len() + 16) as int)
                == spec_aes128_gcm_tag(
                    rk,
                    nonce@,
                    aad@,
                    final(out)@.subrange(0, plaintext@.len() as int),
                )
        }),
{
    let plen = plaintext.len();
    let _out_len = out.len();
    let mut rk = [0u8; 176];
    aes128_expand_key_aesni(key, &mut rk);
    let ghost rk_view = rk@;

    let zero_block = [0u8; 16];
    let zero_nonce = [0u8; 12];
    let mut h_block = [0u8; 16];
    aes128_ctr_xor_aesni(&rk, &zero_nonce, 0, &zero_block, &mut h_block);
    proof {
        assert(h_block@ == spec_aes128_encrypt_block(rk_view, Seq::new(16, |_k: int| 0u8))) by {
            assert(zero_block@ =~= Seq::new(16, |_k: int| 0u8));
            let exp_h = spec_aes128_encrypt_block(rk_view, zero_block@);
            lemma_aes128_encrypt_block_len(rk_view, zero_block@);
            assert(
                ((0u32 >> 24u32) & 0xffu32) == 0u32
                && ((0u32 >> 16u32) & 0xffu32) == 0u32
                && ((0u32 >> 8u32) & 0xffu32) == 0u32
                && (0u32 & 0xffu32) == 0u32
            ) by (bit_vector);
            assert(spec_aes128_ctr_block(zero_nonce@, 0) =~= zero_block@);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] h_block@[k] == exp_h[k] by {
                lemma_zero_xor_u8(spec_aes128_ctr_stream_byte(rk_view, zero_nonce@, 0, k));
                assert(k / 16 == 0 && k % 16 == k);
                assert(spec_u32_wrapping_add(0u32, 0) == 0u32);
            };
            assert(h_block@ =~= exp_h);
        };
    }
    let ghost h_hi = spec_read_u64_be(h_block@, 0);
    let ghost h_lo = spec_read_u64_be(h_block@, 8);

    let mut y_bytes = [0u8; 16];
    proof {
        assert(spec_read_u64_be(y_bytes@, 0) == 0u64 && spec_read_u64_be(y_bytes@, 8) == 0u64) by {
            lemma_u64_be_byte_zero();
            let zb = Seq::new(16, |k: int|
                if k < 8 { spec_u64_be_byte(0u64, k) } else { spec_u64_be_byte(0u64, k - 8) });
            assert(y_bytes@ =~= zb);
            lemma_read_u64_be_write_u64_be(0u64, 0u64);
        };
    }
    ghash_update_padded_pclmul(&h_block, &mut y_bytes, aad);
    let ghost y1_hi = spec_read_u64_be(y_bytes@, 0);
    let ghost y1_lo = spec_read_u64_be(y_bytes@, 8);

    aes128_gcm_encrypt_payload_vex(&rk, nonce, &h_block, &mut y_bytes, plaintext, out);
    let ghost ct_seq = out@.subrange(0, plen as int);
    let ghost y2_hi = spec_read_u64_be(y_bytes@, 0);
    let ghost y2_lo = spec_read_u64_be(y_bytes@, 8);
    proof {
        assert((y2_hi, y2_lo) == spec_ghash_update_padded(y1_hi, y1_lo, h_hi, h_lo, ct_seq));
    }

    let aad_bits: u64 = ((aad.len() as u64) & 0x1fff_ffff_ffff_ffffu64) << 3;
    let ct_bits: u64 = ((plen as u64) & 0x1fff_ffff_ffff_ffffu64) << 3;
    let mut lens = [0u8; 16];
    write_u64_be(&mut lens, 0, aad_bits);
    write_u64_be(&mut lens, 8, ct_bits);
    proof {
        assert(spec_read_u64_be(lens@, 0) == aad_bits && spec_read_u64_be(lens@, 8) == ct_bits) by {
            assert(lens@ =~= Seq::new(16, |k: int|
                if k < 8 { spec_u64_be_byte(aad_bits, k) } else { spec_u64_be_byte(ct_bits, k - 8) }));
            lemma_read_u64_be_write_u64_be(aad_bits, ct_bits);
        };
    }
    ghash_update_padded_pclmul(&h_block, &mut y_bytes, &lens);
    zeroize_16(&mut h_block);
    let nh = read_u64_be(&y_bytes, 0);
    let nl = read_u64_be(&y_bytes, 8);
    zeroize_16(&mut y_bytes);
    proof {
        assert((nh, nl) == spec_ghash_mul(y2_hi ^ aad_bits, y2_lo ^ ct_bits, h_hi, h_lo)) by {
            reveal_with_fuel(spec_ghash_update_from, 2);
            assert(lens@.len() == 16);
        };
    }

    let mut s_block = [0u8; 16];
    aes128_ctr_xor_aesni(&rk, nonce, 1, &zero_block, &mut s_block);
    zeroize_176(&mut rk);
    proof {
        let j0 = Seq::new(16, |k: int| if k < 12 { nonce@[k] } else if k < 15 { 0u8 } else { 1u8 });
        assert(s_block@ == spec_aes128_encrypt_block(rk_view, j0)) by {
            let exp_s = spec_aes128_encrypt_block(rk_view, j0);
            lemma_aes128_encrypt_block_len(rk_view, j0);
            assert(
                ((1u32 >> 24u32) & 0xffu32) == 0u32
                && ((1u32 >> 16u32) & 0xffu32) == 0u32
                && ((1u32 >> 8u32) & 0xffu32) == 0u32
                && (1u32 & 0xffu32) == 1u32
            ) by (bit_vector);
            assert(spec_aes128_ctr_block(nonce@, 1) =~= j0);
            assert forall|k: int| 0 <= k < 16 implies #[trigger] s_block@[k] == exp_s[k] by {
                lemma_zero_xor_u8(spec_aes128_ctr_stream_byte(rk_view, nonce@, 1, k));
                assert(k / 16 == 0 && k % 16 == k);
                assert(spec_u32_wrapping_add(1u32, 0) == 1u32);
            };
            assert(s_block@ =~= exp_s);
        };
    }
    let s_hi = read_u64_be(&s_block, 0);
    let s_lo = read_u64_be(&s_block, 8);
    zeroize_16(&mut s_block);

    let mut tag = [0u8; 16];
    write_u64_be(&mut tag, 0, nh ^ s_hi);
    write_u64_be(&mut tag, 8, nl ^ s_lo);
    proof {
        assert(tag@ == spec_aes128_gcm_tag(rk_view, nonce@, aad@, ct_seq)) by {
            reveal(spec_aes128_gcm_tag);
            let t_hi = nh ^ s_hi;
            let t_lo = nl ^ s_lo;
            assert(tag@ =~= Seq::new(16, |k: int| if k < 8 { spec_u64_be_byte(t_hi, k) } else { spec_u64_be_byte(t_lo, k - 8) }));
        };
    }

    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            plen == plaintext@.len(),
            plen + 16 <= _out_len,
            _out_len == out@.len(),
            out@.len() == old(out)@.len(),
            ct_seq.len() == plen as int,
            forall|k: int|
                0 <= k < plen
                    ==> #[trigger] out@[k] == ct_seq[k]
                        && out@[k] == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk_view, nonce@, 2, k)),
            forall|k: int| 0 <= k < i ==> out@[plen + k] == #[trigger] tag@[k],
        decreases 16 - i,
    {
        out[plen + i] = tag[i];
        i += 1;
    }
    proof {
        assert(out@.subrange(0, plen as int) =~= ct_seq);
        assert(out@.subrange(plen as int, (plen + 16) as int) =~= tag@);
    }
    plen + 16
}

#[inline(never)]
pub fn aes128_gcm_encrypt(
    key: &[u8; 16],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
    out: &mut [u8],
) -> (total_len: usize)
    requires
        plaintext@.len() <= 0x1000_0000,
        plaintext@.len() + 16 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        total_len == plaintext@.len() + 16,
        ({
            let rk = spec_aes128_expand_key(key@);
            &&& forall|k: int|
                0 <= k < plaintext@.len()
                    ==> #[trigger] final(out)@[k]
                        == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk, nonce@, 2, k))
            &&& final(out)@.subrange(plaintext@.len() as int, (plaintext@.len() + 16) as int)
                == spec_aes128_gcm_tag(
                    rk,
                    nonce@,
                    aad@,
                    final(out)@.subrange(0, plaintext@.len() as int),
                )
        }),
{
    if has_aes_gcm_vex() {
        return aes128_gcm_encrypt_vex(key, nonce, aad, plaintext, out);
    }
    let plen = plaintext.len();
    let _out_len = out.len();
    let mut rk = aes128_expand_key(key);
    let ghost rk_view = rk@;
    aes128_ctr_xor(&rk, nonce, 2, plaintext, out);
    let ghost ct_seq = out@.subrange(0, plen as int);
    let ct_slice = &out[..plen];
    proof {
        assert(ct_slice@ =~= ct_seq);
    }
    let tag = aes128_gcm_compute_tag(&rk, nonce, aad, ct_slice);
    zeroize_176(&mut rk);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            plen == plaintext@.len(),
            plen + 16 <= _out_len,
            _out_len == out@.len(),
            out@.len() == old(out)@.len(),
            ct_seq.len() == plen as int,
            forall|k: int|
                0 <= k < plen
                    ==> #[trigger] out@[k] == ct_seq[k]
                        && out@[k] == (plaintext@[k] ^ spec_aes128_ctr_stream_byte(rk_view, nonce@, 2, k)),
            forall|k: int| 0 <= k < i ==> out@[plen + k] == #[trigger] tag@[k],
        decreases 16 - i,
    {
        out[plen + i] = tag[i];
        i += 1;
    }
    proof {
        assert(out@.subrange(0, plen as int) =~= ct_seq);
        assert(out@.subrange(plen as int, (plen + 16) as int) =~= tag@);
    }
    plen + 16
}

pub fn aes128_gcm_decrypt(
    key: &[u8; 16],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext_and_tag: &[u8],
    out: &mut [u8],
) -> (r: Option<usize>)
    requires
        ciphertext_and_tag@.len() <= 0x1000_0000,
        ciphertext_and_tag@.len() <= old(out)@.len() + 16,
    ensures
        final(out)@.len() == old(out)@.len(),
        ({
            let rk = spec_aes128_expand_key(key@);
            &&& r matches Some(plen) ==> (
                plen + 16 == ciphertext_and_tag@.len()
                && plen <= final(out)@.len()
                && ciphertext_and_tag@.subrange(plen as int, (plen + 16) as int)
                    == spec_aes128_gcm_tag(
                        rk,
                        nonce@,
                        aad@,
                        ciphertext_and_tag@.subrange(0, plen as int),
                    )
                && forall|k: int|
                    0 <= k < plen
                        ==> #[trigger] final(out)@[k]
                            == (ciphertext_and_tag@[k] ^ spec_aes128_ctr_stream_byte(rk, nonce@, 2, k))
            )
            &&& r.is_none() <==> (
                ciphertext_and_tag@.len() < 16
                || ciphertext_and_tag@.subrange(
                    (ciphertext_and_tag@.len() - 16) as int,
                    ciphertext_and_tag@.len() as int,
                ) != spec_aes128_gcm_tag(
                    rk,
                    nonce@,
                    aad@,
                    ciphertext_and_tag@.subrange(0, (ciphertext_and_tag@.len() - 16) as int),
                )
            )
        }),
{
    let total = ciphertext_and_tag.len();
    if total < 16 {
        return None;
    }
    let mut rk = [0u8; 176];
    if has_aes_gcm_vex() {
        aes128_expand_key_aesni(key, &mut rk);
    } else {
        rk = aes128_expand_key(key);
    }
    let plen = total - 16;
    let ct = &ciphertext_and_tag[..plen];
    proof {
        assert(ct@ =~= ciphertext_and_tag@.subrange(0, plen as int));
    }
    let mut got_tag = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            plen + 16 == total,
            total == ciphertext_and_tag@.len(),
            forall|k: int| 0 <= k < i ==> got_tag@[k] == ciphertext_and_tag@[plen + k],
        decreases 16 - i,
    {
        got_tag[i] = ciphertext_and_tag[plen + i];
        i += 1;
    }
    proof {
        assert(got_tag@ =~= ciphertext_and_tag@.subrange(plen as int, (plen + 16) as int));
    }
    let expected_tag = aes128_gcm_compute_tag(&rk, nonce, aad, ct);
    if !ct_release_bool(ct_eq_16(&got_tag, &expected_tag)) {
        zeroize_176(&mut rk);
        return None;
    }
    if has_aes_gcm_vex() {
        aes128_ctr_xor_aesni(&rk, nonce, 2, ct, out);
    } else {
        aes128_ctr_xor(&rk, nonce, 2, ct, out);
    }
    zeroize_176(&mut rk);
    Some(plen)
}

/// Theorem: AES-128-GCM encrypt-then-decrypt round-trip accepts the authentic tag and
/// recovers the exact plaintext sequence.
pub proof fn lemma_aes128_gcm_roundtrip(
    key: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    plaintext: Seq<u8>,
    enc_buf: Seq<u8>,
    dec_res: Option<usize>,
    dec_buf: Seq<u8>,
)
    requires
        enc_buf.len() >= plaintext.len() + 16,
        dec_buf.len() >= plaintext.len(),
        ({
            let rk = spec_aes128_expand_key(key);
            let wire = enc_buf.subrange(0, (plaintext.len() + 16) as int);
            &&& forall|k: int|
                0 <= k < plaintext.len()
                    ==> #[trigger] enc_buf[k] == (plaintext[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2, k))
            &&& enc_buf.subrange(plaintext.len() as int, (plaintext.len() + 16) as int)
                == spec_aes128_gcm_tag(rk, nonce, aad, enc_buf.subrange(0, plaintext.len() as int))
            &&& dec_res.is_none() <==> (
                wire.len() < 16
                || wire.subrange((wire.len() - 16) as int, wire.len() as int)
                    != spec_aes128_gcm_tag(rk, nonce, aad, wire.subrange(0, (wire.len() - 16) as int))
            )
            &&& dec_res matches Some(plen) ==> (
                plen + 16 == wire.len()
                && forall|k: int|
                    0 <= k < plen
                        ==> #[trigger] dec_buf[k] == (wire[k] ^ spec_aes128_ctr_stream_byte(rk, nonce, 2, k))
            )
        }),
    ensures
        dec_res == Some(plaintext.len() as usize),
        dec_buf.subrange(0, plaintext.len() as int) == plaintext,
{
    let rk = spec_aes128_expand_key(key);
    let plen = plaintext.len() as int;
    let wire = enc_buf.subrange(0, plen + 16);
    assert(wire.subrange(0, plen) =~= enc_buf.subrange(0, plen));
    assert(wire.subrange(plen, plen + 16) =~= enc_buf.subrange(plen, plen + 16));
    assert(dec_res.is_some());
    lemma_aes128_ctr_xor_involution(rk, nonce, 2, plaintext, wire, dec_buf);
}


} // verus!
