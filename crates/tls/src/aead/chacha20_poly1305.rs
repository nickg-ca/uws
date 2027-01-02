//! ChaCha20-Poly1305 (RFC 8439) AEAD implementation and Verus proofs.

#[cfg(verus_only)]
use vstd::prelude::*;

use super::*;
#[cfg(verus_only)]
use crate::math::{
    lemma_mod_add_int, lemma_mod_congruent_eq, lemma_mod_div_decomp_int, lemma_mod_mul_int,
    lemma_mod_small_int, lemma_pow_add, lemma_pow_mul, spec_pow,
};
use crate::sha256::u32_add;

verus! {

// ---------------------------------------------------------------------------
// 1. ChaCha20-Poly1305 (RFC 8439)
// ---------------------------------------------------------------------------

#[verifier::opaque]
pub open spec fn spec_quarter_round(s: Seq<u32>, a: int, b: int, c: int, d: int) -> Seq<u32> {
    let s1 = s.update(a, spec_u32_add(s[a], s[b]));
    let s2 = s1.update(d, spec_rotl32(s1[d] ^ s1[a], 16));
    let s3 = s2.update(c, spec_u32_add(s2[c], s2[d]));
    let s4 = s3.update(b, spec_rotl32(s3[b] ^ s3[c], 12));
    let s5 = s4.update(a, spec_u32_add(s4[a], s4[b]));
    let s6 = s5.update(d, spec_rotl32(s5[d] ^ s5[a], 8));
    let s7 = s6.update(c, spec_u32_add(s6[c], s6[d]));
    s7.update(b, spec_rotl32(s7[b] ^ s7[c], 7))
}

#[verifier::opaque]
pub open spec fn spec_chacha20_double_round(w: Seq<u32>) -> Seq<u32> {
    let w1 = spec_quarter_round(w, 0, 4, 8, 12);
    let w2 = spec_quarter_round(w1, 1, 5, 9, 13);
    let w3 = spec_quarter_round(w2, 2, 6, 10, 14);
    let w4 = spec_quarter_round(w3, 3, 7, 11, 15);
    let w5 = spec_quarter_round(w4, 0, 5, 10, 15);
    let w6 = spec_quarter_round(w5, 1, 6, 11, 12);
    let w7 = spec_quarter_round(w6, 2, 7, 8, 13);
    spec_quarter_round(w7, 3, 4, 9, 14)
}

pub open spec fn spec_chacha20_rounds_from(w: Seq<u32>, r: nat) -> Seq<u32>
    decreases 10 - r,
{
    if r >= 10 {
        w
    } else {
        spec_chacha20_rounds_from(spec_chacha20_double_round(w), r + 1)
    }
}

pub open spec fn spec_chacha20_init(key: Seq<u8>, counter: u32, nonce: Seq<u8>) -> Seq<u32> {
    Seq::new(16, |idx: int|
        if idx == 0 {
            0x6170_7865u32
        } else if idx == 1 {
            0x3320_646eu32
        } else if idx == 2 {
            0x7962_2d32u32
        } else if idx == 3 {
            0x6b20_6574u32
        } else if idx < 12 {
            spec_read_u32_le(key, (idx - 4) * 4)
        } else if idx == 12 {
            counter
        } else {
            spec_read_u32_le(nonce, (idx - 13) * 4)
        }
    )
}

pub open spec fn spec_chacha20_block(key: Seq<u8>, counter: u32, nonce: Seq<u8>) -> Seq<u8> {
    let init = spec_chacha20_init(key, counter, nonce);
    let w = spec_chacha20_rounds_from(init, 0);
    Seq::new(64, |k: int| spec_u32_le_byte(spec_u32_add(w[k / 4], init[k / 4]), k % 4))
}

pub open spec fn spec_chacha20_stream_byte(
    key: Seq<u8>,
    initial_counter: u32,
    nonce: Seq<u8>,
    byte_idx: int,
) -> u8 {
    let ctr = spec_u32_wrapping_add(initial_counter, byte_idx / 64);
    spec_chacha20_block(key, ctr, nonce)[byte_idx % 64]
}

#[inline]
pub fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize)
    requires
        a < 16,
        b < 16,
        c < 16,
        d < 16,
    ensures
        final(s)@ == spec_quarter_round(old(s)@, a as int, b as int, c as int, d as int),
{
    s[a] = u32_add(s[a], s[b]);
    s[d] = rotl32(s[d] ^ s[a], 16);
    s[c] = u32_add(s[c], s[d]);
    s[b] = rotl32(s[b] ^ s[c], 12);
    s[a] = u32_add(s[a], s[b]);
    s[d] = rotl32(s[d] ^ s[a], 8);
    s[c] = u32_add(s[c], s[d]);
    s[b] = rotl32(s[b] ^ s[c], 7);
    proof {
        reveal(spec_quarter_round);
    }
}

pub use crate::primitives::observe_zeroized_u32_16;
use crate::primitives::{SIMD_CAP_AVX2, SIMD_CAP_BMI2_ADX, SIMD_CAP_PROBED, tls_simd_caps};
use crate::simd_aead::{chacha20_xor_avx2, poly1305_blocks_avx2, poly1305_blocks_fast_x86};

/// CPU-safe gate for `uws_poly1305_blocks_fast_x86` (baseline x86_64 `mul`/`add`/`adc`/`shrd`,
/// zero BMI2/ADX instructions; `caps == 0` stays on pure-Rust scalar `poly1305_blocks`).
#[inline(always)]
fn has_poly1305_fast_x86() -> bool {
    (tls_simd_caps() & (SIMD_CAP_PROBED | SIMD_CAP_BMI2_ADX | SIMD_CAP_AVX2)) != 0
}

pub open spec fn spec_u64_le_byte(v: u64, idx: int) -> u8 {
    if idx == 0 {
        (v & 0xffu64) as u8
    } else if idx == 1 {
        ((v >> 8u64) & 0xffu64) as u8
    } else if idx == 2 {
        ((v >> 16u64) & 0xffu64) as u8
    } else if idx == 3 {
        ((v >> 24u64) & 0xffu64) as u8
    } else if idx == 4 {
        ((v >> 32u64) & 0xffu64) as u8
    } else if idx == 5 {
        ((v >> 40u64) & 0xffu64) as u8
    } else if idx == 6 {
        ((v >> 48u64) & 0xffu64) as u8
    } else {
        ((v >> 56u64) & 0xffu64) as u8
    }
}

#[verifier::opaque]
pub open spec fn spec_read_u64_le(b: Seq<u8>, off: int) -> u64 {
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

proof fn lemma_read_write_u64_le_bv(v: u64)
    ensures
        ((spec_u64_le_byte(v, 0) as u64)
            | ((spec_u64_le_byte(v, 1) as u64) << 8u64)
            | ((spec_u64_le_byte(v, 2) as u64) << 16u64)
            | ((spec_u64_le_byte(v, 3) as u64) << 24u64)
            | ((spec_u64_le_byte(v, 4) as u64) << 32u64)
            | ((spec_u64_le_byte(v, 5) as u64) << 40u64)
            | ((spec_u64_le_byte(v, 6) as u64) << 48u64)
            | ((spec_u64_le_byte(v, 7) as u64) << 56u64)) == v,
{
    let b0 = (v & 0xffu64) as u8;
    let b1 = ((v >> 8u64) & 0xffu64) as u8;
    let b2 = ((v >> 16u64) & 0xffu64) as u8;
    let b3 = ((v >> 24u64) & 0xffu64) as u8;
    let b4 = ((v >> 32u64) & 0xffu64) as u8;
    let b5 = ((v >> 40u64) & 0xffu64) as u8;
    let b6 = ((v >> 48u64) & 0xffu64) as u8;
    let b7 = ((v >> 56u64) & 0xffu64) as u8;
    assert(
        ((b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)) == v
    ) by (bit_vector)
        requires
            b0 == (v & 0xffu64) as u8,
            b1 == ((v >> 8u64) & 0xffu64) as u8,
            b2 == ((v >> 16u64) & 0xffu64) as u8,
            b3 == ((v >> 24u64) & 0xffu64) as u8,
            b4 == ((v >> 32u64) & 0xffu64) as u8,
            b5 == ((v >> 40u64) & 0xffu64) as u8,
            b6 == ((v >> 48u64) & 0xffu64) as u8,
            b7 == ((v >> 56u64) & 0xffu64) as u8;
}

#[inline(always)]
pub fn write_u64_le(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        spec_read_u64_le(final(b)@, off as int) == v,
        forall|k: int| 0 <= k < 8 ==> final(b)@[(off as int) + k] == spec_u64_le_byte(v, k),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 8)
                ==> final(b)@[k] == old(b)@[k],
        forall|other: int|
            0 <= other && other + 8 <= final(b)@.len() && (other + 8 <= off || off + 8 <= other)
                ==> #[trigger] spec_read_u64_le(final(b)@, other) == spec_read_u64_le(old(b)@, other),
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
    b[off + 4] = ((v >> 32) & 0xff) as u8;
    b[off + 5] = ((v >> 40) & 0xff) as u8;
    b[off + 6] = ((v >> 48) & 0xff) as u8;
    b[off + 7] = ((v >> 56) & 0xff) as u8;
    proof {
        assert(spec_read_u64_le(b@, off as int) == v) by {
            reveal(spec_read_u64_le);
            lemma_read_write_u64_le_bv(v);
        };
        assert forall|other: int|
            0 <= other && other + 8 <= b@.len() && (other + 8 <= off || off + 8 <= other)
            implies #[trigger] spec_read_u64_le(b@, other) == spec_read_u64_le(old(b)@, other)
        by {
            reveal(spec_read_u64_le);
        };
    }
}

/// Extract the base 5x26-bit key `r^1` from lane 3 (qword offset +24) of `r_sched`.
pub open spec fn spec_poly1305_r_from_sched(r_sched: Seq<u8>) -> Seq<u64> {
    seq![
        spec_read_u64_le(r_sched, 24),
        spec_read_u64_le(r_sched, 56),
        spec_read_u64_le(r_sched, 88),
        spec_read_u64_le(r_sched, 120),
        spec_read_u64_le(r_sched, 152),
    ]
}

/// Well-formedness of the unified 288-byte 4-way AVX2 Poly1305 key schedule:
/// - `+0x000..0x0a0`: `R_vec[i] = [r4[i], r3[i], r2[i], r1[i]]` (`i in 0..5`), all `< 2^26`
/// - `+0x0a0..0x120`: `S_vec[j] = [5*r4[j], 5*r3[j], 5*r2[j], 5*r1[j]]` (`j in 1..5`)
/// - `eval5(r^k) == eval5(r^1)^k (mod 2^130 - 5)` for `k in {2, 3, 4}`.
pub open spec fn spec_poly1305_r4_sched_wf(r_sched: Seq<u8>) -> bool {
    let p = spec_poly1305_p() as int;
    let r1_val = spec_poly1305_eval5(
        spec_read_u64_le(r_sched, 24) as int,
        spec_read_u64_le(r_sched, 56) as int,
        spec_read_u64_le(r_sched, 88) as int,
        spec_read_u64_le(r_sched, 120) as int,
        spec_read_u64_le(r_sched, 152) as int,
    );
    let r2_val = spec_poly1305_eval5(
        spec_read_u64_le(r_sched, 16) as int,
        spec_read_u64_le(r_sched, 48) as int,
        spec_read_u64_le(r_sched, 80) as int,
        spec_read_u64_le(r_sched, 112) as int,
        spec_read_u64_le(r_sched, 144) as int,
    );
    let r3_val = spec_poly1305_eval5(
        spec_read_u64_le(r_sched, 8) as int,
        spec_read_u64_le(r_sched, 40) as int,
        spec_read_u64_le(r_sched, 72) as int,
        spec_read_u64_le(r_sched, 104) as int,
        spec_read_u64_le(r_sched, 136) as int,
    );
    let r4_val = spec_poly1305_eval5(
        spec_read_u64_le(r_sched, 0) as int,
        spec_read_u64_le(r_sched, 32) as int,
        spec_read_u64_le(r_sched, 64) as int,
        spec_read_u64_le(r_sched, 96) as int,
        spec_read_u64_le(r_sched, 128) as int,
    );
    &&& r_sched.len() == 288
    &&& (forall|i: int, q: int|
        0 <= i < 5 && 0 <= q < 4
            ==> #[trigger] spec_read_u64_le(r_sched, i * 32 + q * 8) < 0x0400_0000u64)
    &&& (forall|j: int, q: int|
        1 <= j < 5 && 0 <= q < 4
            ==> #[trigger] spec_read_u64_le(r_sched, 160 + (j - 1) * 32 + q * 8)
                == spec_read_u64_le(r_sched, j * 32 + q * 8) * 5u64)
    &&& r2_val % p == (r1_val * r1_val) % p
    &&& r3_val % p == (r1_val * r1_val * r1_val) % p
    &&& r4_val % p == (r1_val * r1_val * r1_val * r1_val) % p
}

/// Canonical carry reduction `4 -> 0..4 -> 0..4 -> 0` for any five `< 2^60` sums:
/// proves zero `u64` overflow, all five outputs strictly `< 2^26`, and exact congruence mod `2^130 - 5`.
#[verifier::spinoff_prover]
pub proof fn lemma_poly1305_carry_4_04_04_0(
    d0: u64,
    d1: u64,
    d2: u64,
    d3: u64,
    d4: u64,
)
    requires
        d0 < 0x1000_0000_0000_0000u64,
        d1 < 0x1000_0000_0000_0000u64,
        d2 < 0x1000_0000_0000_0000u64,
        d3 < 0x1000_0000_0000_0000u64,
        d4 < 0x1000_0000_0000_0000u64,
    ensures
        ({
            let m = 0x03ff_ffffu64;
            let c4_a = d4 >> 26u64;
            let l4_a = d4 & m;
            let t0_a = (d0 as int) + (c4_a as int) * 5;
            let c0_a = t0_a / 0x0400_0000;
            let l0_a = t0_a % 0x0400_0000;
            let t1_a = (d1 as int) + c0_a;
            let c1_a = t1_a / 0x0400_0000;
            let l1_a = t1_a % 0x0400_0000;
            let t2_a = (d2 as int) + c1_a;
            let c2_a = t2_a / 0x0400_0000;
            let l2_a = t2_a % 0x0400_0000;
            let t3_a = (d3 as int) + c2_a;
            let c3_a = t3_a / 0x0400_0000;
            let l3_a = t3_a % 0x0400_0000;
            let t4_a = (l4_a as int) + c3_a;

            let c4_b = t4_a / 0x0400_0000;
            let l4_b = t4_a % 0x0400_0000;
            let t0_b = l0_a + c4_b * 5;
            let c0_b = t0_b / 0x0400_0000;
            let l0_b = t0_b % 0x0400_0000;
            let t1_b = l1_a + c0_b;
            let c1_b = t1_b / 0x0400_0000;
            let l1_b = t1_b % 0x0400_0000;
            let t2_b = l2_a + c1_b;
            let c2_b = t2_b / 0x0400_0000;
            let l2_b = t2_b % 0x0400_0000;
            let t3_b = l3_a + c2_b;
            let c3_b = t3_b / 0x0400_0000;
            let l3_b = t3_b % 0x0400_0000;
            let t4_b = l4_b + c3_b;

            let c4_c = t4_b / 0x0400_0000;
            let l4_c = t4_b % 0x0400_0000;
            let l0_c = l0_b + c4_c * 5;

            &&& t0_a < 0x2000_0000_0000_0000int
            &&& t1_a < 0x2000_0000_0000_0000int
            &&& t2_a < 0x2000_0000_0000_0000int
            &&& t3_a < 0x2000_0000_0000_0000int
            &&& t4_a < 0x0010_0000_0000int
            &&& t0_b < 0x0400_2000int
            &&& t1_b <= 0x0400_0000int
            &&& t2_b <= 0x0400_0000int
            &&& t3_b <= 0x0400_0000int
            &&& t4_b <= 0x0400_0000int
            &&& 0 <= l0_c && l0_c < 0x0400_0000int
            &&& 0 <= l1_b && l1_b < 0x0400_0000int
            &&& 0 <= l2_b && l2_b < 0x0400_0000int
            &&& 0 <= l3_b && l3_b < 0x0400_0000int
            &&& 0 <= l4_c && l4_c < 0x0400_0000int
            &&& spec_poly1305_eval5(l0_c, l1_b, l2_b, l3_b, l4_c) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(d0 as int, d1 as int, d2 as int, d3 as int, d4 as int)
                    % (spec_poly1305_p() as int)
        }),
{
    let b1 = 0x0400_0000int;
    let p = spec_poly1305_p() as int;
    let m = 0x03ff_ffffu64;
    let c4_a = d4 >> 26u64;
    let l4_a = d4 & m;
    assert(c4_a == d4 / 0x0400_0000u64 && l4_a == d4 % 0x0400_0000u64) by (bit_vector)
        requires c4_a == (d4 >> 26u64), l4_a == (d4 & 0x03ff_ffffu64);

    let t0_a = (d0 as int) + (c4_a as int) * 5;
    let c0_a = t0_a / b1;
    let l0_a = t0_a % b1;
    let t1_a = (d1 as int) + c0_a;
    let c1_a = t1_a / b1;
    let l1_a = t1_a % b1;
    let t2_a = (d2 as int) + c1_a;
    let c2_a = t2_a / b1;
    let l2_a = t2_a % b1;
    let t3_a = (d3 as int) + c2_a;
    let c3_a = t3_a / b1;
    let l3_a = t3_a % b1;
    let t4_a = (l4_a as int) + c3_a;

    let c4_b = t4_a / b1;
    let l4_b = t4_a % b1;
    let t0_b = l0_a + c4_b * 5;
    let c0_b = t0_b / b1;
    let l0_b = t0_b % b1;
    let t1_b = l1_a + c0_b;
    let c1_b = t1_b / b1;
    let l1_b = t1_b % b1;
    let t2_b = l2_a + c1_b;
    let c2_b = t2_b / b1;
    let l2_b = t2_b % b1;
    let t3_b = l3_a + c2_b;
    let c3_b = t3_b / b1;
    let l3_b = t3_b % b1;
    let t4_b = l4_b + c3_b;

    let c4_c = t4_b / b1;
    let l4_c = t4_b % b1;
    let l0_c = l0_b + c4_c * 5;

    lemma_mod_div_decomp_int(d4 as int, b1);
    lemma_mod_div_decomp_int(t0_a, b1);
    lemma_mod_div_decomp_int(t1_a, b1);
    lemma_mod_div_decomp_int(t2_a, b1);
    lemma_mod_div_decomp_int(t3_a, b1);
    lemma_mod_div_decomp_int(t4_a, b1);
    lemma_mod_div_decomp_int(t0_b, b1);
    lemma_mod_div_decomp_int(t1_b, b1);
    lemma_mod_div_decomp_int(t2_b, b1);
    lemma_mod_div_decomp_int(t3_b, b1);
    lemma_mod_div_decomp_int(t4_b, b1);

    assert(0 <= c4_a < 0x0004_0000_0000u64);
    assert(t0_a < 0x2000_0000_0000_0000int);
    assert(c0_a < 0x0008_0000_0000int);
    assert(t1_a < 0x2000_0000_0000_0000int);
    assert(c1_a < 0x0008_0000_0000int);
    assert(t2_a < 0x2000_0000_0000_0000int);
    assert(c2_a < 0x0008_0000_0000int);
    assert(t3_a < 0x2000_0000_0000_0000int);
    assert(c3_a < 0x0008_0000_0000int);
    assert(t4_a < 0x0010_0000_0000int);
    assert(0 <= c4_b && c4_b <= 1024);
    assert(t0_b < b1 + 5125);
    assert(0 <= c0_b && c0_b <= 1);
    if c0_b == 1 {
        assert(l0_b < 5125);
    }
    assert(t1_b <= b1 && 0 <= c1_b && c1_b <= 1);
    assert(t2_b <= b1 && 0 <= c2_b && c2_b <= 1);
    assert(t3_b <= b1 && 0 <= c3_b && c3_b <= 1);
    assert(t4_b <= b1 && 0 <= c4_c && c4_c <= 1);
    if c4_c == 1 {
        assert(c3_b == 1 && c2_b == 1 && c1_b == 1 && c0_b == 1);
        assert(l0_b < 5125);
        assert(l0_c < 5130);
    }
    assert(0 <= l0_c && l0_c < b1);
    assert(
        spec_poly1305_eval5(d0 as int, d1 as int, d2 as int, d3 as int, d4 as int)
            - spec_poly1305_eval5(l0_c, l1_b, l2_b, l3_b, l4_c)
            == ((c4_a as int) + c4_b + c4_c) * p
    );
    lemma_mod_congruent_eq(
        spec_poly1305_eval5(l0_c, l1_b, l2_b, l3_b, l4_c),
        spec_poly1305_eval5(d0 as int, d1 as int, d2 as int, d3 as int, d4 as int),
        (c4_a as int) + c4_b + c4_c,
        p,
    );
}

#[inline(always)]
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
fn poly1305_mul_limbs_mod(a: &[u64; 5], b: &[u64; 5]) -> (out: [u64; 5])
    requires
        a@[0] < 0x0400_0000u64 && a@[1] < 0x0400_0000u64 && a@[2] < 0x0400_0000u64
            && a@[3] < 0x0400_0000u64 && a@[4] < 0x0400_0000u64,
        b@[0] < 0x0400_0000u64 && b@[1] < 0x0400_0000u64 && b@[2] < 0x0400_0000u64
            && b@[3] < 0x0400_0000u64 && b@[4] < 0x0400_0000u64,
    ensures
        out@[0] < 0x0400_0000u64 && out@[1] < 0x0400_0000u64 && out@[2] < 0x0400_0000u64
            && out@[3] < 0x0400_0000u64 && out@[4] < 0x0400_0000u64,
        spec_poly1305_eval5(
            out@[0] as int, out@[1] as int, out@[2] as int, out@[3] as int, out@[4] as int,
        ) % (spec_poly1305_p() as int)
            == (spec_poly1305_eval5(
                a@[0] as int, a@[1] as int, a@[2] as int, a@[3] as int, a@[4] as int,
            ) * spec_poly1305_eval5(
                b@[0] as int, b@[1] as int, b@[2] as int, b@[3] as int, b@[4] as int,
            )) % (spec_poly1305_p() as int),
{
    let a0 = a[0];
    let a1 = a[1];
    let a2 = a[2];
    let a3 = a[3];
    let a4 = a[4];
    let b0 = b[0];
    let b1 = b[1];
    let b2 = b[2];
    let b3 = b[3];
    let b4 = b[4];
    let s1 = b1 * 5;
    let s2 = b2 * 5;
    let s3 = b3 * 5;
    let s4 = b4 * 5;

    let d0 = mul_limb(a0, b0) + mul_limb(a1, s4) + mul_limb(a2, s3) + mul_limb(a3, s2) + mul_limb(a4, s1);
    let d1 = mul_limb(a0, b1) + mul_limb(a1, b0) + mul_limb(a2, s4) + mul_limb(a3, s3) + mul_limb(a4, s2);
    let d2 = mul_limb(a0, b2) + mul_limb(a1, b1) + mul_limb(a2, b0) + mul_limb(a3, s4) + mul_limb(a4, s3);
    let d3 = mul_limb(a0, b3) + mul_limb(a1, b2) + mul_limb(a2, b1) + mul_limb(a3, b0) + mul_limb(a4, s4);
    let d4 = mul_limb(a0, b4) + mul_limb(a1, b3) + mul_limb(a2, b2) + mul_limb(a3, b1) + mul_limb(a4, b0);

    proof {
        assert(d0 < 0x1000_0000_0000_0000u64);
        assert(d1 < 0x1000_0000_0000_0000u64);
        assert(d2 < 0x1000_0000_0000_0000u64);
        assert(d3 < 0x1000_0000_0000_0000u64);
        assert(d4 < 0x1000_0000_0000_0000u64);
        lemma_poly1305_carry_4_04_04_0(d0, d1, d2, d3, d4);
        lemma_poly1305_mul_reduce_identity(
            a0 as int, a1 as int, a2 as int, a3 as int, a4 as int,
            b0 as int, b1 as int, b2 as int, b3 as int, b4 as int,
        );
        let p = spec_poly1305_p() as int;
        let hi = ((a1 as int) * (b4 as int) + (a2 as int) * (b3 as int) + (a3 as int) * (b2 as int) + (a4 as int) * (b1 as int))
            + ((a2 as int) * (b4 as int) + (a3 as int) * (b3 as int) + (a4 as int) * (b2 as int)) * spec_poly1305_b1()
            + ((a3 as int) * (b4 as int) + (a4 as int) * (b3 as int)) * spec_poly1305_b2()
            + ((a4 as int) * (b4 as int)) * spec_poly1305_b3();
        lemma_mod_congruent_eq(
            spec_poly1305_eval5(d0 as int, d1 as int, d2 as int, d3 as int, d4 as int),
            spec_poly1305_eval5(a0 as int, a1 as int, a2 as int, a3 as int, a4 as int)
                * spec_poly1305_eval5(b0 as int, b1 as int, b2 as int, b3 as int, b4 as int),
            hi,
            p,
        );
    }

    let c4a = d4 / 0x0400_0000u64;
    let mut l4 = d4 % 0x0400_0000u64;
    let mut l0 = d0 + c4a * 5;
    let c0a = l0 / 0x0400_0000u64;
    l0 = l0 % 0x0400_0000u64;
    let mut l1 = d1 + c0a;
    let c1a = l1 / 0x0400_0000u64;
    l1 = l1 % 0x0400_0000u64;
    let mut l2 = d2 + c1a;
    let c2a = l2 / 0x0400_0000u64;
    l2 = l2 % 0x0400_0000u64;
    let mut l3 = d3 + c2a;
    let c3a = l3 / 0x0400_0000u64;
    l3 = l3 % 0x0400_0000u64;
    l4 = l4 + c3a;

    let c4b = l4 / 0x0400_0000u64;
    l4 = l4 % 0x0400_0000u64;
    l0 = l0 + c4b * 5;
    let c0b = l0 / 0x0400_0000u64;
    l0 = l0 % 0x0400_0000u64;
    l1 = l1 + c0b;
    let c1b = l1 / 0x0400_0000u64;
    l1 = l1 % 0x0400_0000u64;
    l2 = l2 + c1b;
    let c2b = l2 / 0x0400_0000u64;
    l2 = l2 % 0x0400_0000u64;
    l3 = l3 + c2b;
    let c3b = l3 / 0x0400_0000u64;
    l3 = l3 % 0x0400_0000u64;
    l4 = l4 + c3b;

    let c4c = l4 / 0x0400_0000u64;
    l4 = l4 % 0x0400_0000u64;
    l0 = l0 + c4c * 5;
    proof {
        assert((d4 >> 26u64) == d4 / 0x0400_0000u64 && (d4 & 0x03ff_ffffu64) == d4 % 0x0400_0000u64)
            by (bit_vector);
    }
    [l0, l1, l2, l3, l4]
}

/// Precompute the unified 288-byte 4-way AVX2 Poly1305 key schedule `[r^4, r^3, r^2, r^1]`
/// and `[5*r^4, 5*r^3, 5*r^2, 5*r^1]` in pure Verus-verified Rust (`9 x 32 B` YMM vectors).
#[verifier::spinoff_prover]
#[inline(never)]
pub fn poly1305_precompute_r4_sched(r1: &[u64; 5]) -> (sched: [u8; 288])
    requires
        r1@[0] < 0x0400_0000u64 && r1@[1] < 0x0400_0000u64 && r1@[2] < 0x0400_0000u64
            && r1@[3] < 0x0400_0000u64 && r1@[4] < 0x0400_0000u64,
    ensures
        spec_poly1305_r4_sched_wf(sched@),
        spec_poly1305_r_from_sched(sched@) == r1@,
{
    let r2 = poly1305_mul_limbs_mod(r1, r1);
    let r3 = poly1305_mul_limbs_mod(&r2, r1);
    let r4 = poly1305_mul_limbs_mod(&r2, &r2);

    let mut sched = [0u8; 288];
    let mut i: usize = 0;
    while i < 5
        invariant
            0 <= i <= 5,
            forall|k: int| 0 <= k < 5 ==> r1@[k] < 0x0400_0000u64
                && r2@[k] < 0x0400_0000u64 && r3@[k] < 0x0400_0000u64 && r4@[k] < 0x0400_0000u64,
            forall|m: int| 0 <= m < i ==>
                spec_read_u64_le(sched@, m * 32) == r4@[m]
                && spec_read_u64_le(sched@, m * 32 + 8) == r3@[m]
                && spec_read_u64_le(sched@, m * 32 + 16) == r2@[m]
                && spec_read_u64_le(sched@, m * 32 + 24) == r1@[m],
        decreases 5 - i,
    {
        let base = i * 32;
        write_u64_le(&mut sched, base, r4[i]);
        write_u64_le(&mut sched, base + 8, r3[i]);
        write_u64_le(&mut sched, base + 16, r2[i]);
        write_u64_le(&mut sched, base + 24, r1[i]);
        i += 1;
    }

    let mut j: usize = 1;
    while j < 5
        invariant
            1 <= j <= 5,
            forall|k: int| 0 <= k < 5 ==> r1@[k] < 0x0400_0000u64
                && r2@[k] < 0x0400_0000u64 && r3@[k] < 0x0400_0000u64 && r4@[k] < 0x0400_0000u64,
            forall|m: int| 0 <= m < 5 ==>
                spec_read_u64_le(sched@, m * 32) == r4@[m]
                && spec_read_u64_le(sched@, m * 32 + 8) == r3@[m]
                && spec_read_u64_le(sched@, m * 32 + 16) == r2@[m]
                && spec_read_u64_le(sched@, m * 32 + 24) == r1@[m],
            forall|m: int| 1 <= m < j ==>
                spec_read_u64_le(sched@, 160 + (m - 1) * 32) == r4@[m] * 5u64
                && spec_read_u64_le(sched@, 160 + (m - 1) * 32 + 8) == r3@[m] * 5u64
                && spec_read_u64_le(sched@, 160 + (m - 1) * 32 + 16) == r2@[m] * 5u64
                && spec_read_u64_le(sched@, 160 + (m - 1) * 32 + 24) == r1@[m] * 5u64,
        decreases 5 - j,
    {
        let base = 160 + (j - 1) * 32;
        write_u64_le(&mut sched, base, r4[j] * 5);
        write_u64_le(&mut sched, base + 8, r3[j] * 5);
        write_u64_le(&mut sched, base + 16, r2[j] * 5);
        write_u64_le(&mut sched, base + 24, r1[j] * 5);
        j += 1;
    }

    proof {
        let p = spec_poly1305_p() as int;
        let v1 = spec_poly1305_eval5(r1@[0] as int, r1@[1] as int, r1@[2] as int, r1@[3] as int, r1@[4] as int);
        let v2 = spec_poly1305_eval5(r2@[0] as int, r2@[1] as int, r2@[2] as int, r2@[3] as int, r2@[4] as int);
        let v3 = spec_poly1305_eval5(r3@[0] as int, r3@[1] as int, r3@[2] as int, r3@[3] as int, r3@[4] as int);
        let v4 = spec_poly1305_eval5(r4@[0] as int, r4@[1] as int, r4@[2] as int, r4@[3] as int, r4@[4] as int);
        lemma_mod_mul_int(v2, v1 * v1, v1, v1, p);
        assert(v3 % p == (v1 * v1 * v1) % p);
        lemma_mod_mul_int(v2, v1 * v1, v2, v1 * v1, p);
        assert((v1 * v1) * (v1 * v1) == v1 * v1 * v1 * v1) by (nonlinear_arith);
        assert(v4 % p == (v1 * v1 * v1 * v1) % p);
        assert(spec_poly1305_r_from_sched(sched@) =~= r1@);
        assert forall|m: int, q: int| 0 <= m < 5 && 0 <= q < 4
            implies #[trigger] spec_read_u64_le(sched@, m * 32 + q * 8) < 0x0400_0000u64 by {
            if q == 0 { assert(spec_read_u64_le(sched@, m * 32) == r4@[m]); }
            else if q == 1 { assert(spec_read_u64_le(sched@, m * 32 + 8) == r3@[m]); }
            else if q == 2 { assert(spec_read_u64_le(sched@, m * 32 + 16) == r2@[m]); }
            else { assert(spec_read_u64_le(sched@, m * 32 + 24) == r1@[m]); }
        };
        assert forall|m: int, q: int| 1 <= m < 5 && 0 <= q < 4
            implies #[trigger] spec_read_u64_le(sched@, 160 + (m - 1) * 32 + q * 8)
                == spec_read_u64_le(sched@, m * 32 + q * 8) * 5u64 by {
            if q == 0 { assert(spec_read_u64_le(sched@, m * 32) == r4@[m]); }
            else if q == 1 { assert(spec_read_u64_le(sched@, m * 32 + 8) == r3@[m]); }
            else if q == 2 { assert(spec_read_u64_le(sched@, m * 32 + 16) == r2@[m]); }
            else { assert(spec_read_u64_le(sched@, m * 32 + 24) == r1@[m]); }
        };
    }
    sched
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly1305_split_bulk_tail_equiv(
    h_start: Seq<u64>,
    h_mid: Seq<u64>,
    h_end: Seq<u64>,
    r: Seq<u64>,
    data: Seq<u8>,
    bulk_len: nat,
)
    requires
        h_start.len() == 5 && h_mid.len() == 5 && h_end.len() == 5 && r.len() == 5,
        bulk_len <= data.len(),
        bulk_len % 64 == 0,
        r[0] < 0x0400_0000u64 && r[1] < 0x0400_0000u64 && r[2] < 0x0400_0000u64
            && r[3] < 0x0400_0000u64 && r[4] < 0x0400_0000u64,
        h_start[0] < 0x0400_0000u64 && h_start[1] < 0x0400_0000u64 && h_start[2] < 0x0400_0000u64
            && h_start[3] < 0x0400_0000u64 && h_start[4] < 0x0400_0000u64,
        h_mid[0] < 0x0400_0000u64 && h_mid[1] < 0x0400_0000u64 && h_mid[2] < 0x0400_0000u64
            && h_mid[3] < 0x0400_0000u64 && h_mid[4] < 0x0400_0000u64,
        h_end[0] < 0x0400_0000u64 && h_end[1] < 0x0400_0000u64 && h_end[2] < 0x0400_0000u64
            && h_end[3] < 0x0400_0000u64 && h_end[4] < 0x0400_0000u64,
        ({
            let spec_m = spec_poly1305_blocks(h_start, r, data.subrange(0, bulk_len as int), 0x0100_0000u64);
            spec_poly1305_eval5(h_mid[0] as int, h_mid[1] as int, h_mid[2] as int, h_mid[3] as int, h_mid[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_m[0] as int, spec_m[1] as int, spec_m[2] as int, spec_m[3] as int, spec_m[4] as int) % (spec_poly1305_p() as int)
        }),
        ({
            let tail = data.subrange(bulk_len as int, data.len() as int);
            if bulk_len < data.len() {
                let spec_e = spec_poly1305_blocks(h_mid, r, tail, 0x0100_0000u64);
                spec_poly1305_eval5(h_end[0] as int, h_end[1] as int, h_end[2] as int, h_end[3] as int, h_end[4] as int) % (spec_poly1305_p() as int)
                    == spec_poly1305_eval5(spec_e[0] as int, spec_e[1] as int, spec_e[2] as int, spec_e[3] as int, spec_e[4] as int) % (spec_poly1305_p() as int)
            } else {
                h_end == h_mid
            }
        }),
    ensures
        ({
            let spec_all = spec_poly1305_blocks(h_start, r, data, 0x0100_0000u64);
            spec_poly1305_eval5(h_end[0] as int, h_end[1] as int, h_end[2] as int, h_end[3] as int, h_end[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_all[0] as int, spec_all[1] as int, spec_all[2] as int, spec_all[3] as int, spec_all[4] as int) % (spec_poly1305_p() as int)
        }),
{
    lemma_poly1305_constants();
    let p = spec_poly1305_p() as int;
    let bulk = data.subrange(0, bulk_len as int);
    let tail = data.subrange(bulk_len as int, data.len() as int);
    assert((r[0] as int) % 0x0400_0000 == r[0] as int) by { lemma_mod_small_int(r[0] as int, 0x0400_0000); };
    assert((r[1] as int) % 0x0400_0000 == r[1] as int) by { lemma_mod_small_int(r[1] as int, 0x0400_0000); };
    assert((r[2] as int) % 0x0400_0000 == r[2] as int) by { lemma_mod_small_int(r[2] as int, 0x0400_0000); };
    assert((r[3] as int) % 0x0400_0000 == r[3] as int) by { lemma_mod_small_int(r[3] as int, 0x0400_0000); };
    assert((r[4] as int) % 0x0400_0000 == r[4] as int) by { lemma_mod_small_int(r[4] as int, 0x0400_0000); };
    let r_val = spec_poly1305_eval5(r[0] as int, r[1] as int, r[2] as int, r[3] as int, r[4] as int) as nat;
    let a0 = (spec_poly1305_eval5(
        h_start[0] as int, h_start[1] as int, h_start[2] as int, h_start[3] as int, h_start[4] as int,
    ) % p) as nat;
    lemma_poly1305_blocks_mod_step(h_start, h_mid, r, r[0], r[1], r[2], r[3], r[4], bulk, a0);
    assert(spec_pad16(bulk.len()) =~= Seq::<u8>::empty());
    assert(bulk + spec_pad16(bulk.len()) =~= bulk);
    let a1 = spec_rfc8439_poly1305_acc_from(a0, r_val, bulk, 0);
    if bulk_len < data.len() {
        lemma_poly1305_blocks_mod_step(h_mid, h_end, r, r[0], r[1], r[2], r[3], r[4], tail, a1);
        let tail_p = tail + spec_pad16(tail.len());
        assert(data.len() % 16 == tail.len() % 16);
        assert(spec_pad16(data.len()) =~= spec_pad16(tail.len()));
        assert(data + spec_pad16(data.len()) =~= bulk + tail_p);
        lemma_rfc8439_acc_concat(a0, r_val, bulk, tail_p);
    } else {
        assert(bulk =~= data);
        assert(data + spec_pad16(data.len()) =~= bulk);
    }
    let spec_all = spec_poly1305_blocks(h_start, r, data, 0x0100_0000u64);
    let h_t = (h_start[0], h_start[1], h_start[2], h_start[3], h_start[4]);
    assert(spec_all == {
        let fin = spec_poly1305_blocks_from(h_t, r[0], r[1], r[2], r[3], r[4], data, 0x0100_0000u64, 0);
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
        lemma_mod_small_int(h_start[0] as int, 0x0800_0000);
        lemma_mod_small_int(h_start[1] as int, 0x0800_0000);
        lemma_mod_small_int(h_start[2] as int, 0x0800_0000);
        lemma_mod_small_int(h_start[3] as int, 0x0800_0000);
        lemma_mod_small_int(h_start[4] as int, 0x0800_0000);
    };
    lemma_poly1305_blocks_from_full_mod(h_t, r[0], r[1], r[2], r[3], r[4], data, 0);
    assert(data.subrange(0, data.len() as int) =~= data);
}

proof fn lemma_zero_xor_u8_cc(x: u8)
    ensures
        (0u8 ^ x) == x,
{
    assert((0u8 ^ x) == x) by (bit_vector);
}

proof fn lemma_poly1305_blocks_mod_step(
    h_old: Seq<u64>,
    h_new: Seq<u64>,
    r: Seq<u64>,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    data: Seq<u8>,
    prev_acc: nat,
)
    requires
        h_old.len() == 5,
        h_new.len() == 5,
        r.len() == 5,
        r0 == ((r[0] as int) % 0x0400_0000) as u64,
        r1 == ((r[1] as int) % 0x0400_0000) as u64,
        r2 == ((r[2] as int) % 0x0400_0000) as u64,
        r3 == ((r[3] as int) % 0x0400_0000) as u64,
        r4 == ((r[4] as int) % 0x0400_0000) as u64,
        h_old[0] < 0x0800_0000u64 && h_old[1] < 0x0800_0000u64 && h_old[2] < 0x0800_0000u64
            && h_old[3] < 0x0800_0000u64 && h_old[4] < 0x0800_0000u64,
        h_new[0] < 0x0800_0000u64 && h_new[1] < 0x0800_0000u64 && h_new[2] < 0x0800_0000u64
            && h_new[3] < 0x0800_0000u64 && h_new[4] < 0x0800_0000u64,
        (spec_poly1305_eval5(
            h_old[0] as int, h_old[1] as int, h_old[2] as int, h_old[3] as int, h_old[4] as int,
        ) % (spec_poly1305_p() as int)) as nat == prev_acc,
        ({
            let spec_h = spec_poly1305_blocks(h_old, r, data, 0x0100_0000u64);
            spec_poly1305_eval5(
                h_new[0] as int, h_new[1] as int, h_new[2] as int, h_new[3] as int, h_new[4] as int,
            ) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(
                    spec_h[0] as int, spec_h[1] as int, spec_h[2] as int,
                    spec_h[3] as int, spec_h[4] as int,
                ) % (spec_poly1305_p() as int)
        }),
    ensures
        ({
            let r_val = spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int) as nat;
            (spec_poly1305_eval5(
                h_new[0] as int, h_new[1] as int, h_new[2] as int, h_new[3] as int, h_new[4] as int,
            ) % (spec_poly1305_p() as int)) as nat
                == spec_rfc8439_poly1305_acc_from(prev_acc, r_val, data + spec_pad16(data.len()), 0)
        }),
{
    let h_t = (h_old[0], h_old[1], h_old[2], h_old[3], h_old[4]);
    assert(spec_poly1305_blocks(h_old, r, data, 0x0100_0000u64) == {
        let fin = spec_poly1305_blocks_from(h_t, r0, r1, r2, r3, r4, data, 0x0100_0000u64, 0);
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
        lemma_mod_small_int(h_old[0] as int, 0x0800_0000);
        lemma_mod_small_int(h_old[1] as int, 0x0800_0000);
        lemma_mod_small_int(h_old[2] as int, 0x0800_0000);
        lemma_mod_small_int(h_old[3] as int, 0x0800_0000);
        lemma_mod_small_int(h_old[4] as int, 0x0800_0000);
    };
    lemma_poly1305_blocks_from_full_mod(h_t, r0, r1, r2, r3, r4, data, 0);
    assert(data.subrange(0, data.len() as int) =~= data);
}

proof fn lemma_poly1305_fast_3step_acc(
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
    otk_view: Seq<u8>,
    r: Seq<u64>,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    h_init: Seq<u64>,
    h_after_aad: Seq<u64>,
    h_after_ct: Seq<u64>,
    h_final: Seq<u64>,
    lens: Seq<u8>,
    al: u64,
    cl: u64,
)
    requires
        otk_view.len() == 32,
        r.len() == 5,
        r0 == (spec_read_u32_le(otk_view, 0) as u64) & 0x03ff_ffffu64,
        r1 == (((spec_read_u32_le(otk_view, 0) as u64) >> 26u64) | ((spec_read_u32_le(otk_view, 4) as u64) << 6u64)) & 0x03ff_ff03u64,
        r2 == (((spec_read_u32_le(otk_view, 4) as u64) >> 20u64) | ((spec_read_u32_le(otk_view, 8) as u64) << 12u64)) & 0x03ff_c0ffu64,
        r3 == (((spec_read_u32_le(otk_view, 8) as u64) >> 14u64) | ((spec_read_u32_le(otk_view, 12) as u64) << 18u64)) & 0x03f0_3fffu64,
        r4 == ((spec_read_u32_le(otk_view, 12) as u64) >> 8u64) & 0x000f_ffffu64,
        r == seq![r0, r1, r2, r3, r4],
        h_init == seq![0u64, 0u64, 0u64, 0u64, 0u64],
        h_after_aad.len() == 5,
        h_after_ct.len() == 5,
        h_final.len() == 5,
        h_after_aad[0] < 0x0400_0000u64 && h_after_aad[1] < 0x0400_0000u64 && h_after_aad[2] < 0x0400_0000u64
            && h_after_aad[3] < 0x0400_0000u64 && h_after_aad[4] < 0x0400_0000u64,
        h_after_ct[0] < 0x0400_0000u64 && h_after_ct[1] < 0x0400_0000u64 && h_after_ct[2] < 0x0400_0000u64
            && h_after_ct[3] < 0x0400_0000u64 && h_after_ct[4] < 0x0400_0000u64,
        h_final[0] < 0x0400_0000u64 && h_final[1] < 0x0400_0000u64 && h_final[2] < 0x0400_0000u64
            && h_final[3] < 0x0400_0000u64 && h_final[4] < 0x0400_0000u64,
        ({
            let spec_h = spec_poly1305_blocks(h_init, r, aad, 0x0100_0000u64);
            spec_poly1305_eval5(h_after_aad[0] as int, h_after_aad[1] as int, h_after_aad[2] as int, h_after_aad[3] as int, h_after_aad[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        ({
            let spec_h = spec_poly1305_blocks(h_after_aad, r, ciphertext, 0x0100_0000u64);
            spec_poly1305_eval5(h_after_ct[0] as int, h_after_ct[1] as int, h_after_ct[2] as int, h_after_ct[3] as int, h_after_ct[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        ({
            let spec_h = spec_poly1305_blocks(h_after_ct, r, lens, 0x0100_0000u64);
            spec_poly1305_eval5(h_final[0] as int, h_final[1] as int, h_final[2] as int, h_final[3] as int, h_final[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        al == aad.len() as u64,
        cl == ciphertext.len() as u64,
        lens == Seq::new(16, |k: int|
            if k < 4 {
                spec_u32_le_byte(((al as int) % 0x1_0000_0000) as u32, k)
            } else if k < 8 {
                spec_u32_le_byte(((al as int) / 0x1_0000_0000) as u32, k - 4)
            } else if k < 12 {
                spec_u32_le_byte(((cl as int) % 0x1_0000_0000) as u32, k - 8)
            } else {
                spec_u32_le_byte(((cl as int) / 0x1_0000_0000) as u32, k - 12)
            }
        ),
    ensures
        ({
            let r_nat = spec_rfc8439_clamp_r(otk_view);
            let mac_data = spec_rfc8439_chacha20_poly1305_mac_data(aad, ciphertext);
            (spec_poly1305_eval5(
                h_final[0] as int, h_final[1] as int, h_final[2] as int, h_final[3] as int, h_final[4] as int,
            ) % (spec_poly1305_p() as int)) as nat
                == spec_rfc8439_poly1305_acc_from(0, r_nat, mac_data, 0)
        }),
{
    lemma_poly1305_constants();
    lemma_poly1305_clamp_r_equiv(otk_view);
    let r_nat = spec_rfc8439_clamp_r(otk_view);
    let p = spec_poly1305_p() as int;
    assert((r0 as int) % 0x0400_0000 == r0 as int) by { lemma_mod_small_int(r0 as int, 0x0400_0000); };
    assert((r1 as int) % 0x0400_0000 == r1 as int) by { lemma_mod_small_int(r1 as int, 0x0400_0000); };
    assert((r2 as int) % 0x0400_0000 == r2 as int) by { lemma_mod_small_int(r2 as int, 0x0400_0000); };
    assert((r3 as int) % 0x0400_0000 == r3 as int) by { lemma_mod_small_int(r3 as int, 0x0400_0000); };
    assert((r4 as int) % 0x0400_0000 == r4 as int) by { lemma_mod_small_int(r4 as int, 0x0400_0000); };
    assert(0int % p == 0) by { lemma_mod_small_int(0, p); };
    lemma_poly1305_blocks_mod_step(h_init, h_after_aad, r, r0, r1, r2, r3, r4, aad, 0);
    let aad_p = aad + spec_pad16(aad.len());
    let a2 = spec_rfc8439_poly1305_acc_from(0, r_nat, aad_p, 0);
    lemma_poly1305_blocks_mod_step(h_after_aad, h_after_ct, r, r0, r1, r2, r3, r4, ciphertext, a2);
    let ct_p = ciphertext + spec_pad16(ciphertext.len());
    let a4 = spec_rfc8439_poly1305_acc_from(a2, r_nat, ct_p, 0);
    lemma_poly1305_blocks_mod_step(h_after_ct, h_final, r, r0, r1, r2, r3, r4, lens, a4);
    lemma_u64_to_le8_eq_words(al);
    lemma_u64_to_le8_eq_words(cl);
    assert(lens =~= spec_u64_to_le8(al) + spec_u64_to_le8(cl));
    assert(spec_pad16(lens.len()) =~= Seq::<u8>::empty());
    assert(lens + spec_pad16(lens.len()) =~= lens);
    let a5 = spec_rfc8439_poly1305_acc_from(a4, r_nat, lens, 0);
    let mac_data = spec_rfc8439_chacha20_poly1305_mac_data(aad, ciphertext);
    assert(mac_data =~= aad_p + (ct_p + lens));
    lemma_rfc8439_acc_concat(0, r_nat, aad_p, ct_p + lens);
    lemma_rfc8439_acc_concat(a2, r_nat, ct_p, lens);
    assert(spec_rfc8439_poly1305_acc_from(0, r_nat, mac_data, 0) == a5);
}

proof fn lemma_chacha20_poly1305_fast_tag_equiv(
    key: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
    otk_view: Seq<u8>,
    r: Seq<u64>,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    h_init: Seq<u64>,
    h_after_aad: Seq<u64>,
    h_after_ct: Seq<u64>,
    h_final: Seq<u64>,
    lens: Seq<u8>,
    al: u64,
    cl: u64,
    s0: u64,
    s1: u64,
    s2: u64,
    s3: u64,
)
    requires
        key.len() == 32,
        nonce.len() == 12,
        otk_view == spec_chacha20_block(key, 0, nonce).subrange(0, 32),
        r.len() == 5,
        r0 == (spec_read_u32_le(otk_view, 0) as u64) & 0x03ff_ffffu64,
        r1 == (((spec_read_u32_le(otk_view, 0) as u64) >> 26u64) | ((spec_read_u32_le(otk_view, 4) as u64) << 6u64)) & 0x03ff_ff03u64,
        r2 == (((spec_read_u32_le(otk_view, 4) as u64) >> 20u64) | ((spec_read_u32_le(otk_view, 8) as u64) << 12u64)) & 0x03ff_c0ffu64,
        r3 == (((spec_read_u32_le(otk_view, 8) as u64) >> 14u64) | ((spec_read_u32_le(otk_view, 12) as u64) << 18u64)) & 0x03f0_3fffu64,
        r4 == ((spec_read_u32_le(otk_view, 12) as u64) >> 8u64) & 0x000f_ffffu64,
        r == seq![r0, r1, r2, r3, r4],
        h_init == seq![0u64, 0u64, 0u64, 0u64, 0u64],
        h_after_aad.len() == 5,
        h_after_ct.len() == 5,
        h_final.len() == 5,
        h_after_aad[0] < 0x0400_0000u64 && h_after_aad[1] < 0x0400_0000u64 && h_after_aad[2] < 0x0400_0000u64
            && h_after_aad[3] < 0x0400_0000u64 && h_after_aad[4] < 0x0400_0000u64,
        h_after_ct[0] < 0x0400_0000u64 && h_after_ct[1] < 0x0400_0000u64 && h_after_ct[2] < 0x0400_0000u64
            && h_after_ct[3] < 0x0400_0000u64 && h_after_ct[4] < 0x0400_0000u64,
        h_final[0] < 0x0400_0000u64 && h_final[1] < 0x0400_0000u64 && h_final[2] < 0x0400_0000u64
            && h_final[3] < 0x0400_0000u64 && h_final[4] < 0x0400_0000u64,
        ({
            let spec_h = spec_poly1305_blocks(h_init, r, aad, 0x0100_0000u64);
            spec_poly1305_eval5(h_after_aad[0] as int, h_after_aad[1] as int, h_after_aad[2] as int, h_after_aad[3] as int, h_after_aad[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        ({
            let spec_h = spec_poly1305_blocks(h_after_aad, r, ciphertext, 0x0100_0000u64);
            spec_poly1305_eval5(h_after_ct[0] as int, h_after_ct[1] as int, h_after_ct[2] as int, h_after_ct[3] as int, h_after_ct[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        ({
            let spec_h = spec_poly1305_blocks(h_after_ct, r, lens, 0x0100_0000u64);
            spec_poly1305_eval5(h_final[0] as int, h_final[1] as int, h_final[2] as int, h_final[3] as int, h_final[4] as int) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        al == aad.len() as u64,
        cl == ciphertext.len() as u64,
        lens == Seq::new(16, |k: int|
            if k < 4 {
                spec_u32_le_byte(((al as int) % 0x1_0000_0000) as u32, k)
            } else if k < 8 {
                spec_u32_le_byte(((al as int) / 0x1_0000_0000) as u32, k - 4)
            } else if k < 12 {
                spec_u32_le_byte(((cl as int) % 0x1_0000_0000) as u32, k - 8)
            } else {
                spec_u32_le_byte(((cl as int) / 0x1_0000_0000) as u32, k - 12)
            }
        ),
        s0 == spec_read_u32_le(otk_view, 16) as u64,
        s1 == spec_read_u32_le(otk_view, 20) as u64,
        s2 == spec_read_u32_le(otk_view, 24) as u64,
        s3 == spec_read_u32_le(otk_view, 28) as u64,
    ensures
        spec_poly1305_finalize(h_final, s0, s1, s2, s3)
            == spec_rfc8439_chacha20_poly1305_tag(key, nonce, aad, ciphertext),
        spec_poly1305_finalize(h_final, s0, s1, s2, s3)
            == spec_chacha20_poly1305_tag(key, nonce, aad, ciphertext),
{
    lemma_poly1305_fast_3step_acc(
        aad, ciphertext, otk_view, r, r0, r1, r2, r3, r4,
        h_init, h_after_aad, h_after_ct, h_final, lens, al, cl,
    );
    lemma_mod_small_int(h_final[0] as int, 0x1000_0000);
    lemma_mod_small_int(h_final[1] as int, 0x1000_0000);
    lemma_mod_small_int(h_final[2] as int, 0x1000_0000);
    lemma_mod_small_int(h_final[3] as int, 0x1000_0000);
    lemma_mod_small_int(h_final[4] as int, 0x1000_0000);
    let s_sub = otk_view.subrange(16, 32);
    lemma_le_bytes_to_nat_16(s_sub);
    assert(spec_read_u32_le(s_sub, 0) == spec_read_u32_le(otk_view, 16));
    assert(spec_read_u32_le(s_sub, 4) == spec_read_u32_le(otk_view, 20));
    assert(spec_read_u32_le(s_sub, 8) == spec_read_u32_le(otk_view, 24));
    assert(spec_read_u32_le(s_sub, 12) == spec_read_u32_le(otk_view, 28));
    lemma_poly1305_finalize_correct(h_final, s0, s1, s2, s3);
    lemma_chacha20_poly1305_tag_rfc8439_equiv(key, nonce, aad, ciphertext);
}

#[inline(always)]
fn zeroize_u32_16(buf: &mut [u32; 16])
    ensures
        forall|k: int| 0 <= k < 16 ==> final(buf)@[k] == 0u32,
{
    observe_zeroized_u32_16(buf);
}

#[inline(never)]
/// @ct_contract(id = AeadChacha20Block, secret(key, nonce))
pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> (out: [u8; 64])
    ensures
        out@ == spec_chacha20_block(key@, counter, nonce@),
{
    let mut init = [0u32; 16];
    init[0] = 0x6170_7865;
    init[1] = 0x3320_646e;
    init[2] = 0x7962_2d32;
    init[3] = 0x6b20_6574;

    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            init@[0] == 0x6170_7865u32,
            init@[1] == 0x3320_646eu32,
            init@[2] == 0x7962_2d32u32,
            init@[3] == 0x6b20_6574u32,
            forall|k: int| 4 <= k < 4 + i ==> init@[k] == spec_read_u32_le(key@, (k - 4) * 4),
        decreases 8 - i,
    {
        init[4 + i] = read_u32_le(key, i * 4);
        i += 1;
    }
    init[12] = counter;
    init[13] = read_u32_le(nonce, 0);
    init[14] = read_u32_le(nonce, 4);
    init[15] = read_u32_le(nonce, 8);
    proof {
        assert(init@ =~= spec_chacha20_init(key@, counter, nonce@));
    }

    let mut w = init;
    let mut r: usize = 0;
    while r < 10
        invariant
            0 <= r <= 10,
            spec_chacha20_rounds_from(w@, r as nat) == spec_chacha20_rounds_from(init@, 0),
        decreases 10 - r,
    {
        let ghost prev_w = w@;
        quarter_round(&mut w, 0, 4, 8, 12);
        quarter_round(&mut w, 1, 5, 9, 13);
        quarter_round(&mut w, 2, 6, 10, 14);
        quarter_round(&mut w, 3, 7, 11, 15);
        quarter_round(&mut w, 0, 5, 10, 15);
        quarter_round(&mut w, 1, 6, 11, 12);
        quarter_round(&mut w, 2, 7, 8, 13);
        quarter_round(&mut w, 3, 4, 9, 14);
        proof {
            assert(w@ == spec_chacha20_double_round(prev_w)) by {
                reveal(spec_chacha20_double_round);
            };
        }
        r += 1;
    }

    let mut out = [0u8; 64];
    let mut j: usize = 0;
    while j < 16
        invariant
            0 <= j <= 16,
            forall|k: int|
                0 <= k < j * 4
                    ==> out@[k] == spec_u32_le_byte(spec_u32_add(w@[k / 4], init@[k / 4]), k % 4),
        decreases 16 - j,
    {
        write_u32_le(&mut out, j * 4, u32_add(w[j], init[j]));
        proof {
            let base = (j * 4) as int;
            assert forall|k: int|
                0 <= k < (j + 1) * 4
                implies out@[k] == spec_u32_le_byte(spec_u32_add(w@[k / 4], init@[k / 4]), k % 4)
            by {
                if k >= base {
                    let off = k - base;
                    assert(0 <= off < 4);
                    assert(k == base + off);
                    assert(k / 4 == j as int);
                    assert(k % 4 == off);
                    assert(out@[base + off] == spec_u32_le_byte(spec_u32_add(w@[j as int], init@[j as int]), off));
                }
            };
        }
        j += 1;
    }
    proof {
        assert(out@ =~= spec_chacha20_block(key@, counter, nonce@));
    }
    zeroize_u32_16(&mut init);
    zeroize_u32_16(&mut w);
    out
}

pub(crate) proof fn lemma_u8_xor_self_cancel(p: u8, s: u8)
    ensures
        ((p ^ s) ^ s) == p,
{
    assert(((p ^ s) ^ s) == p) by (bit_vector);
}

/// Round-trip involution proof for ChaCha20 stream XOR: encrypting then decrypting
/// with the same `(key, initial_counter, nonce)` recovers `plaintext` byte-for-byte.
pub proof fn lemma_chacha20_xor_involution(
    key: Seq<u8>,
    initial_counter: u32,
    nonce: Seq<u8>,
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
                    == (plaintext[k] ^ spec_chacha20_stream_byte(key, initial_counter, nonce, k)),
        forall|k: int|
            0 <= k < plaintext.len()
                ==> #[trigger] decrypted[k]
                    == (ciphertext[k] ^ spec_chacha20_stream_byte(key, initial_counter, nonce, k)),
    ensures
        forall|k: int| 0 <= k < plaintext.len() ==> decrypted[k] == plaintext[k],
        decrypted.subrange(0, plaintext.len() as int) == plaintext,
{
    assert forall|k: int| 0 <= k < plaintext.len() implies decrypted[k] == plaintext[k] by {
        let s = spec_chacha20_stream_byte(key, initial_counter, nonce, k);
        assert(ciphertext[k] == (plaintext[k] ^ s));
        assert(decrypted[k] == (ciphertext[k] ^ s));
        lemma_u8_xor_self_cancel(plaintext[k], s);
    };
    assert(decrypted.subrange(0, plaintext.len() as int) =~= plaintext);
}

pub fn chacha20_xor(
    key: &[u8; 32],
    initial_counter: u32,
    nonce: &[u8; 12],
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
                    == (input@[k] ^ spec_chacha20_stream_byte(key@, initial_counter, nonce@, k)),
        forall|k: int|
            input@.len() <= k < final(output)@.len() ==> final(output)@[k] == old(output)@[k],
{
    let n = input.len();
    let mut pos: usize = 0;
    let mut ctr: u32 = initial_counter;
    while pos < n
        invariant
            0 <= pos <= n,
            n == input@.len(),
            n <= output@.len(),
            output@.len() == old(output)@.len(),
            pos < n ==> pos % 64 == 0,
            pos < n ==> ctr == spec_u32_wrapping_add(initial_counter, (pos as int) / 64),
            forall|k: int|
                0 <= k < pos
                    ==> #[trigger] output@[k]
                        == (input@[k] ^ spec_chacha20_stream_byte(key@, initial_counter, nonce@, k)),
            forall|k: int|
                pos <= k < output@.len() ==> output@[k] == old(output)@[k],
        decreases n - pos,
    {
        let cur_ctr = ctr;
        let mut ks = chacha20_block(key, cur_ctr, nonce);
        ctr = u32_add(cur_ctr, 1);
        let rem = n - pos;
        let chunk = if rem < 64 { rem } else { 64 };
        let mut i: usize = 0;
        while i < chunk
            invariant
                0 <= i <= chunk,
                chunk <= 64,
                pos + chunk <= n,
                pos % 64 == 0,
                cur_ctr == spec_u32_wrapping_add(initial_counter, (pos as int) / 64),
                ks@ == spec_chacha20_block(key@, cur_ctr, nonce@),
                n == input@.len(),
                n <= output@.len(),
                output@.len() == old(output)@.len(),
                forall|k: int|
                    0 <= k < pos + i
                        ==> #[trigger] output@[k]
                            == (input@[k] ^ spec_chacha20_stream_byte(key@, initial_counter, nonce@, k)),
                forall|k: int|
                    pos + i <= k < output@.len() ==> output@[k] == old(output)@[k],
            decreases chunk - i,
        {
            output[pos + i] = input[pos + i] ^ ks[i];
            proof {
                let idx = (pos + i) as int;
                assert(idx / 64 == (pos as int) / 64);
                assert(idx % 64 == i as int);
            }
            i += 1;
        }
        zeroize_64(&mut ks);
        proof {
            if pos + chunk < n {
                assert(chunk == 64);
                assert(((pos + 64) as int) / 64 == (pos as int) / 64 + 1);
                let x = (initial_counter as int) + (pos as int) / 64;
                assert((((x % 0x1_0000_0000) + 1) % 0x1_0000_0000) == ((x + 1) % 0x1_0000_0000));
            }
        }
        pos = pos + chunk;
    }
}

#[inline]
pub fn mul_limb(h: u64, r_or_s: u64) -> (p: u64)
    requires
        h <= 0x1500_0000u64,
        r_or_s <= 5 * 0x0400_0000u64,
    ensures
        p <= 0x01a4_0000_0000_0000u64,
        p == h * r_or_s,
{
    assert(h * r_or_s <= 0x01a4_0000_0000_0000u64) by (nonlinear_arith)
        requires
            h <= 0x1500_0000u64,
            r_or_s <= 5 * 0x0400_0000u64,
    ;
    h * r_or_s
}

#[verifier::opaque]
pub open spec fn spec_poly1305_block_step(
    h0: u64,
    h1: u64,
    h2: u64,
    h3: u64,
    h4: u64,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    hibi: u64,
) -> (u64, u64, u64, u64, u64) {
    let s1: int = (r1 as int) * 5;
    let s2: int = (r2 as int) * 5;
    let s3: int = (r3 as int) * 5;
    let s4: int = (r4 as int) * 5;

    let b0: int = (t0 as int) % 0x0400_0000;
    let b1: int = (((t0 >> 26u64) | (t1 << 6u64)) as int) % 0x0400_0000;
    let b2: int = (((t1 >> 20u64) | (t2 << 12u64)) as int) % 0x0400_0000;
    let b3: int = (((t2 >> 14u64) | (t3 << 18u64)) as int) % 0x0400_0000;
    let b4: int = ((t3 as int) / 256) + (hibi as int);

    let a0: int = (h0 as int) + b0;
    let a1: int = (h1 as int) + b1;
    let a2: int = (h2 as int) + b2;
    let a3: int = (h3 as int) + b3;
    let a4: int = (h4 as int) + b4;

    let d0: int = a0 * (r0 as int) + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
    let d1: int = a0 * (r1 as int) + a1 * (r0 as int) + a2 * s4 + a3 * s3 + a4 * s2;
    let d2: int = a0 * (r2 as int) + a1 * (r1 as int) + a2 * (r0 as int) + a3 * s4 + a4 * s3;
    let d3: int = a0 * (r3 as int) + a1 * (r2 as int) + a2 * (r1 as int) + a3 * (r0 as int) + a4 * s4;
    let d4: int = a0 * (r4 as int) + a1 * (r3 as int) + a2 * (r2 as int) + a3 * (r1 as int) + a4 * (r0 as int);

    let c0: int = d0 / 0x0400_0000;
    let nh0_a: int = d0 % 0x0400_0000;
    let d1c: int = d1 + c0;
    let c1: int = d1c / 0x0400_0000;
    let nh1_a: int = d1c % 0x0400_0000;
    let d2c: int = d2 + c1;
    let c2: int = d2c / 0x0400_0000;
    let nh2: int = d2c % 0x0400_0000;
    let d3c: int = d3 + c2;
    let c3: int = d3c / 0x0400_0000;
    let nh3: int = d3c % 0x0400_0000;
    let d4c: int = d4 + c3;
    let c4: int = d4c / 0x0400_0000;
    let nh4: int = d4c % 0x0400_0000;
    let h0_raw: int = nh0_a + c4 * 5;
    let c0b: int = h0_raw / 0x0400_0000;
    let nh0: int = h0_raw % 0x0400_0000;
    let nh1: int = (nh1_a + c0b) % 0x1000_0000;
    (nh0 as u64, nh1 as u64, nh2 as u64, nh3 as u64, nh4 as u64)
}

pub open spec fn spec_poly1305_blocks_from(
    h: (u64, u64, u64, u64, u64),
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    data: Seq<u8>,
    hibi: u64,
    pos: nat,
) -> (u64, u64, u64, u64, u64)
    decreases (data.len() - pos),
{
    if pos >= data.len() {
        h
    } else if data.len() - pos >= 16 {
        let p = pos as int;
        let t0 = spec_read_u32_le(data, p) as u64;
        let t1 = spec_read_u32_le(data, p + 4) as u64;
        let t2 = spec_read_u32_le(data, p + 8) as u64;
        let t3 = spec_read_u32_le(data, p + 12) as u64;
        let nh = spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi,
        );
        spec_poly1305_blocks_from(nh, r0, r1, r2, r3, r4, data, hibi, pos + 16)
    } else {
        let rem = (data.len() - pos) as int;
        let pad = Seq::new(16, |k: int| if k < rem { data[(pos as int) + k] } else { 0u8 });
        let t0 = spec_read_u32_le(pad, 0) as u64;
        let t1 = spec_read_u32_le(pad, 4) as u64;
        let t2 = spec_read_u32_le(pad, 8) as u64;
        let t3 = spec_read_u32_le(pad, 12) as u64;
        spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi,
        )
    }
}

#[verifier::opaque]
pub open spec fn spec_poly1305_blocks(
    h: Seq<u64>,
    r: Seq<u64>,
    data: Seq<u8>,
    hibi: u64,
) -> Seq<u64> {
    let r0 = ((r[0] as int) % 0x0400_0000) as u64;
    let r1 = ((r[1] as int) % 0x0400_0000) as u64;
    let r2 = ((r[2] as int) % 0x0400_0000) as u64;
    let r3 = ((r[3] as int) % 0x0400_0000) as u64;
    let r4 = ((r[4] as int) % 0x0400_0000) as u64;
    let init = (
        ((h[0] as int) % 0x0800_0000) as u64,
        ((h[1] as int) % 0x0800_0000) as u64,
        ((h[2] as int) % 0x0800_0000) as u64,
        ((h[3] as int) % 0x0800_0000) as u64,
        ((h[4] as int) % 0x0800_0000) as u64,
    );
    let fin = spec_poly1305_blocks_from(init, r0, r1, r2, r3, r4, data, hibi, 0);
    seq![fin.0, fin.1, fin.2, fin.3, fin.4]
}

#[inline(always)]
fn poly1305_block_step(
    h0: u64,
    h1: u64,
    h2: u64,
    h3: u64,
    h4: u64,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    s1: u64,
    s2: u64,
    s3: u64,
    s4: u64,
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    hibi: u64,
) -> (res: (u64, u64, u64, u64, u64))
    requires
        r0 < 0x0400_0000u64,
        r1 < 0x0400_0000u64,
        r2 < 0x0400_0000u64,
        r3 < 0x0400_0000u64,
        r4 < 0x0400_0000u64,
        s1 == r1 * 5,
        s2 == r2 * 5,
        s3 == r3 * 5,
        s4 == r4 * 5,
        hibi <= 0x0100_0000u64,
        h0 < 0x1000_0000u64,
        h1 < 0x1000_0000u64,
        h2 < 0x1000_0000u64,
        h3 < 0x1000_0000u64,
        h4 < 0x1000_0000u64,
        t0 <= 0xffff_ffffu64,
        t1 <= 0xffff_ffffu64,
        t2 <= 0xffff_ffffu64,
        t3 <= 0xffff_ffffu64,
    ensures
        res == spec_poly1305_block_step(h0, h1, h2, h3, h4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi),
        res.0 < 0x1000_0000u64,
        res.1 < 0x1000_0000u64,
        res.2 < 0x1000_0000u64,
        res.3 < 0x1000_0000u64,
        res.4 < 0x1000_0000u64,
{
    let b0 = t0 % 0x0400_0000u64;
    let b1 = ((t0 >> 26) | (t1 << 6)) % 0x0400_0000u64;
    let b2 = ((t1 >> 20) | (t2 << 12)) % 0x0400_0000u64;
    let b3 = ((t2 >> 14) | (t3 << 18)) % 0x0400_0000u64;
    let b4 = (t3 / 256) + hibi;

    let a0 = h0 + b0;
    let a1 = h1 + b1;
    let a2 = h2 + b2;
    let a3 = h3 + b3;
    let a4 = h4 + b4;

    let d0 = mul_limb(a0, r0) + mul_limb(a1, s4) + mul_limb(a2, s3) + mul_limb(a3, s2) + mul_limb(a4, s1);
    let d1 = mul_limb(a0, r1) + mul_limb(a1, r0) + mul_limb(a2, s4) + mul_limb(a3, s3) + mul_limb(a4, s2);
    let d2 = mul_limb(a0, r2) + mul_limb(a1, r1) + mul_limb(a2, r0) + mul_limb(a3, s4) + mul_limb(a4, s3);
    let d3 = mul_limb(a0, r3) + mul_limb(a1, r2) + mul_limb(a2, r1) + mul_limb(a3, r0) + mul_limb(a4, s4);
    let d4 = mul_limb(a0, r4) + mul_limb(a1, r3) + mul_limb(a2, r2) + mul_limb(a3, r1) + mul_limb(a4, r0);

    let c0 = d0 / 0x0400_0000u64;
    let nh0_a = d0 % 0x0400_0000u64;
    let d1c = d1 + c0;
    let c1 = d1c / 0x0400_0000u64;
    let nh1_a = d1c % 0x0400_0000u64;
    let d2c = d2 + c1;
    let c2 = d2c / 0x0400_0000u64;
    let nh2 = d2c % 0x0400_0000u64;
    let d3c = d3 + c2;
    let c3 = d3c / 0x0400_0000u64;
    let nh3 = d3c % 0x0400_0000u64;
    let d4c = d4 + c3;
    let c4 = d4c / 0x0400_0000u64;
    let nh4 = d4c % 0x0400_0000u64;
    let h0_raw = nh0_a + c4 * 5;
    let c0b = h0_raw / 0x0400_0000u64;
    let nh0 = h0_raw % 0x0400_0000u64;
    let nh1 = (nh1_a + c0b) % 0x1000_0000u64;

    proof {
        reveal(spec_poly1305_block_step);
    }
    (nh0, nh1, nh2, nh3, nh4)
}

/// Poly1305 inner block step: `h = ((h + block) * r) mod (2^130 - 5)` in 5 x 26-bit limbs,
/// processing all full 16-byte blocks of `data` followed by zero-padding any trailing `1..15`
/// bytes to a 16-byte block.
#[inline(never)]
pub fn poly1305_blocks(
    h: &mut [u64; 5],
    r: &[u64; 5],
    data: &[u8],
    hibi: u64,
)
    requires
        hibi <= 0x0100_0000u64,
    ensures
        final(h)@ == spec_poly1305_blocks(old(h)@, r@, data@, hibi),
{
    let r0 = r[0] % 0x0400_0000u64;
    let r1 = r[1] % 0x0400_0000u64;
    let r2 = r[2] % 0x0400_0000u64;
    let r3 = r[3] % 0x0400_0000u64;
    let r4 = r[4] % 0x0400_0000u64;

    let s1 = r1 * 5;
    let s2 = r2 * 5;
    let s3 = r3 * 5;
    let s4 = r4 * 5;

    let mut h0 = h[0] % 0x0800_0000u64;
    let mut h1 = h[1] % 0x0800_0000u64;
    let mut h2 = h[2] % 0x0800_0000u64;
    let mut h3 = h[3] % 0x0800_0000u64;
    let mut h4 = h[4] % 0x0800_0000u64;
    let ghost init_tuple = (h0, h1, h2, h3, h4);

    let n = data.len();
    let mut pos: usize = 0;
    while n - pos >= 16
        invariant
            0 <= pos <= n,
            n == data@.len(),
            r0 < 0x0400_0000u64,
            r1 < 0x0400_0000u64,
            r2 < 0x0400_0000u64,
            r3 < 0x0400_0000u64,
            r4 < 0x0400_0000u64,
            s1 == r1 * 5,
            s2 == r2 * 5,
            s3 == r3 * 5,
            s4 == r4 * 5,
            hibi <= 0x0100_0000u64,
            h0 < 0x1000_0000u64,
            h1 < 0x1000_0000u64,
            h2 < 0x1000_0000u64,
            h3 < 0x1000_0000u64,
            h4 < 0x1000_0000u64,
            spec_poly1305_blocks_from((h0, h1, h2, h3, h4), r0, r1, r2, r3, r4, data@, hibi, pos as nat)
                == spec_poly1305_blocks_from(init_tuple, r0, r1, r2, r3, r4, data@, hibi, 0),
        decreases n - pos,
    {
        let t0 = read_u32_le(data, pos) as u64;
        let t1 = read_u32_le(data, pos + 4) as u64;
        let t2 = read_u32_le(data, pos + 8) as u64;
        let t3 = read_u32_le(data, pos + 12) as u64;
        let (nh0, nh1, nh2, nh3, nh4) = poly1305_block_step(
            h0, h1, h2, h3, h4, r0, r1, r2, r3, r4, s1, s2, s3, s4, t0, t1, t2, t3, hibi,
        );
        h0 = nh0;
        h1 = nh1;
        h2 = nh2;
        h3 = nh3;
        h4 = nh4;
        pos = pos + 16;
    }

    let rem = n - pos;
    if rem > 0 && rem < 16 {
        let mut pad = [0u8; 16];
        let mut j: usize = 0;
        while j < rem
            invariant
                0 <= j <= rem,
                rem < 16,
                pos + rem == n,
                n == data@.len(),
                forall|k: int| 0 <= k < j ==> pad@[k] == data@[pos + k],
                forall|k: int| j <= k < 16 ==> pad@[k] == 0u8,
            decreases rem - j,
        {
            pad[j] = data[pos + j];
            j += 1;
        }
        proof {
            assert(pad@ =~= Seq::new(16, |k: int| if k < (rem as int) { data@[(pos as int) + k] } else { 0u8 }));
        }
        let t0 = read_u32_le(&pad, 0) as u64;
        let t1 = read_u32_le(&pad, 4) as u64;
        let t2 = read_u32_le(&pad, 8) as u64;
        let t3 = read_u32_le(&pad, 12) as u64;
        let (nh0, nh1, nh2, nh3, nh4) = poly1305_block_step(
            h0, h1, h2, h3, h4, r0, r1, r2, r3, r4, s1, s2, s3, s4, t0, t1, t2, t3, hibi,
        );
        h0 = nh0;
        h1 = nh1;
        h2 = nh2;
        h3 = nh3;
        h4 = nh4;
    }

    h[0] = h0;
    h[1] = h1;
    h[2] = h2;
    h[3] = h3;
    h[4] = h4;
    proof {
        reveal(spec_poly1305_blocks);
        assert(h@ =~= seq![h0, h1, h2, h3, h4]);
    }
}

#[verifier::opaque]
pub open spec fn spec_poly1305_reduce_limbs(h: Seq<u64>) -> (u64, u64, u64, u64, u64) {
    let h0_0: int = (h[0] as int) % 0x1000_0000;
    let h1_0: int = (h[1] as int) % 0x1000_0000;
    let h2_0: int = (h[2] as int) % 0x1000_0000;
    let h3_0: int = (h[3] as int) % 0x1000_0000;
    let h4_0: int = (h[4] as int) % 0x1000_0000;

    let c1: int = h1_0 / 0x0400_0000;
    let h1_1: int = h1_0 % 0x0400_0000;
    let h2_1: int = h2_0 + c1;
    let c2: int = h2_1 / 0x0400_0000;
    let h2_2: int = h2_1 % 0x0400_0000;
    let h3_1: int = h3_0 + c2;
    let c3: int = h3_1 / 0x0400_0000;
    let h3_2: int = h3_1 % 0x0400_0000;
    let h4_1: int = h4_0 + c3;
    let c4: int = h4_1 / 0x0400_0000;
    let h4_2: int = h4_1 % 0x0400_0000;
    let h0_1: int = h0_0 + c4 * 5;
    let c0: int = h0_1 / 0x0400_0000;
    let h0_2: int = h0_1 % 0x0400_0000;
    let h1_2: int = h1_1 + c0;
    let c1_2: int = h1_2 / 0x0400_0000;
    let h1_3: int = h1_2 % 0x0400_0000;
    let h2_3: int = h2_2 + c1_2;
    let c2_2: int = h2_3 / 0x0400_0000;
    let h2_4: int = h2_3 % 0x0400_0000;
    let h3_3: int = h3_2 + c2_2;
    let c3_2: int = h3_3 / 0x0400_0000;
    let h3_4: int = h3_3 % 0x0400_0000;
    let h4_3: int = h4_2 + c3_2;

    let g0_0: int = h0_2 + 5;
    let cg0: int = g0_0 / 0x0400_0000;
    let g0: int = g0_0 % 0x0400_0000;
    let g1_0: int = h1_3 + cg0;
    let cg1: int = g1_0 / 0x0400_0000;
    let g1: int = g1_0 % 0x0400_0000;
    let g2_0: int = h2_4 + cg1;
    let cg2: int = g2_0 / 0x0400_0000;
    let g2: int = g2_0 % 0x0400_0000;
    let g3_0: int = h3_4 + cg2;
    let cg3: int = g3_0 / 0x0400_0000;
    let g3: int = g3_0 % 0x0400_0000;
    let g4: int = h4_3 + cg3;

    let take_g: u64 = ((g4 as u64) >> 26u64) & 1u64;
    let g4_rem: int = g4 % 0x0400_0000;
    if take_g == 0u64 {
        (h0_2 as u64, h1_3 as u64, h2_4 as u64, h3_4 as u64, h4_3 as u64)
    } else {
        (g0 as u64, g1 as u64, g2 as u64, g3 as u64, g4_rem as u64)
    }
}

#[verifier::opaque]
pub open spec fn spec_poly1305_finalize(
    h: Seq<u64>,
    s0: u64,
    s1: u64,
    s2: u64,
    s3: u64,
) -> Seq<u8> {
    let (fh0, fh1, fh2, fh3, fh4) = spec_poly1305_reduce_limbs(h);
    let w0: int = (((fh0 | (fh1 << 26u64)) as int) % 0x1_0000_0000) + (s0 as int);
    let w1: int = ((((fh1 >> 6u64) | (fh2 << 20u64)) as int) % 0x1_0000_0000) + (s1 as int) + (w0 / 0x1_0000_0000);
    let w2: int = ((((fh2 >> 12u64) | (fh3 << 14u64)) as int) % 0x1_0000_0000) + (s2 as int) + (w1 / 0x1_0000_0000);
    let w3: int = ((((fh3 >> 18u64) | (fh4 << 8u64)) as int) % 0x1_0000_0000) + (s3 as int) + (w2 / 0x1_0000_0000);

    let v0 = (w0 % 0x1_0000_0000) as u32;
    let v1 = (w1 % 0x1_0000_0000) as u32;
    let v2 = (w2 % 0x1_0000_0000) as u32;
    let v3 = (w3 % 0x1_0000_0000) as u32;
    Seq::new(16, |k: int|
        if k < 4 {
            spec_u32_le_byte(v0, k)
        } else if k < 8 {
            spec_u32_le_byte(v1, k - 4)
        } else if k < 12 {
            spec_u32_le_byte(v2, k - 8)
        } else {
            spec_u32_le_byte(v3, k - 12)
        }
    )
}

/// Finalize Poly1305 accumulator `h` mod `(2^130 - 5)` and add pad words `s0..s3`.
#[inline(never)]
pub fn poly1305_finalize(
    h: &[u64; 5],
    s0: u64,
    s1: u64,
    s2: u64,
    s3: u64,
) -> (tag: [u8; 16])
    requires
        s0 <= 0xffff_ffffu64,
        s1 <= 0xffff_ffffu64,
        s2 <= 0xffff_ffffu64,
        s3 <= 0xffff_ffffu64,
    ensures
        tag@ == spec_poly1305_finalize(h@, s0, s1, s2, s3),
{
    let mut h0 = h[0] % 0x1000_0000u64;
    let mut h1 = h[1] % 0x1000_0000u64;
    let mut h2 = h[2] % 0x1000_0000u64;
    let mut h3 = h[3] % 0x1000_0000u64;
    let mut h4 = h[4] % 0x1000_0000u64;

    let c = h1 / 0x0400_0000u64;
    h1 = h1 % 0x0400_0000u64;
    h2 = h2 + c;
    let c = h2 / 0x0400_0000u64;
    h2 = h2 % 0x0400_0000u64;
    h3 = h3 + c;
    let c = h3 / 0x0400_0000u64;
    h3 = h3 % 0x0400_0000u64;
    h4 = h4 + c;
    let c = h4 / 0x0400_0000u64;
    h4 = h4 % 0x0400_0000u64;
    h0 = h0 + c * 5;
    let c = h0 / 0x0400_0000u64;
    h0 = h0 % 0x0400_0000u64;
    h1 = h1 + c;
    let c = h1 / 0x0400_0000u64;
    h1 = h1 % 0x0400_0000u64;
    h2 = h2 + c;
    let c = h2 / 0x0400_0000u64;
    h2 = h2 % 0x0400_0000u64;
    h3 = h3 + c;
    let c = h3 / 0x0400_0000u64;
    h3 = h3 % 0x0400_0000u64;
    h4 = h4 + c;

    let mut g0 = h0 + 5;
    let c = g0 / 0x0400_0000u64;
    g0 = g0 % 0x0400_0000u64;
    let mut g1 = h1 + c;
    let c = g1 / 0x0400_0000u64;
    g1 = g1 % 0x0400_0000u64;
    let mut g2 = h2 + c;
    let c = g2 / 0x0400_0000u64;
    g2 = g2 % 0x0400_0000u64;
    let mut g3 = h3 + c;
    let c = g3 / 0x0400_0000u64;
    g3 = g3 % 0x0400_0000u64;
    let g4 = h4 + c;

    let take_g: u64 = (g4 >> 26) & 1;
    assert(take_g <= 1u64) by (bit_vector)
        requires
            take_g == ((g4 >> 26u64) & 1u64),
    ;
    let g4_rem = g4 % 0x0400_0000u64;
    h0 = ct_select_u64(h0, g0, take_g);
    h1 = ct_select_u64(h1, g1, take_g);
    h2 = ct_select_u64(h2, g2, take_g);
    h3 = ct_select_u64(h3, g3, take_g);
    h4 = ct_select_u64(h4, g4_rem, take_g);
    proof {
        assert((h0, h1, h2, h3, h4) == spec_poly1305_reduce_limbs(h@)) by {
            reveal(spec_poly1305_reduce_limbs);
        };
    }

    let w0 = ((h0 | (h1 << 26)) % 0x1_0000_0000u64) + s0;
    let w1 = (((h1 >> 6) | (h2 << 20)) % 0x1_0000_0000u64) + s1 + (w0 / 0x1_0000_0000u64);
    let w2 = (((h2 >> 12) | (h3 << 14)) % 0x1_0000_0000u64) + s2 + (w1 / 0x1_0000_0000u64);
    let w3 = (((h3 >> 18) | (h4 << 8)) % 0x1_0000_0000u64) + s3 + (w2 / 0x1_0000_0000u64);

    let mut tag = [0u8; 16];
    write_u32_le(&mut tag, 0, (w0 % 0x1_0000_0000u64) as u32);
    write_u32_le(&mut tag, 4, (w1 % 0x1_0000_0000u64) as u32);
    write_u32_le(&mut tag, 8, (w2 % 0x1_0000_0000u64) as u32);
    write_u32_le(&mut tag, 12, (w3 % 0x1_0000_0000u64) as u32);
    proof {
        reveal(spec_poly1305_finalize);
        assert(tag@ =~= spec_poly1305_finalize(h@, s0, s1, s2, s3));
    }
    tag
}

/// RFC 8439 §2.5 Poly1305 one-time authenticator.
pub open spec fn spec_poly1305_mac(msg: Seq<u8>, key: Seq<u8>) -> Seq<u8> {
    let t0 = spec_read_u32_le(key, 0) as u64;
    let t1 = spec_read_u32_le(key, 4) as u64;
    let t2 = spec_read_u32_le(key, 8) as u64;
    let t3 = spec_read_u32_le(key, 12) as u64;
    let r = seq![
        t0 & 0x03ff_ffffu64,
        ((t0 >> 26) | (t1 << 6)) & 0x03ff_ff03u64,
        ((t1 >> 20) | (t2 << 12)) & 0x03ff_c0ffu64,
        ((t2 >> 14) | (t3 << 18)) & 0x03f0_3fffu64,
        (t3 >> 8) & 0x000f_ffffu64,
    ];
    let h0 = seq![0u64, 0u64, 0u64, 0u64, 0u64];
    let n = msg.len();
    let full_len = n - (n % 16);
    let h1 = if full_len > 0 {
        spec_poly1305_blocks(h0, r, msg.subrange(0, full_len as int), 0x0100_0000u64)
    } else {
        h0
    };
    let rem = n - full_len;
    let h2 = if rem > 0 {
        let last = msg.subrange(full_len as int, n as int)
            + seq![1u8]
            + Seq::new((15 - rem) as nat, |k: int| 0u8);
        spec_poly1305_blocks(h1, r, last, 0)
    } else {
        h1
    };
    spec_poly1305_finalize(
        h2,
        spec_read_u32_le(key, 16) as u64,
        spec_read_u32_le(key, 20) as u64,
        spec_read_u32_le(key, 24) as u64,
        spec_read_u32_le(key, 28) as u64,
    )
}

pub fn poly1305_mac(msg: &[u8], key: &[u8; 32]) -> (tag: [u8; 16])
    ensures
        tag@ == spec_poly1305_mac(msg@, key@),
        tag@ == spec_rfc8439_poly1305_mac(key@, msg@),
{
    let t0 = read_u32_le(key, 0) as u64;
    let t1 = read_u32_le(key, 4) as u64;
    let t2 = read_u32_le(key, 8) as u64;
    let t3 = read_u32_le(key, 12) as u64;

    let r: [u64; 5] = [
        t0 & 0x03ff_ffffu64,
        ((t0 >> 26) | (t1 << 6)) & 0x03ff_ff03u64,
        ((t1 >> 20) | (t2 << 12)) & 0x03ff_c0ffu64,
        ((t2 >> 14) | (t3 << 18)) & 0x03f0_3fffu64,
        (t3 >> 8) & 0x000f_ffffu64,
    ];

    let mut h: [u64; 5] = [0, 0, 0, 0, 0];
    proof {
        assert(h@ =~= seq![0u64, 0u64, 0u64, 0u64, 0u64]);
        assert(r@ =~= seq![
            t0 & 0x03ff_ffffu64,
            ((t0 >> 26) | (t1 << 6)) & 0x03ff_ff03u64,
            ((t1 >> 20) | (t2 << 12)) & 0x03ff_c0ffu64,
            ((t2 >> 14) | (t3 << 18)) & 0x03f0_3fffu64,
            (t3 >> 8) & 0x000f_ffffu64,
        ]);
    }
    let n = msg.len();
    let full_len = n - (n % 16);
    if full_len > 0 {
        poly1305_blocks(&mut h, &r, &msg[..full_len], 0x0100_0000u64);
    }
    let rem = n - full_len;
    if rem > 0 {
        let mut last = [0u8; 16];
        let mut i: usize = 0;
        while i < rem
            invariant
                0 <= i <= rem,
                rem < 16,
                full_len + rem == n,
                n == msg@.len(),
                forall|k: int| 0 <= k < i ==> last@[k] == msg@[full_len + k],
                forall|k: int| i <= k < 16 ==> last@[k] == 0u8,
            decreases rem - i,
        {
            last[i] = msg[full_len + i];
            i += 1;
        }
        last[rem] = 1;
        proof {
            assert(last@ =~= msg@.subrange(full_len as int, n as int)
                + seq![1u8]
                + Seq::new((15 - rem) as nat, |k: int| 0u8));
        }
        poly1305_blocks(&mut h, &r, &last, 0);
    }

    let tag = poly1305_finalize(
        &h,
        read_u32_le(key, 16) as u64,
        read_u32_le(key, 20) as u64,
        read_u32_le(key, 24) as u64,
        read_u32_le(key, 28) as u64,
    );
    proof {
        lemma_poly1305_mac_rfc8439_equiv(msg@, key@);
    }
    tag
}

#[verifier::opaque]
pub open spec fn spec_chacha20_poly1305_tag(
    key: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
) -> Seq<u8> {
    let otk = spec_chacha20_block(key, 0, nonce).subrange(0, 32);
    let t0 = spec_read_u32_le(otk, 0) as u64;
    let t1 = spec_read_u32_le(otk, 4) as u64;
    let t2 = spec_read_u32_le(otk, 8) as u64;
    let t3 = spec_read_u32_le(otk, 12) as u64;
    let r = seq![
        t0 & 0x03ff_ffffu64,
        ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64,
        ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64,
        ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64,
        (t3 >> 8u64) & 0x000f_ffffu64,
    ];
    let h0 = seq![0u64, 0u64, 0u64, 0u64, 0u64];

    let h2 = spec_poly1305_blocks(h0, r, aad, 0x0100_0000u64);
    let h4 = spec_poly1305_blocks(h2, r, ciphertext, 0x0100_0000u64);

    let al = (aad.len() as u64) as int;
    let cl = (ciphertext.len() as u64) as int;
    let v0 = (al % 0x1_0000_0000) as u32;
    let v1 = (al / 0x1_0000_0000) as u32;
    let v2 = (cl % 0x1_0000_0000) as u32;
    let v3 = (cl / 0x1_0000_0000) as u32;
    let lens = Seq::new(16, |k: int|
        if k < 4 {
            spec_u32_le_byte(v0, k)
        } else if k < 8 {
            spec_u32_le_byte(v1, k - 4)
        } else if k < 12 {
            spec_u32_le_byte(v2, k - 8)
        } else {
            spec_u32_le_byte(v3, k - 12)
        }
    );
    let h5 = spec_poly1305_blocks(h4, r, lens, 0x0100_0000u64);
    spec_poly1305_finalize(
        h5,
        spec_read_u32_le(otk, 16) as u64,
        spec_read_u32_le(otk, 20) as u64,
        spec_read_u32_le(otk, 24) as u64,
        spec_read_u32_le(otk, 28) as u64,
    )
}

/// Compute the RFC 8439 §2.8 AEAD Poly1305 tag over `(aad, ciphertext)`.
#[verifier::rlimit(30)]
/// @ct_contract(id = AeadChacha20Poly1305Tag, secret(key, nonce, aad, ciphertext), len(aad = 0..=64, ciphertext = 0..=16640))
pub fn chacha20_poly1305_compute_tag(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
) -> (tag: [u8; 16])
    ensures
        tag@ == spec_chacha20_poly1305_tag(key@, nonce@, aad@, ciphertext@),
        tag@ == spec_rfc8439_chacha20_poly1305_tag(key@, nonce@, aad@, ciphertext@),
{
    let mut otk = [0u8; 32];
    let mut otk_block = [0u8; 64];
    if (tls_simd_caps() & SIMD_CAP_AVX2) != 0 {
        let zero32 = [0u8; 32];
        chacha20_xor_avx2(key, 0, nonce, &zero32, &mut otk);
        proof {
            let exp_blk = spec_chacha20_block(key@, 0, nonce@);
            assert forall|k: int| 0 <= k < 32 implies #[trigger] otk@[k] == exp_blk[k] by {
                lemma_zero_xor_u8_cc(spec_chacha20_stream_byte(key@, 0, nonce@, k));
                assert(k / 64 == 0 && k % 64 == k);
                assert(spec_u32_wrapping_add(0u32, 0) == 0u32);
            };
            assert(otk@ =~= exp_blk.subrange(0, 32));
        }
    } else {
        otk_block = chacha20_block(key, 0, nonce);
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                otk_block@ == spec_chacha20_block(key@, 0, nonce@),
                forall|k: int| 0 <= k < i ==> otk@[k] == otk_block@[k],
            decreases 32 - i,
        {
            otk[i] = otk_block[i];
            i += 1;
        }
    }
    let ghost otk_view = otk@;
    proof {
        assert(otk_view =~= spec_chacha20_block(key@, 0, nonce@).subrange(0, 32));
    }

    let t0 = read_u32_le(&otk, 0) as u64;
    let t1 = read_u32_le(&otk, 4) as u64;
    let t2 = read_u32_le(&otk, 8) as u64;
    let t3 = read_u32_le(&otk, 12) as u64;
    let r0 = t0 & 0x03ff_ffffu64;
    let r1 = ((t0 >> 26) | (t1 << 6)) & 0x03ff_ff03u64;
    let r2 = ((t1 >> 20) | (t2 << 12)) & 0x03ff_c0ffu64;
    let r3 = ((t2 >> 14) | (t3 << 18)) & 0x03f0_3fffu64;
    let r4 = (t3 >> 8) & 0x000f_ffffu64;
    let r: [u64; 5] = [r0, r1, r2, r3, r4];
    let mut h: [u64; 5] = [0, 0, 0, 0, 0];
    proof {
        assert(r@ =~= seq![
            t0 & 0x03ff_ffffu64,
            ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64,
            ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64,
            ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64,
            (t3 >> 8u64) & 0x000f_ffffu64,
        ]);
        assert(h@ =~= seq![0u64, 0u64, 0u64, 0u64, 0u64]);
    }

    // 3. 16-byte length footer: u64_le(aad.len()) || u64_le(ciphertext.len())
    let aad_len = aad.len();
    let ct_len = ciphertext.len();
    let mut lens = [0u8; 16];
    let al = aad_len as u64;
    let cl = ct_len as u64;
    write_u32_le(&mut lens, 0, (al % 0x1_0000_0000u64) as u32);
    write_u32_le(&mut lens, 4, (al / 0x1_0000_0000u64) as u32);
    write_u32_le(&mut lens, 8, (cl % 0x1_0000_0000u64) as u32);
    write_u32_le(&mut lens, 12, (cl / 0x1_0000_0000u64) as u32);
    proof {
        let v0 = ((al as int) % 0x1_0000_0000) as u32;
        let v1 = ((al as int) / 0x1_0000_0000) as u32;
        let v2 = ((cl as int) % 0x1_0000_0000) as u32;
        let v3 = ((cl as int) / 0x1_0000_0000) as u32;
        assert(lens@ =~= Seq::new(16, |k: int|
            if k < 4 {
                spec_u32_le_byte(v0, k)
            } else if k < 8 {
                spec_u32_le_byte(v1, k - 4)
            } else if k < 12 {
                spec_u32_le_byte(v2, k - 8)
            } else {
                spec_u32_le_byte(v3, k - 12)
            }
        ));
    }

    let s0 = read_u32_le(&otk, 16) as u64;
    let s1 = read_u32_le(&otk, 20) as u64;
    let s2 = read_u32_le(&otk, 24) as u64;
    let s3 = read_u32_le(&otk, 28) as u64;

    if has_poly1305_fast_x86() {
        let ghost h_init = h@;
        poly1305_blocks_fast_x86(&mut h, &r, aad, 0x0100_0000u64);
        let ghost h_after_aad = h@;
        if (tls_simd_caps() & SIMD_CAP_AVX2) != 0 && ct_len >= 64 {
            let tail_len = ct_len & 63usize;
            proof {
                assert((ct_len & 63usize) == ct_len % 64usize
                    && (ct_len & 63usize) <= ct_len) by (bit_vector);
            }
            let bulk_len = ct_len - (ct_barrier_u64(tail_len as u64) as usize);
            proof {
                assert(bulk_len == (ct_len / 64usize) * 64usize
                    && bulk_len <= ct_len
                    && bulk_len % 64usize == 0usize);
                assert(r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
                    && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64) by (bit_vector)
                    requires
                        r0 == (t0 & 0x03ff_ffffu64),
                        r1 == (((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64),
                        r2 == (((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64),
                        r3 == (((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64),
                        r4 == ((t3 >> 8u64) & 0x000f_ffffu64);
            }
            let mut r_sched = poly1305_precompute_r4_sched(&r);
            poly1305_blocks_avx2(&mut h, &r_sched, &ciphertext[..bulk_len]);
            let ghost h_after_bulk = h@;
            zeroize_slice(&mut r_sched);
            if tail_len > 0 {
                poly1305_blocks_fast_x86(&mut h, &r, &ciphertext[bulk_len..], 0x0100_0000u64);
            }
            proof {
                assert((ciphertext@.subrange(0, bulk_len as int)).subrange(0, bulk_len as int)
                    =~= ciphertext@.subrange(0, bulk_len as int));
                lemma_poly1305_split_bulk_tail_equiv(
                    h_after_aad, h_after_bulk, h@, r@, ciphertext@, bulk_len as nat,
                );
            }
        } else {
            poly1305_blocks_fast_x86(&mut h, &r, ciphertext, 0x0100_0000u64);
        }
        let ghost h_after_ct = h@;
        poly1305_blocks_fast_x86(&mut h, &r, &lens, 0x0100_0000u64);
        let tag = poly1305_finalize(&h, s0, s1, s2, s3);
        zeroize_64(&mut otk_block);
        zeroize_32(&mut otk);
        proof {
            lemma_chacha20_poly1305_fast_tag_equiv(
                key@, nonce@, aad@, ciphertext@, otk_view,
                r@, r0, r1, r2, r3, r4,
                h_init, h_after_aad, h_after_ct, h@,
                lens@, al, cl, s0, s1, s2, s3,
            );
        }
        return tag;
    }

    // 1. Padded AAD
    poly1305_blocks(&mut h, &r, aad, 0x0100_0000u64);

    // 2. Padded Ciphertext
    poly1305_blocks(&mut h, &r, ciphertext, 0x0100_0000u64);

    // 3. Length footer
    poly1305_blocks(&mut h, &r, &lens, 0x0100_0000u64);

    let tag = poly1305_finalize(&h, s0, s1, s2, s3);
    zeroize_64(&mut otk_block);
    zeroize_32(&mut otk);
    proof {
        reveal(spec_chacha20_poly1305_tag);
        assert(s0 == spec_read_u32_le(otk_view, 16) as u64);
        assert(s1 == spec_read_u32_le(otk_view, 20) as u64);
        assert(s2 == spec_read_u32_le(otk_view, 24) as u64);
        assert(s3 == spec_read_u32_le(otk_view, 28) as u64);
        lemma_chacha20_poly1305_tag_rfc8439_equiv(key@, nonce@, aad@, ciphertext@);
    }
    tag
}

/// Encrypt `plaintext` into `out[..plaintext.len()]` and write the 16-byte tag into
/// `out[plaintext.len()..plaintext.len() + 16]`.
#[inline(never)]
pub fn chacha20_poly1305_encrypt(
    key: &[u8; 32],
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
        forall|k: int|
            0 <= k < plaintext@.len()
                ==> #[trigger] final(out)@[k]
                    == (plaintext@[k] ^ spec_chacha20_stream_byte(key@, 1, nonce@, k)),
        final(out)@.subrange(plaintext@.len() as int, (plaintext@.len() + 16) as int)
            == spec_chacha20_poly1305_tag(
                key@,
                nonce@,
                aad@,
                final(out)@.subrange(0, plaintext@.len() as int),
            ),
        final(out)@.subrange(plaintext@.len() as int, (plaintext@.len() + 16) as int)
            == spec_rfc8439_chacha20_poly1305_tag(
                key@,
                nonce@,
                aad@,
                final(out)@.subrange(0, plaintext@.len() as int),
            ),
{
    let plen = plaintext.len();
    let _out_len = out.len();
    if (tls_simd_caps() & SIMD_CAP_AVX2) != 0 {
        chacha20_xor_avx2(key, 1, nonce, plaintext, out);
    } else {
        chacha20_xor(key, 1, nonce, plaintext, out);
    }
    let ghost ct_seq = out@.subrange(0, plen as int);
    let ct_slice = &out[..plen];
    proof {
        assert(ct_slice@ =~= ct_seq);
    }
    let tag = chacha20_poly1305_compute_tag(key, nonce, aad, ct_slice);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            plen == plaintext@.len(),
            plen + 16 <= _out_len,
            _out_len == out@.len(),
            out@.len() == old(out)@.len(),
            forall|k: int|
                0 <= k < plen
                    ==> #[trigger] out@[k] == ct_seq[k]
                        && out@[k] == (plaintext@[k] ^ spec_chacha20_stream_byte(key@, 1, nonce@, k)),
            forall|k: int| 0 <= k < i ==> out@[plen + k] == tag@[k],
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

/// Authenticate and decrypt `ciphertext_and_tag` into `out[..ciphertext_and_tag.len() - 16]`.
/// Returns `Some(plaintext_len)` iff the 16-byte tag is valid.
pub fn chacha20_poly1305_decrypt(
    key: &[u8; 32],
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
        r matches Some(plen) ==> (
            plen + 16 == ciphertext_and_tag@.len()
            && plen <= final(out)@.len()
            && ciphertext_and_tag@.subrange(plen as int, (plen + 16) as int)
                == spec_chacha20_poly1305_tag(
                    key@,
                    nonce@,
                    aad@,
                    ciphertext_and_tag@.subrange(0, plen as int),
                )
            && ciphertext_and_tag@.subrange(plen as int, (plen + 16) as int)
                == spec_rfc8439_chacha20_poly1305_tag(
                    key@,
                    nonce@,
                    aad@,
                    ciphertext_and_tag@.subrange(0, plen as int),
                )
            && forall|k: int|
                0 <= k < plen
                    ==> #[trigger] final(out)@[k]
                        == (ciphertext_and_tag@[k] ^ spec_chacha20_stream_byte(key@, 1, nonce@, k))
        ),
        r.is_none() <==> (
            ciphertext_and_tag@.len() < 16
            || ciphertext_and_tag@.subrange(
                (ciphertext_and_tag@.len() - 16) as int,
                ciphertext_and_tag@.len() as int,
            ) != spec_chacha20_poly1305_tag(
                key@,
                nonce@,
                aad@,
                ciphertext_and_tag@.subrange(0, (ciphertext_and_tag@.len() - 16) as int),
            )
        ),
        r.is_none() <==> (
            ciphertext_and_tag@.len() < 16
            || ciphertext_and_tag@.subrange(
                (ciphertext_and_tag@.len() - 16) as int,
                ciphertext_and_tag@.len() as int,
            ) != spec_rfc8439_chacha20_poly1305_tag(
                key@,
                nonce@,
                aad@,
                ciphertext_and_tag@.subrange(0, (ciphertext_and_tag@.len() - 16) as int),
            )
        ),
{
    let total = ciphertext_and_tag.len();
    if total < 16 {
        return None;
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
    let expected_tag = chacha20_poly1305_compute_tag(key, nonce, aad, ct);
    if !ct_release_bool(ct_eq_16(&got_tag, &expected_tag)) {
        return None;
    }
    if (tls_simd_caps() & SIMD_CAP_AVX2) != 0 {
        chacha20_xor_avx2(key, 1, nonce, ct, out);
    } else {
        chacha20_xor(key, 1, nonce, ct, out);
    }
    Some(plen)
}

/// Theorem: ChaCha20-Poly1305 AEAD encrypt-then-decrypt round-trip accepts the authentic
/// tag and recovers the exact plaintext sequence.
pub proof fn lemma_chacha20_poly1305_roundtrip(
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
        forall|k: int|
            0 <= k < plaintext.len()
                ==> #[trigger] enc_buf[k] == (plaintext[k] ^ spec_chacha20_stream_byte(key, 1, nonce, k)),
        enc_buf.subrange(plaintext.len() as int, (plaintext.len() + 16) as int)
            == spec_chacha20_poly1305_tag(key, nonce, aad, enc_buf.subrange(0, plaintext.len() as int)),
        ({
            let wire = enc_buf.subrange(0, (plaintext.len() + 16) as int);
            &&& dec_res.is_none() <==> (
                wire.len() < 16
                || wire.subrange((wire.len() - 16) as int, wire.len() as int)
                    != spec_chacha20_poly1305_tag(key, nonce, aad, wire.subrange(0, (wire.len() - 16) as int))
            )
            &&& dec_res matches Some(plen) ==> (
                plen + 16 == wire.len()
                && forall|k: int|
                    0 <= k < plen
                        ==> #[trigger] dec_buf[k] == (wire[k] ^ spec_chacha20_stream_byte(key, 1, nonce, k))
            )
        }),
    ensures
        dec_res == Some(plaintext.len() as usize),
        dec_buf.subrange(0, plaintext.len() as int) == plaintext,
{
    let plen = plaintext.len() as int;
    let wire = enc_buf.subrange(0, plen + 16);
    assert(wire.subrange(0, plen) =~= enc_buf.subrange(0, plen));
    assert(wire.subrange(plen, plen + 16) =~= enc_buf.subrange(plen, plen + 16));
    assert(dec_res.is_some());
    lemma_chacha20_xor_involution(key, 1, nonce, plaintext, wire, dec_buf);
}

// ---------------------------------------------------------------------------
// 2. Transparent RFC 8439 §2.5 / §2.8 Mathematical Spec & Equivalence Proofs
// ---------------------------------------------------------------------------

/// Prime modulus `P = 2^130 - 5` for Poly1305 (RFC 8439 §2.5).
pub open spec fn spec_poly1305_p() -> nat {
    0x3_ffff_ffff_ffff_ffff_ffff_ffff_ffff_fffbnat
}

/// Base `B = 2^26` used by the 5-limb Poly1305 representation.
pub open spec fn spec_poly1305_b1() -> int {
    0x0400_0000int
}

pub open spec fn spec_poly1305_b2() -> int {
    0x0010_0000_0000_0000int
}

pub open spec fn spec_poly1305_b3() -> int {
    0x4000_0000_0000_0000_0000int
}

pub open spec fn spec_poly1305_b4() -> int {
    0x0100_0000_0000_0000_0000_0000_0000int
}

pub open spec fn spec_poly1305_b5() -> int {
    0x04_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// Mathematical value of a 5-limb radix-`2^26` Poly1305 integer.
pub open spec fn spec_poly1305_eval5(h0: int, h1: int, h2: int, h3: int, h4: int) -> int {
    h0
        + h1 * spec_poly1305_b1()
        + h2 * spec_poly1305_b2()
        + h3 * spec_poly1305_b3()
        + h4 * spec_poly1305_b4()
}

/// Little-endian unsigned integer value of byte sequence `b`.
pub open spec fn spec_le_bytes_to_nat(b: Seq<u8>) -> nat
    decreases b.len(),
{
    if b.len() == 0 {
        0nat
    } else {
        (b[0] as nat) + 256nat * spec_le_bytes_to_nat(b.subrange(1, b.len() as int))
    }
}

/// Encode `x mod 2^128` as a 16-byte little-endian sequence.
pub open spec fn spec_nat_to_le16(x: nat) -> Seq<u8> {
    Seq::new(16, |k: int| ((x / spec_pow(256, k as nat)) % 256) as u8)
}

/// RFC 8439 §2.5 byte-level clamping of `key[0..16]`:
/// bytes 3, 7, 11, 15 masked with `0x0f`; bytes 4, 8, 12 masked with `0xfc`.
pub open spec fn spec_rfc8439_clamp_r(key: Seq<u8>) -> nat {
    let r_bytes = Seq::new(16, |i: int|
        if i == 3 || i == 7 || i == 11 || i == 15 {
            key[i] & 0x0fu8
        } else if i == 4 || i == 8 || i == 12 {
            key[i] & 0xfcu8
        } else {
            key[i]
        }
    );
    spec_le_bytes_to_nat(r_bytes)
}

/// RFC 8439 §2.5 Horner polynomial accumulator over `msg[pos..]` in 16-byte blocks
/// (and a final `1..15`-byte block when `msg.len() - pos < 16`).
pub open spec fn spec_rfc8439_poly1305_acc_from(
    a: nat,
    r: nat,
    msg: Seq<u8>,
    pos: nat,
) -> nat
    decreases msg.len() - pos,
{
    if pos >= msg.len() {
        a
    } else {
        let p = spec_poly1305_p();
        let rem = (msg.len() - pos) as nat;
        let chunk_len: nat = if rem < 16 { rem } else { 16 };
        let chunk = msg.subrange(pos as int, (pos + chunk_len) as int);
        let n = spec_le_bytes_to_nat(chunk) + spec_pow(2, 8 * chunk_len);
        let next_a = ((a + n) * r) % p;
        spec_rfc8439_poly1305_acc_from(next_a, r, msg, pos + chunk_len)
    }
}

/// Transparent RFC 8439 §2.5 mathematical specification of Poly1305 over `Z/(2^130 - 5)Z`.
pub open spec fn spec_rfc8439_poly1305_mac(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let r = spec_rfc8439_clamp_r(key);
    let s = spec_le_bytes_to_nat(key.subrange(16, 32));
    let a = spec_rfc8439_poly1305_acc_from(0, r, msg, 0);
    spec_nat_to_le16((a + s) % spec_pow(2, 128))
}

/// RFC 8439 §2.8 zero padding to a 16-byte boundary.
pub open spec fn spec_pad16(len: nat) -> Seq<u8> {
    if len % 16 == 0 {
        Seq::empty()
    } else {
        Seq::new((16 - (len % 16)) as nat, |_k: int| 0u8)
    }
}

/// Encode a 64-bit unsigned integer as 8 little-endian bytes.
pub open spec fn spec_u64_to_le8(v: u64) -> Seq<u8> {
    Seq::new(8, |k: int| ((v as nat / spec_pow(256, k as nat)) % 256) as u8)
}

/// RFC 8439 §2.8 AEAD Poly1305 input message:
/// `aad || pad16(aad) || ciphertext || pad16(ciphertext) || le64(|aad|) || le64(|ciphertext|)`.
pub open spec fn spec_rfc8439_chacha20_poly1305_mac_data(
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
) -> Seq<u8> {
    aad
        + spec_pad16(aad.len())
        + ciphertext
        + spec_pad16(ciphertext.len())
        + spec_u64_to_le8(aad.len() as u64)
        + spec_u64_to_le8(ciphertext.len() as u64)
}

/// Transparent RFC 8439 §2.8 ChaCha20-Poly1305 AEAD tag specification.
pub open spec fn spec_rfc8439_chacha20_poly1305_tag(
    key: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
) -> Seq<u8> {
    let otk = spec_chacha20_block(key, 0, nonce).subrange(0, 32);
    spec_rfc8439_poly1305_mac(otk, spec_rfc8439_chacha20_poly1305_mac_data(aad, ciphertext))
}

proof fn lemma_poly1305_constants()
    ensures
        spec_poly1305_b1() * spec_poly1305_b1() == spec_poly1305_b2(),
        spec_poly1305_b2() * spec_poly1305_b1() == spec_poly1305_b3(),
        spec_poly1305_b3() * spec_poly1305_b1() == spec_poly1305_b4(),
        spec_poly1305_b4() * spec_poly1305_b1() == spec_poly1305_b5(),
        spec_poly1305_b5() - 5 == spec_poly1305_p() as int,
        spec_pow(2, 8) == 256nat,
        spec_pow(2, 26) == 0x0400_0000nat,
        spec_pow(2, 32) == 0x1_0000_0000nat,
        spec_pow(2, 104) == spec_poly1305_b4() as nat,
        spec_pow(2, 128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat,
        spec_pow(2, 130) == spec_poly1305_b5() as nat,
        (spec_pow(2, 130) - 5) == spec_poly1305_p() as int,
        spec_pow(256, 1) == 0x100nat,
        spec_pow(256, 2) == 0x1_0000nat,
        spec_pow(256, 3) == 0x100_0000nat,
        spec_pow(256, 4) == 0x1_0000_0000nat,
        spec_pow(256, 5) == 0x100_0000_0000nat,
        spec_pow(256, 6) == 0x1_0000_0000_0000nat,
        spec_pow(256, 7) == 0x100_0000_0000_0000nat,
        spec_pow(256, 8) == 0x1_0000_0000_0000_0000nat,
        spec_pow(256, 9) == 0x100_0000_0000_0000_0000nat,
        spec_pow(256, 10) == 0x1_0000_0000_0000_0000_0000nat,
        spec_pow(256, 11) == 0x100_0000_0000_0000_0000_0000nat,
        spec_pow(256, 12) == 0x1_0000_0000_0000_0000_0000_0000nat,
        spec_pow(256, 13) == 0x100_0000_0000_0000_0000_0000_0000nat,
        spec_pow(256, 14) == 0x1_0000_0000_0000_0000_0000_0000_0000nat,
        spec_pow(256, 15) == 0x100_0000_0000_0000_0000_0000_0000_0000nat,
{
    assert(spec_pow(2, 8) == 256nat) by { reveal_with_fuel(spec_pow, 9); };
    assert(spec_pow(2, 26) == 0x0400_0000nat) by {
        lemma_pow_add(2, 8, 8);
        lemma_pow_add(2, 16, 8);
        lemma_pow_add(2, 24, 2);
        reveal_with_fuel(spec_pow, 3);
    };
    assert(spec_pow(2, 32) == 0x1_0000_0000nat) by {
        lemma_pow_add(2, 26, 6);
        reveal_with_fuel(spec_pow, 7);
    };
    assert(spec_pow(2, 104) == spec_poly1305_b4() as nat) by {
        lemma_pow_mul(2, 26, 4);
        reveal_with_fuel(spec_pow, 5);
    };
    assert(spec_pow(2, 128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat) by {
        lemma_pow_mul(2, 32, 4);
        reveal_with_fuel(spec_pow, 5);
    };
    assert(spec_pow(2, 130) == spec_poly1305_b5() as nat) by {
        lemma_pow_add(2, 128, 2);
        reveal_with_fuel(spec_pow, 3);
    };
    assert(spec_pow(256, 1) == 0x100nat) by { reveal_with_fuel(spec_pow, 2); };
    assert(spec_pow(256, 2) == 0x1_0000nat) by { reveal_with_fuel(spec_pow, 3); };
    assert(spec_pow(256, 3) == 0x100_0000nat) by { reveal_with_fuel(spec_pow, 4); };
    assert(spec_pow(256, 4) == 0x1_0000_0000nat) by { reveal_with_fuel(spec_pow, 5); };
    assert(spec_pow(256, 5) == 0x100_0000_0000nat) by { reveal_with_fuel(spec_pow, 6); };
    assert(spec_pow(256, 6) == 0x1_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 7); };
    assert(spec_pow(256, 7) == 0x100_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 8); };
    assert(spec_pow(256, 8) == 0x1_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 9); };
    assert(spec_pow(256, 9) == 0x100_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 10); };
    assert(spec_pow(256, 10) == 0x1_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 11); };
    assert(spec_pow(256, 11) == 0x100_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 12); };
    assert(spec_pow(256, 12) == 0x1_0000_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 13); };
    assert(spec_pow(256, 13) == 0x100_0000_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 14); };
    assert(spec_pow(256, 14) == 0x1_0000_0000_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 15); };
    assert(spec_pow(256, 15) == 0x100_0000_0000_0000_0000_0000_0000_0000nat) by { reveal_with_fuel(spec_pow, 16); };
}

proof fn lemma_pow256_eq_pow2_8(k: nat)
    ensures
        spec_pow(256, k) == spec_pow(2, 8 * k),
{
    assert(spec_pow(2, 8) == 256nat) by { reveal_with_fuel(spec_pow, 9); };
    lemma_pow_mul(2, 8, k);
}

proof fn lemma_le_bytes_to_nat_zeros(n: nat)
    ensures
        spec_le_bytes_to_nat(Seq::new(n, |_k: int| 0u8)) == 0nat,
    decreases n,
{
    let z = Seq::new(n, |_k: int| 0u8);
    if n > 0 {
        let z_tail = Seq::new((n - 1) as nat, |_k: int| 0u8);
        assert(z.subrange(1, n as int) =~= z_tail);
        lemma_le_bytes_to_nat_zeros((n - 1) as nat);
    }
}

proof fn lemma_le_bytes_to_nat_concat(a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_le_bytes_to_nat(a + b)
            == spec_le_bytes_to_nat(a) + spec_pow(256, a.len()) * spec_le_bytes_to_nat(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(spec_pow(256, 0) == 1nat);
        assert(spec_le_bytes_to_nat(a) == 0nat);
        assert(1nat * spec_le_bytes_to_nat(b) == spec_le_bytes_to_nat(b));
    } else {
        let a_tail = a.subrange(1, a.len() as int);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a_tail + b);
        assert((a + b)[0] == a[0]);
        lemma_le_bytes_to_nat_concat(a_tail, b);
        let p = spec_pow(256, a_tail.len());
        let lb = spec_le_bytes_to_nat(b);
        assert(spec_pow(256, a.len()) == 256nat * p);
        assert(256nat * (spec_le_bytes_to_nat(a_tail) + p * lb)
            == 256nat * spec_le_bytes_to_nat(a_tail) + (256nat * p) * lb) by (nonlinear_arith);
    }
}

proof fn lemma_read_u32_le_arith(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        (((b0 as u32)
            | ((b1 as u32) << 8u32)
            | ((b2 as u32) << 16u32)
            | ((b3 as u32) << 24u32)) as nat)
            == (b0 as nat)
                + (b1 as nat) * 0x100nat
                + (b2 as nat) * 0x1_0000nat
                + (b3 as nat) * 0x100_0000nat,
{
    let w: u32 = (b0 as u32)
        | ((b1 as u32) << 8u32)
        | ((b2 as u32) << 16u32)
        | ((b3 as u32) << 24u32);
    assert(w == add(
        add(add(b0 as u32, mul(b1 as u32, 0x100u32)), mul(b2 as u32, 0x1_0000u32)),
        mul(b3 as u32, 0x100_0000u32),
    )) by (bit_vector)
        requires
            w == (b0 as u32)
                | ((b1 as u32) << 8u32)
                | ((b2 as u32) << 16u32)
                | ((b3 as u32) << 24u32),
    ;
}

proof fn lemma_le_bytes_to_nat_4(b: Seq<u8>)
    requires
        b.len() == 4,
    ensures
        spec_le_bytes_to_nat(b) == spec_read_u32_le(b, 0) as nat,
{
    assert(spec_le_bytes_to_nat(b)
        == (b[0] as nat) + 256nat * ((b[1] as nat) + 256nat * ((b[2] as nat) + 256nat * (b[3] as nat)))) by {
        assert(b.subrange(1, 4).subrange(1, 3) =~= b.subrange(2, 4));
        assert(b.subrange(2, 4).subrange(1, 2) =~= b.subrange(3, 4));
        assert(b.subrange(3, 4).subrange(1, 1) =~= Seq::<u8>::empty());
        reveal_with_fuel(spec_le_bytes_to_nat, 5);
    };
    lemma_read_u32_le_arith(b[0], b[1], b[2], b[3]);
}

proof fn lemma_le_bytes_to_nat_16(b: Seq<u8>)
    requires
        b.len() == 16,
    ensures
        spec_le_bytes_to_nat(b)
            == (spec_read_u32_le(b, 0) as nat)
                + (spec_read_u32_le(b, 4) as nat) * 0x1_0000_0000nat
                + (spec_read_u32_le(b, 8) as nat) * 0x1_0000_0000_0000_0000nat
                + (spec_read_u32_le(b, 12) as nat) * 0x1_0000_0000_0000_0000_0000_0000nat,
{
    let q0 = b.subrange(0, 4);
    let q1 = b.subrange(4, 8);
    let q2 = b.subrange(8, 12);
    let q3 = b.subrange(12, 16);
    assert(b =~= q0 + (q1 + (q2 + q3)));
    lemma_poly1305_constants();
    lemma_le_bytes_to_nat_4(q0);
    lemma_le_bytes_to_nat_4(q1);
    lemma_le_bytes_to_nat_4(q2);
    lemma_le_bytes_to_nat_4(q3);
    assert(spec_read_u32_le(q0, 0) == spec_read_u32_le(b, 0));
    assert(spec_read_u32_le(q1, 0) == spec_read_u32_le(b, 4));
    assert(spec_read_u32_le(q2, 0) == spec_read_u32_le(b, 8));
    assert(spec_read_u32_le(q3, 0) == spec_read_u32_le(b, 12));
    lemma_le_bytes_to_nat_concat(q2, q3);
    lemma_le_bytes_to_nat_concat(q1, q2 + q3);
    lemma_le_bytes_to_nat_concat(q0, q1 + (q2 + q3));
}

proof fn lemma_u64_split_26(x: u64)
    requires x <= 0xffff_ffffu64,
    ensures
        (x & 0x03ff_ffffu64) < 0x0400_0000u64,
        (x >> 26u64) < 64u64,
        (x as int) == ((x & 0x03ff_ffffu64) as int) + ((x >> 26u64) as int) * 0x0400_0000int,
{
    assert((x & 0x03ff_ffffu64) == x % 0x0400_0000u64 && (x >> 26u64) == x / 0x0400_0000u64) by (bit_vector);
    lemma_mod_div_decomp_int(x as int, 0x0400_0000int);
}

proof fn lemma_u64_split_20(x: u64)
    requires x <= 0xffff_ffffu64,
    ensures
        (x & 0x000f_ffffu64) < 0x0010_0000u64,
        (x >> 20u64) < 4096u64,
        (x as int) == ((x & 0x000f_ffffu64) as int) + ((x >> 20u64) as int) * 0x0010_0000int,
{
    assert((x & 0x000f_ffffu64) == x % 0x0010_0000u64 && (x >> 20u64) == x / 0x0010_0000u64) by (bit_vector);
    lemma_mod_div_decomp_int(x as int, 0x0010_0000int);
}

proof fn lemma_u64_split_14(x: u64)
    requires x <= 0xffff_ffffu64,
    ensures
        (x & 0x0000_3fffu64) < 0x4000u64,
        (x >> 14u64) < 262144u64,
        (x as int) == ((x & 0x0000_3fffu64) as int) + ((x >> 14u64) as int) * 0x4000int,
{
    assert((x & 0x0000_3fffu64) == x % 0x4000u64 && (x >> 14u64) == x / 0x4000u64) by (bit_vector);
    lemma_mod_div_decomp_int(x as int, 0x4000int);
}

proof fn lemma_u64_split_8(x: u64)
    requires x <= 0xffff_ffffu64,
    ensures
        (x & 0x0000_00ffu64) < 0x100u64,
        (x >> 8u64) < 0x0100_0000u64,
        (x >> 8u64) == x / 256u64,
        (x as int) == ((x & 0x0000_00ffu64) as int) + ((x >> 8u64) as int) * 0x100int,
{
    assert((x & 0x0000_00ffu64) == x % 0x100u64 && (x >> 8u64) == x / 256u64) by (bit_vector);
    lemma_mod_div_decomp_int(x as int, 0x100int);
}

proof fn lemma_u64_merge_6(lo: u64, hi: u64)
    requires lo < 64u64, hi <= 0xffff_ffffu64,
    ensures
        ((lo | (hi << 6u64)) % 0x0400_0000u64) < 0x0400_0000u64,
        ((lo | (hi << 6u64)) % 0x0400_0000u64) == lo + (hi & 0x000f_ffffu64) * 64u64,
{
    let m: u64 = hi & 0x000f_ffffu64;
    let out: u64 = lo | (m << 6u64);
    assert(m < 0x0010_0000u64) by (bit_vector) requires m == (hi & 0x000f_ffffu64);
    assert((lo | (hi << 6u64)) % 0x0400_0000u64 == out && out < 0x0400_0000u64) by (bit_vector)
        requires lo < 64u64, m == (hi & 0x000f_ffffu64), out == (lo | (m << 6u64));
    assert((out % 64u64) == lo && (out / 64u64) == m) by (bit_vector)
        requires lo < 64u64, m < 0x0010_0000u64, out == (lo | (m << 6u64));
    lemma_mod_div_decomp_int(out as int, 64int);
}

proof fn lemma_u64_merge_12(lo: u64, hi: u64)
    requires lo < 4096u64, hi <= 0xffff_ffffu64,
    ensures
        ((lo | (hi << 12u64)) % 0x0400_0000u64) < 0x0400_0000u64,
        ((lo | (hi << 12u64)) % 0x0400_0000u64) == lo + (hi & 0x0000_3fffu64) * 4096u64,
{
    let m: u64 = hi & 0x0000_3fffu64;
    let out: u64 = lo | (m << 12u64);
    assert(m < 0x4000u64) by (bit_vector) requires m == (hi & 0x0000_3fffu64);
    assert((lo | (hi << 12u64)) % 0x0400_0000u64 == out && out < 0x0400_0000u64) by (bit_vector)
        requires lo < 4096u64, m == (hi & 0x0000_3fffu64), out == (lo | (m << 12u64));
    assert((out % 4096u64) == lo && (out / 4096u64) == m) by (bit_vector)
        requires lo < 4096u64, m < 0x4000u64, out == (lo | (m << 12u64));
    lemma_mod_div_decomp_int(out as int, 4096int);
}

proof fn lemma_u64_merge_18(lo: u64, hi: u64)
    requires lo < 262144u64, hi <= 0xffff_ffffu64,
    ensures
        ((lo | (hi << 18u64)) % 0x0400_0000u64) < 0x0400_0000u64,
        ((lo | (hi << 18u64)) % 0x0400_0000u64) == lo + (hi & 0x0000_00ffu64) * 262144u64,
{
    let m: u64 = hi & 0x0000_00ffu64;
    let out: u64 = lo | (m << 18u64);
    assert(m < 0x100u64) by (bit_vector) requires m == (hi & 0x0000_00ffu64);
    assert((lo | (hi << 18u64)) % 0x0400_0000u64 == out && out < 0x0400_0000u64) by (bit_vector)
        requires lo < 262144u64, m == (hi & 0x0000_00ffu64), out == (lo | (m << 18u64));
    assert((out % 262144u64) == lo && (out / 262144u64) == m) by (bit_vector)
        requires lo < 262144u64, m < 0x100u64, out == (lo | (m << 18u64));
    lemma_mod_div_decomp_int(out as int, 262144int);
}

proof fn lemma_poly1305_clamp_limbs_bv(t0: u64, t1: u64, t2: u64, t3: u64)
    requires
        t0 <= 0xffff_ffffu64,
        t1 <= 0xffff_ffffu64,
        t2 <= 0xffff_ffffu64,
        t3 <= 0xffff_ffffu64,
    ensures
        ({
            let r0 = t0 & 0x03ff_ffffu64;
            let r1 = ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64;
            let r2 = ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64;
            let r3 = ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64;
            let r4 = (t3 >> 8u64) & 0x000f_ffffu64;
            let c0 = t0 & 0x0fff_ffffu64;
            let c1 = t1 & 0x0fff_fffcu64;
            let c2 = t2 & 0x0fff_fffcu64;
            let c3 = t3 & 0x0fff_fffcu64;
            &&& r0 < 0x0400_0000u64
            &&& r1 < 0x0400_0000u64
            &&& r2 < 0x0400_0000u64
            &&& r3 < 0x0400_0000u64
            &&& r4 < 0x0010_0000u64
            &&& r0 == (c0 & 0x03ff_ffffu64)
            &&& r1 == (((c0 >> 26u64) | (c1 << 6u64)) & 0x03ff_ffffu64)
            &&& r2 == (((c1 >> 20u64) | (c2 << 12u64)) & 0x03ff_ffffu64)
            &&& r3 == (((c2 >> 14u64) | (c3 << 18u64)) & 0x03ff_ffffu64)
            &&& r4 == (c3 >> 8u64)
            &&& (c0 as int) == (r0 as int) + ((c0 >> 26u64) as int) * 0x0400_0000int
            &&& (c1 as int) == ((c1 & 0x000f_ffffu64) as int) + ((c1 >> 20u64) as int) * 0x0010_0000int
            &&& (c2 as int) == ((c2 & 0x0000_3fffu64) as int) + ((c2 >> 14u64) as int) * 0x4000int
            &&& (c3 as int) == ((c3 & 0x0000_00ffu64) as int) + ((c3 >> 8u64) as int) * 0x100int
            &&& (((c0 >> 26u64) | (c1 << 6u64)) & 0x03ff_ffffu64)
                == (c0 >> 26u64) + (c1 & 0x000f_ffffu64) * 64u64
            &&& (((c1 >> 20u64) | (c2 << 12u64)) & 0x03ff_ffffu64)
                == (c1 >> 20u64) + (c2 & 0x0000_3fffu64) * 4096u64
            &&& (((c2 >> 14u64) | (c3 << 18u64)) & 0x03ff_ffffu64)
                == (c2 >> 14u64) + (c3 & 0x0000_00ffu64) * 262144u64
        }),
{
    let c0 = t0 & 0x0fff_ffffu64;
    let c1 = t1 & 0x0fff_fffcu64;
    let c2 = t2 & 0x0fff_fffcu64;
    let c3 = t3 & 0x0fff_fffcu64;
    assert(c0 <= 0x0fff_ffffu64 && (t0 & 0x03ff_ffffu64) == (c0 & 0x03ff_ffffu64)) by (bit_vector)
        requires c0 == (t0 & 0x0fff_ffffu64);
    assert(c1 <= 0x0fff_fffcu64) by (bit_vector) requires c1 == (t1 & 0x0fff_fffcu64);
    assert(c2 <= 0x0fff_fffcu64) by (bit_vector) requires c2 == (t2 & 0x0fff_fffcu64);
    assert(c3 <= 0x0fff_fffcu64) by (bit_vector) requires c3 == (t3 & 0x0fff_fffcu64);

    assert((((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64)
        == ((((t0 & 0x0fff_ffffu64) >> 26u64) | ((t1 & 0x0fff_fffcu64) << 6u64)) & 0x03ff_ffffu64)) by (bit_vector)
        requires t0 <= 0xffff_ffffu64, t1 <= 0xffff_ffffu64;
    assert((((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64)
        == ((((t1 & 0x0fff_fffcu64) >> 20u64) | ((t2 & 0x0fff_fffcu64) << 12u64)) & 0x03ff_ffffu64)) by (bit_vector)
        requires t1 <= 0xffff_ffffu64, t2 <= 0xffff_ffffu64;
    assert((((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64)
        == ((((t2 & 0x0fff_fffcu64) >> 14u64) | ((t3 & 0x0fff_fffcu64) << 18u64)) & 0x03ff_ffffu64)) by (bit_vector)
        requires t2 <= 0xffff_ffffu64, t3 <= 0xffff_ffffu64;
    assert(((t3 >> 8u64) & 0x000f_ffffu64) == ((t3 & 0x0fff_fffcu64) >> 8u64)
        && ((t3 >> 8u64) & 0x000f_ffffu64) < 0x0010_0000u64) by (bit_vector)
        requires t3 <= 0xffff_ffffu64;

    lemma_u64_split_26(c0);
    lemma_u64_split_20(c1);
    lemma_u64_split_14(c2);
    lemma_u64_split_8(c3);
    assert(forall|v: u64| (#[trigger] (v & 0x03ff_ffffu64)) == v % 0x0400_0000u64) by (bit_vector);
    lemma_u64_merge_6(c0 >> 26u64, c1);
    lemma_u64_merge_12(c1 >> 20u64, c2);
    lemma_u64_merge_18(c2 >> 14u64, c3);
}

proof fn lemma_read_u32_le_clamp_word(b0: u8, b1: u8, b2: u8, b3: u8, mask_lo: u8)
    requires
        mask_lo == 0xffu8 || mask_lo == 0xfcu8,
    ensures
        (((b0 & mask_lo) as u32)
            | ((b1 as u32) << 8u32)
            | ((b2 as u32) << 16u32)
            | (((b3 & 0x0fu8) as u32) << 24u32)) as u64
            == ((((b0 as u32)
                | ((b1 as u32) << 8u32)
                | ((b2 as u32) << 16u32)
                | ((b3 as u32) << 24u32)) as u64)
                & (if mask_lo == 0xffu8 { 0x0fff_ffffu64 } else { 0x0fff_fffcu64 })),
{
    assert(
        (((b0 & mask_lo) as u32)
            | ((b1 as u32) << 8u32)
            | ((b2 as u32) << 16u32)
            | (((b3 & 0x0fu8) as u32) << 24u32)) as u64
            == ((((b0 as u32)
                | ((b1 as u32) << 8u32)
                | ((b2 as u32) << 16u32)
                | ((b3 as u32) << 24u32)) as u64)
                & (if mask_lo == 0xffu8 { 0x0fff_ffffu64 } else { 0x0fff_fffcu64 }))
    ) by (bit_vector)
        requires
            mask_lo == 0xffu8 || mask_lo == 0xfcu8,
    ;
}

/// Proves the 5x26-bit clamped `r` limbs evaluate to the RFC 8439 §2.5 clamped integer `r`
/// and satisfy `r_i < 2^26` (`r_4 < 2^20`).
pub proof fn lemma_poly1305_clamp_r_equiv(key: Seq<u8>)
    requires
        key.len() >= 16,
    ensures
        ({
            let t0 = spec_read_u32_le(key, 0) as u64;
            let t1 = spec_read_u32_le(key, 4) as u64;
            let t2 = spec_read_u32_le(key, 8) as u64;
            let t3 = spec_read_u32_le(key, 12) as u64;
            let r0 = t0 & 0x03ff_ffffu64;
            let r1 = ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64;
            let r2 = ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64;
            let r3 = ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64;
            let r4 = (t3 >> 8u64) & 0x000f_ffffu64;
            &&& r0 < 0x0400_0000u64
            &&& r1 < 0x0400_0000u64
            &&& r2 < 0x0400_0000u64
            &&& r3 < 0x0400_0000u64
            &&& r4 < 0x0010_0000u64
            &&& spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int)
                == spec_rfc8439_clamp_r(key) as int
            &&& spec_rfc8439_clamp_r(key)
                == ((spec_le_bytes_to_nat(key.subrange(0, 16)) as u128)
                    & 0x0fff_fffc_0fff_fffc_0fff_fffc_0fff_ffffu128) as nat
        }),
{
    let t0 = spec_read_u32_le(key, 0) as u64;
    let t1 = spec_read_u32_le(key, 4) as u64;
    let t2 = spec_read_u32_le(key, 8) as u64;
    let t3 = spec_read_u32_le(key, 12) as u64;
    let c0 = t0 & 0x0fff_ffffu64;
    let c1 = t1 & 0x0fff_fffcu64;
    let c2 = t2 & 0x0fff_fffcu64;
    let c3 = t3 & 0x0fff_fffcu64;
    lemma_poly1305_clamp_limbs_bv(t0, t1, t2, t3);

    let r_bytes = Seq::new(16, |i: int|
        if i == 3 || i == 7 || i == 11 || i == 15 {
            key[i] & 0x0fu8
        } else if i == 4 || i == 8 || i == 12 {
            key[i] & 0xfcu8
        } else {
            key[i]
        }
    );
    lemma_le_bytes_to_nat_16(r_bytes);
    lemma_read_u32_le_clamp_word(key[0], key[1], key[2], key[3], 0xffu8);
    lemma_read_u32_le_clamp_word(key[4], key[5], key[6], key[7], 0xfcu8);
    lemma_read_u32_le_clamp_word(key[8], key[9], key[10], key[11], 0xfcu8);
    lemma_read_u32_le_clamp_word(key[12], key[13], key[14], key[15], 0xfcu8);
    assert(r_bytes[0] == key[0] && r_bytes[1] == key[1] && r_bytes[2] == key[2] && r_bytes[3] == (key[3] & 0x0fu8));
    assert(r_bytes[4] == (key[4] & 0xfcu8) && r_bytes[5] == key[5] && r_bytes[6] == key[6] && r_bytes[7] == (key[7] & 0x0fu8));
    assert(r_bytes[8] == (key[8] & 0xfcu8) && r_bytes[9] == key[9] && r_bytes[10] == key[10] && r_bytes[11] == (key[11] & 0x0fu8));
    assert(r_bytes[12] == (key[12] & 0xfcu8) && r_bytes[13] == key[13] && r_bytes[14] == key[14] && r_bytes[15] == (key[15] & 0x0fu8));
    assert(spec_read_u32_le(r_bytes, 0) as u64 == c0) by {
        let k0 = key[0];
        assert((k0 & 0xffu8) == k0) by (bit_vector);
    };
    assert(spec_read_u32_le(r_bytes, 4) as u64 == c1);
    assert(spec_read_u32_le(r_bytes, 8) as u64 == c2);
    assert(spec_read_u32_le(r_bytes, 12) as u64 == c3);
    lemma_le_bytes_to_nat_16(key.subrange(0, 16));
    assert(spec_read_u32_le(key.subrange(0, 16), 0) == spec_read_u32_le(key, 0));
    assert(spec_read_u32_le(key.subrange(0, 16), 4) == spec_read_u32_le(key, 4));
    assert(spec_read_u32_le(key.subrange(0, 16), 8) == spec_read_u32_le(key, 8));
    assert(spec_read_u32_le(key.subrange(0, 16), 12) == spec_read_u32_le(key, 12));
    let mask = 0x0fff_fffc_0fff_fffc_0fff_fffc_0fff_ffffu128;
    let u2 = (t2 as u128) | ((t3 as u128) << 32u128);
    let u1 = (t1 as u128) | (u2 << 32u128);
    let u0 = (t0 as u128) | (u1 << 32u128);
    lemma_u128_cons_32(t2 as u128, t3 as u128);
    lemma_u128_cons_32(t1 as u128, u2);
    lemma_u128_cons_32(t0 as u128, u1);
    assert(u0 as nat == spec_le_bytes_to_nat(key.subrange(0, 16)));
    let cu2 = (c2 as u128) | ((c3 as u128) << 32u128);
    let cu1 = (c1 as u128) | (cu2 << 32u128);
    let cu0 = (c0 as u128) | (cu1 << 32u128);
    lemma_u128_cons_32(c2 as u128, c3 as u128);
    lemma_u128_cons_32(c1 as u128, cu2);
    lemma_u128_cons_32(c0 as u128, cu1);
    assert(cu0 as nat == spec_rfc8439_clamp_r(key));
    assert((u0 & mask) == cu0) by {
        assert((u2 & 0x0fff_fffc_0fff_fffcu128) == cu2) by (bit_vector)
            requires t2 <= 0xffff_ffffu64, t3 <= 0xffff_ffffu64,
                c2 == (t2 & 0x0fff_fffcu64), c3 == (t3 & 0x0fff_fffcu64),
                u2 == ((t2 as u128) | ((t3 as u128) << 32u128)),
                cu2 == ((c2 as u128) | ((c3 as u128) << 32u128));
        assert((u1 & 0x0fff_fffc_0fff_fffc_0fff_fffcu128) == cu1) by (bit_vector)
            requires t1 <= 0xffff_ffffu64, c1 == (t1 & 0x0fff_fffcu64),
                u2 <= 0xffff_ffff_ffff_ffffu128,
                u1 == ((t1 as u128) | (u2 << 32u128)),
                cu2 == (u2 & 0x0fff_fffc_0fff_fffcu128),
                cu1 == ((c1 as u128) | (cu2 << 32u128));
        assert((u0 & mask) == cu0) by (bit_vector)
            requires t0 <= 0xffff_ffffu64, c0 == (t0 & 0x0fff_ffffu64),
                u1 <= 0xffff_ffff_ffff_ffff_ffff_ffffu128,
                mask == 0x0fff_fffc_0fff_fffc_0fff_fffc_0fff_ffffu128,
                u0 == ((t0 as u128) | (u1 << 32u128)),
                cu1 == (u1 & 0x0fff_fffc_0fff_fffc_0fff_fffcu128),
                cu0 == ((c0 as u128) | (cu1 << 32u128));
    };
}

proof fn lemma_u128_cons_32(lo: u128, hi: u128)
    requires
        lo <= 0xffff_ffffu128,
        hi <= 0xffff_ffff_ffff_ffff_ffff_ffffu128,
    ensures
        ((lo | (hi << 32u128)) as int) == (lo as int) + (hi as int) * 0x1_0000_0000int,
{
    let out: u128 = lo | (hi << 32u128);
    assert((out % 0x1_0000_0000u128) == lo && (out / 0x1_0000_0000u128) == hi) by (bit_vector)
        requires
            lo <= 0xffff_ffffu128,
            hi <= 0xffff_ffff_ffff_ffff_ffff_ffffu128,
            out == (lo | (hi << 32u128));
    lemma_mod_div_decomp_int(out as int, 0x1_0000_0000int);
}

proof fn lemma_poly1305_block_limbs_bv(t0: u64, t1: u64, t2: u64, t3: u64)
    requires
        t0 <= 0xffff_ffffu64,
        t1 <= 0xffff_ffffu64,
        t2 <= 0xffff_ffffu64,
        t3 <= 0xffff_ffffu64,
    ensures
        ({
            let b0 = t0 % 0x0400_0000u64;
            let b1 = ((t0 >> 26u64) | (t1 << 6u64)) % 0x0400_0000u64;
            let b2 = ((t1 >> 20u64) | (t2 << 12u64)) % 0x0400_0000u64;
            let b3 = ((t2 >> 14u64) | (t3 << 18u64)) % 0x0400_0000u64;
            let b4_lo = t3 / 256u64;
            &&& b0 < 0x0400_0000u64
            &&& b1 < 0x0400_0000u64
            &&& b2 < 0x0400_0000u64
            &&& b3 < 0x0400_0000u64
            &&& b4_lo < 0x0100_0000u64
            &&& (t0 as int) == (b0 as int) + ((t0 >> 26u64) as int) * 0x0400_0000int
            &&& (t1 as int) == ((t1 & 0x000f_ffffu64) as int) + ((t1 >> 20u64) as int) * 0x0010_0000int
            &&& (t2 as int) == ((t2 & 0x0000_3fffu64) as int) + ((t2 >> 14u64) as int) * 0x4000int
            &&& (t3 as int) == ((t3 & 0x0000_00ffu64) as int) + (b4_lo as int) * 0x100int
            &&& b1 == (t0 >> 26u64) + (t1 & 0x000f_ffffu64) * 64u64
            &&& b2 == (t1 >> 20u64) + (t2 & 0x0000_3fffu64) * 4096u64
            &&& b3 == (t2 >> 14u64) + (t3 & 0x0000_00ffu64) * 262144u64
        }),
{
    lemma_u64_split_26(t0);
    lemma_u64_split_20(t1);
    lemma_u64_split_14(t2);
    lemma_u64_split_8(t3);
    assert((t0 & 0x03ff_ffffu64) == t0 % 0x0400_0000u64) by (bit_vector);
    lemma_u64_merge_6(t0 >> 26u64, t1);
    lemma_u64_merge_12(t1 >> 20u64, t2);
    lemma_u64_merge_18(t2 >> 14u64, t3);
}

proof fn lemma_mul_lt_5b2(a: int, r: int)
    requires
        0 <= a && a < 5 * 0x0400_0000int,
        0 <= r && r < 0x0400_0000int,
    ensures
        0 <= a * r && a * r < 5 * spec_poly1305_b2(),
{
    assert(0 <= a * r && a * r < 5 * spec_poly1305_b2()) by (nonlinear_arith)
        requires
            0 <= a && a < 5 * 0x0400_0000int,
            0 <= r && r < 0x0400_0000int,
            spec_poly1305_b2() == 0x0400_0000int * 0x0400_0000int,
    ;
}

proof fn lemma_mul_add5_lhs(x0: int, x1: int, x2: int, x3: int, x4: int, y: int)
    ensures
        (x0 + x1 + x2 + x3 + x4) * y == x0 * y + x1 * y + x2 * y + x3 * y + x4 * y,
{
    assert((x0 + x1 + x2 + x3 + x4) * y == x0 * y + x1 * y + x2 * y + x3 * y + x4 * y)
        by (nonlinear_arith);
}

proof fn lemma_mul_add5_rhs(x: int, y0: int, y1: int, y2: int, y3: int, y4: int)
    ensures
        x * (y0 + y1 + y2 + y3 + y4) == x * y0 + x * y1 + x * y2 + x * y3 + x * y4,
{
    assert(x * (y0 + y1 + y2 + y3 + y4) == x * y0 + x * y1 + x * y2 + x * y3 + x * y4)
        by (nonlinear_arith);
}

proof fn lemma_mul_const_l(c: int, x: int, y: int)
    ensures
        (x * c) * y == (x * y) * c,
        x * (y * c) == (x * y) * c,
{
    assert((x * c) * y == (x * y) * c && x * (y * c) == (x * y) * c) by (nonlinear_arith);
}

proof fn lemma_poly1305_mul_reduce_identity(
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    r0: int,
    r1: int,
    r2: int,
    r3: int,
    r4: int,
)
    ensures
        ({
            let d0 = a0 * r0 + a1 * (r4 * 5) + a2 * (r3 * 5) + a3 * (r2 * 5) + a4 * (r1 * 5);
            let d1 = a0 * r1 + a1 * r0 + a2 * (r4 * 5) + a3 * (r3 * 5) + a4 * (r2 * 5);
            let d2 = a0 * r2 + a1 * r1 + a2 * r0 + a3 * (r4 * 5) + a4 * (r3 * 5);
            let d3 = a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * (r4 * 5);
            let d4 = a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0;
            let hi = (a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1)
                + (a2 * r4 + a3 * r3 + a4 * r2) * spec_poly1305_b1()
                + (a3 * r4 + a4 * r3) * spec_poly1305_b2()
                + (a4 * r4) * spec_poly1305_b3();
            spec_poly1305_eval5(a0, a1, a2, a3, a4) * spec_poly1305_eval5(r0, r1, r2, r3, r4)
                - spec_poly1305_eval5(d0, d1, d2, d3, d4)
                == hi * (spec_poly1305_p() as int)
        }),
{
    let b1 = spec_poly1305_b1();
    let b2 = spec_poly1305_b2();
    let b3 = spec_poly1305_b3();
    let b4 = spec_poly1305_b4();
    let b5 = spec_poly1305_b5();
    let p = spec_poly1305_p() as int;
    let r = spec_poly1305_eval5(r0, r1, r2, r3, r4);
    lemma_mul_add5_lhs(a0, a1 * b1, a2 * b2, a3 * b3, a4 * b4, r);
    lemma_mul_const_l(b1, a1, r);
    lemma_mul_const_l(b2, a2, r);
    lemma_mul_const_l(b3, a3, r);
    lemma_mul_const_l(b4, a4, r);

    lemma_mul_add5_rhs(a0, r0, r1 * b1, r2 * b2, r3 * b3, r4 * b4);
    lemma_mul_add5_rhs(a1, r0, r1 * b1, r2 * b2, r3 * b3, r4 * b4);
    lemma_mul_add5_rhs(a2, r0, r1 * b1, r2 * b2, r3 * b3, r4 * b4);
    lemma_mul_add5_rhs(a3, r0, r1 * b1, r2 * b2, r3 * b3, r4 * b4);
    lemma_mul_add5_rhs(a4, r0, r1 * b1, r2 * b2, r3 * b3, r4 * b4);

    lemma_mul_const_l(b1, a0, r1); lemma_mul_const_l(b2, a0, r2); lemma_mul_const_l(b3, a0, r3); lemma_mul_const_l(b4, a0, r4);
    lemma_mul_const_l(b1, a1, r1); lemma_mul_const_l(b2, a1, r2); lemma_mul_const_l(b3, a1, r3); lemma_mul_const_l(b4, a1, r4);
    lemma_mul_const_l(b1, a2, r1); lemma_mul_const_l(b2, a2, r2); lemma_mul_const_l(b3, a2, r3); lemma_mul_const_l(b4, a2, r4);
    lemma_mul_const_l(b1, a3, r1); lemma_mul_const_l(b2, a3, r2); lemma_mul_const_l(b3, a3, r3); lemma_mul_const_l(b4, a3, r4);
    lemma_mul_const_l(b1, a4, r1); lemma_mul_const_l(b2, a4, r2); lemma_mul_const_l(b3, a4, r3); lemma_mul_const_l(b4, a4, r4);

    lemma_mul_const_l(5, a1, r4); lemma_mul_const_l(5, a2, r3); lemma_mul_const_l(5, a3, r2); lemma_mul_const_l(5, a4, r1);
    lemma_mul_const_l(5, a2, r4); lemma_mul_const_l(5, a3, r3); lemma_mul_const_l(5, a4, r2);
    lemma_mul_const_l(5, a3, r4); lemma_mul_const_l(5, a4, r3);
    lemma_mul_const_l(5, a4, r4);

    assert(b5 == p + 5);
}

/// Proves one `spec_poly1305_block_step` computes `((h + block + hibi*2^104) * r) mod (2^130 - 5)`
/// and maintains tight limb bounds `nh0, nh2, nh3, nh4 < 2^26`, `nh1 < 2^26 + 131 < 2^28`.
pub proof fn lemma_poly1305_block_step_mod(
    h0: u64,
    h1: u64,
    h2: u64,
    h3: u64,
    h4: u64,
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    t0: u64,
    t1: u64,
    t2: u64,
    t3: u64,
    hibi: u64,
)
    requires
        h0 < 0x1000_0000u64,
        h1 < 0x1000_0000u64,
        h2 < 0x1000_0000u64,
        h3 < 0x1000_0000u64,
        h4 < 0x1000_0000u64,
        r0 < 0x0400_0000u64,
        r1 < 0x0400_0000u64,
        r2 < 0x0400_0000u64,
        r3 < 0x0400_0000u64,
        r4 < 0x0400_0000u64,
        t0 <= 0xffff_ffffu64,
        t1 <= 0xffff_ffffu64,
        t2 <= 0xffff_ffffu64,
        t3 <= 0xffff_ffffu64,
        hibi <= 0x0100_0000u64,
    ensures
        ({
            let (nh0, nh1, nh2, nh3, nh4) = spec_poly1305_block_step(
                h0, h1, h2, h3, h4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi,
            );
            let p = spec_poly1305_p() as int;
            let block_val = (t0 as int)
                + (t1 as int) * 0x1_0000_0000int
                + (t2 as int) * 0x1_0000_0000_0000_0000int
                + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int
                + (hibi as int) * spec_poly1305_b4();
            &&& nh0 < 0x0400_0000u64
            &&& nh1 < 0x0400_0083u64
            &&& nh2 < 0x0400_0000u64
            &&& nh3 < 0x0400_0000u64
            &&& nh4 < 0x0400_0000u64
            &&& spec_poly1305_eval5(nh0 as int, nh1 as int, nh2 as int, nh3 as int, nh4 as int) % p
                == ((spec_poly1305_eval5(h0 as int, h1 as int, h2 as int, h3 as int, h4 as int)
                    + block_val)
                    * spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int)) % p
        }),
{
    let b1 = 0x0400_0000int;
    let p = spec_poly1305_p() as int;
    lemma_poly1305_block_limbs_bv(t0, t1, t2, t3);

    let b0: int = (t0 as int) % b1;
    let b1_l: int = (((t0 >> 26u64) | (t1 << 6u64)) as int) % b1;
    let b2_l: int = (((t1 >> 20u64) | (t2 << 12u64)) as int) % b1;
    let b3_l: int = (((t2 >> 14u64) | (t3 << 18u64)) as int) % b1;
    let b4_l: int = ((t3 as int) / 256) + (hibi as int);
    let block_val = (t0 as int)
        + (t1 as int) * 0x1_0000_0000int
        + (t2 as int) * 0x1_0000_0000_0000_0000int
        + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int
        + (hibi as int) * spec_poly1305_b4();
    assert(spec_poly1305_eval5(b0, b1_l, b2_l, b3_l, b4_l) == block_val);

    let a0: int = (h0 as int) + b0;
    let a1: int = (h1 as int) + b1_l;
    let a2: int = (h2 as int) + b2_l;
    let a3: int = (h3 as int) + b3_l;
    let a4: int = (h4 as int) + b4_l;
    assert(0 <= a0 && a0 < 5 * b1);
    assert(0 <= a1 && a1 < 5 * b1);
    assert(0 <= a2 && a2 < 5 * b1);
    assert(0 <= a3 && a3 < 5 * b1);
    assert(0 <= a4 && a4 < 5 * b1);

    let s1: int = (r1 as int) * 5;
    let s2: int = (r2 as int) * 5;
    let s3: int = (r3 as int) * 5;
    let s4: int = (r4 as int) * 5;
    let d0: int = a0 * (r0 as int) + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
    let d1: int = a0 * (r1 as int) + a1 * (r0 as int) + a2 * s4 + a3 * s3 + a4 * s2;
    let d2: int = a0 * (r2 as int) + a1 * (r1 as int) + a2 * (r0 as int) + a3 * s4 + a4 * s3;
    let d3: int = a0 * (r3 as int) + a1 * (r2 as int) + a2 * (r1 as int) + a3 * (r0 as int) + a4 * s4;
    let d4: int = a0 * (r4 as int) + a1 * (r3 as int) + a2 * (r2 as int) + a3 * (r1 as int) + a4 * (r0 as int);

    let b2 = spec_poly1305_b2();
    assert(b2 == b1 * b1);
    lemma_mul_lt_5b2(a0, r0 as int);
    lemma_mul_lt_5b2(a1, r4 as int); lemma_mul_lt_5b2(a2, r3 as int); lemma_mul_lt_5b2(a3, r2 as int); lemma_mul_lt_5b2(a4, r1 as int);
    lemma_mul_const_l(5, a1, r4 as int); lemma_mul_const_l(5, a2, r3 as int); lemma_mul_const_l(5, a3, r2 as int); lemma_mul_const_l(5, a4, r1 as int);
    lemma_mul_lt_5b2(a0, r1 as int); lemma_mul_lt_5b2(a1, r0 as int); lemma_mul_lt_5b2(a2, r4 as int); lemma_mul_lt_5b2(a3, r3 as int); lemma_mul_lt_5b2(a4, r2 as int);
    lemma_mul_const_l(5, a2, r4 as int); lemma_mul_const_l(5, a3, r3 as int); lemma_mul_const_l(5, a4, r2 as int);
    lemma_mul_lt_5b2(a0, r2 as int); lemma_mul_lt_5b2(a1, r1 as int); lemma_mul_lt_5b2(a2, r0 as int); lemma_mul_lt_5b2(a3, r4 as int); lemma_mul_lt_5b2(a4, r3 as int);
    lemma_mul_const_l(5, a3, r4 as int); lemma_mul_const_l(5, a4, r3 as int);
    lemma_mul_lt_5b2(a0, r3 as int); lemma_mul_lt_5b2(a1, r2 as int); lemma_mul_lt_5b2(a2, r1 as int); lemma_mul_lt_5b2(a3, r0 as int); lemma_mul_lt_5b2(a4, r4 as int);
    lemma_mul_const_l(5, a4, r4 as int);
    lemma_mul_lt_5b2(a0, r4 as int); lemma_mul_lt_5b2(a1, r3 as int); lemma_mul_lt_5b2(a2, r2 as int); lemma_mul_lt_5b2(a3, r1 as int); lemma_mul_lt_5b2(a4, r0 as int);
    assert(0 <= d0 && d0 < 105 * b2);
    assert(0 <= d1 && d1 < 85 * b2);
    assert(0 <= d2 && d2 < 65 * b2);
    assert(0 <= d3 && d3 < 45 * b2);
    assert(0 <= d4 && d4 < 25 * b2);

    let c0 = d0 / b1;
    let nh0_a = d0 % b1;
    let d1c = d1 + c0;
    let c1 = d1c / b1;
    let nh1_a = d1c % b1;
    let d2c = d2 + c1;
    let c2 = d2c / b1;
    let nh2 = d2c % b1;
    let d3c = d3 + c2;
    let c3 = d3c / b1;
    let nh3 = d3c % b1;
    let d4c = d4 + c3;
    let c4 = d4c / b1;
    let nh4 = d4c % b1;
    let h0_raw = nh0_a + c4 * 5;
    let c0b = h0_raw / b1;
    let nh0 = h0_raw % b1;
    let nh1_raw = nh1_a + c0b;

    lemma_mod_div_decomp_int(d0, b1);
    lemma_mod_div_decomp_int(d1c, b1);
    lemma_mod_div_decomp_int(d2c, b1);
    lemma_mod_div_decomp_int(d3c, b1);
    lemma_mod_div_decomp_int(d4c, b1);
    lemma_mod_div_decomp_int(h0_raw, b1);

    assert(0 <= c0 && c0 < 105 * b1);
    assert(0 <= c1 && c1 < 86 * b1);
    assert(0 <= c2 && c2 < 66 * b1);
    assert(0 <= c3 && c3 < 46 * b1);
    assert(0 <= c4 && c4 < 26 * b1);
    assert(0 <= c0b && c0b <= 130);
    assert(0 <= nh1_raw && nh1_raw < 0x0400_0083int);
    assert(nh1_raw % 0x1000_0000int == nh1_raw) by {
        lemma_mod_small_int(nh1_raw, 0x1000_0000int);
    };

    assert(spec_poly1305_eval5(d0, d1, d2, d3, d4)
        - spec_poly1305_eval5(nh0, nh1_raw, nh2, nh3, nh4) == c4 * p);
    lemma_poly1305_mul_reduce_identity(a0, a1, a2, a3, a4, r0 as int, r1 as int, r2 as int, r3 as int, r4 as int);
    let hi = (a1 * (r4 as int) + a2 * (r3 as int) + a3 * (r2 as int) + a4 * (r1 as int))
        + (a2 * (r4 as int) + a3 * (r3 as int) + a4 * (r2 as int)) * spec_poly1305_b1()
        + (a3 * (r4 as int) + a4 * (r3 as int)) * spec_poly1305_b2()
        + (a4 * (r4 as int)) * spec_poly1305_b3();
    assert(spec_poly1305_eval5(a0, a1, a2, a3, a4)
        == spec_poly1305_eval5(h0 as int, h1 as int, h2 as int, h3 as int, h4 as int) + block_val);
    assert(
        (spec_poly1305_eval5(h0 as int, h1 as int, h2 as int, h3 as int, h4 as int) + block_val)
            * spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int)
            - spec_poly1305_eval5(nh0, nh1_raw, nh2, nh3, nh4)
            == (hi + c4) * p
    );
    lemma_mod_congruent_eq(
        spec_poly1305_eval5(nh0, nh1_raw, nh2, nh3, nh4),
        (spec_poly1305_eval5(h0 as int, h1 as int, h2 as int, h3 as int, h4 as int) + block_val)
            * spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int),
        hi + c4,
        p,
    );
    assert(spec_poly1305_block_step(
        h0, h1, h2, h3, h4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi,
    ) == (nh0 as u64, nh1_raw as u64, nh2 as u64, nh3 as u64, nh4 as u64)) by {
        reveal(spec_poly1305_block_step);
    };
}

proof fn lemma_rfc8439_acc_concat(a: nat, r: nat, x: Seq<u8>, y: Seq<u8>)
    requires
        x.len() % 16 == 0,
    ensures
        spec_rfc8439_poly1305_acc_from(a, r, x + y, 0)
            == spec_rfc8439_poly1305_acc_from(spec_rfc8439_poly1305_acc_from(a, r, x, 0), r, y, 0),
{
    lemma_rfc8439_acc_concat_from(a, r, x, y, 0);
}

proof fn lemma_rfc8439_acc_shift(a: nat, r: nat, msg: Seq<u8>, off: nat, pos: nat)
    requires
        off + pos <= msg.len(),
    ensures
        spec_rfc8439_poly1305_acc_from(a, r, msg, off + pos)
            == spec_rfc8439_poly1305_acc_from(a, r, msg.subrange(off as int, msg.len() as int), pos),
    decreases msg.len() - (off + pos),
{
    let tail = msg.subrange(off as int, msg.len() as int);
    if off + pos < msg.len() {
        let rem = (msg.len() - (off + pos)) as nat;
        let chunk_len: nat = if rem < 16 { rem } else { 16 };
        assert(msg.subrange((off + pos) as int, (off + pos + chunk_len) as int)
            =~= tail.subrange(pos as int, (pos + chunk_len) as int));
        let p = spec_poly1305_p();
        let chunk = msg.subrange((off + pos) as int, (off + pos + chunk_len) as int);
        let n = spec_le_bytes_to_nat(chunk) + spec_pow(2, 8 * chunk_len);
        let next_a = ((a + n) * r) % p;
        lemma_rfc8439_acc_shift(next_a, r, msg, off, pos + chunk_len);
    }
}

proof fn lemma_rfc8439_acc_concat_from(a: nat, r: nat, x: Seq<u8>, y: Seq<u8>, pos: nat)
    requires
        pos <= x.len(),
        (x.len() - pos) % 16 == 0,
    ensures
        spec_rfc8439_poly1305_acc_from(a, r, x + y, pos)
            == spec_rfc8439_poly1305_acc_from(spec_rfc8439_poly1305_acc_from(a, r, x, pos), r, y, 0),
    decreases x.len() - pos,
{
    let xy = x + y;
    if pos == x.len() {
        assert(xy.subrange(pos as int, xy.len() as int) =~= y);
        lemma_rfc8439_acc_shift(a, r, xy, pos, 0);
    } else {
        let p = spec_poly1305_p();
        assert(xy.subrange(pos as int, (pos + 16) as int) =~= x.subrange(pos as int, (pos + 16) as int));
        let chunk = x.subrange(pos as int, (pos + 16) as int);
        let n = spec_le_bytes_to_nat(chunk) + spec_pow(2, 128);
        let next_a = ((a + n) * r) % p;
        lemma_rfc8439_acc_concat_from(next_a, r, x, y, pos + 16);
    }
}

proof fn lemma_poly1305_blocks_from_full_mod(
    h: (u64, u64, u64, u64, u64),
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    data: Seq<u8>,
    pos: nat,
)
    requires
        h.0 < 0x1000_0000u64 && h.1 < 0x1000_0000u64 && h.2 < 0x1000_0000u64
            && h.3 < 0x1000_0000u64 && h.4 < 0x1000_0000u64,
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
            && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64,
        pos <= data.len(),
    ensures
        ({
            let fin = spec_poly1305_blocks_from(h, r0, r1, r2, r3, r4, data, 0x0100_0000u64, pos);
            let p = spec_poly1305_p() as int;
            let r_val = spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int) as nat;
            let tail = data.subrange(pos as int, data.len() as int);
            let padded = tail + spec_pad16(tail.len());
            &&& fin.0 < 0x1000_0000u64 && fin.1 < 0x1000_0000u64 && fin.2 < 0x1000_0000u64
                && fin.3 < 0x1000_0000u64 && fin.4 < 0x1000_0000u64
            &&& (spec_poly1305_eval5(fin.0 as int, fin.1 as int, fin.2 as int, fin.3 as int, fin.4 as int) % p) as nat
                == spec_rfc8439_poly1305_acc_from(
                    (spec_poly1305_eval5(h.0 as int, h.1 as int, h.2 as int, h.3 as int, h.4 as int) % p) as nat,
                    r_val,
                    padded,
                    0,
                )
        }),
    decreases data.len() - pos,
{
    let p = spec_poly1305_p() as int;
    let r_val = spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int);
    let h_val = spec_poly1305_eval5(h.0 as int, h.1 as int, h.2 as int, h.3 as int, h.4 as int);
    let tail = data.subrange(pos as int, data.len() as int);
    let padded = tail + spec_pad16(tail.len());
    lemma_poly1305_constants();
    if pos >= data.len() {
        assert(tail =~= Seq::<u8>::empty());
        assert(padded =~= Seq::<u8>::empty());
    } else if data.len() - pos >= 16 {
        let p_idx = pos as int;
        let t0 = spec_read_u32_le(data, p_idx) as u64;
        let t1 = spec_read_u32_le(data, p_idx + 4) as u64;
        let t2 = spec_read_u32_le(data, p_idx + 8) as u64;
        let t3 = spec_read_u32_le(data, p_idx + 12) as u64;
        let nh = spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        lemma_poly1305_block_step_mod(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        let chunk = data.subrange(p_idx, p_idx + 16);
        lemma_le_bytes_to_nat_16(chunk);
        assert(spec_read_u32_le(chunk, 0) == spec_read_u32_le(data, p_idx));
        assert(spec_read_u32_le(chunk, 4) == spec_read_u32_le(data, p_idx + 4));
        assert(spec_read_u32_le(chunk, 8) == spec_read_u32_le(data, p_idx + 8));
        assert(spec_read_u32_le(chunk, 12) == spec_read_u32_le(data, p_idx + 12));
        let n_int = (spec_le_bytes_to_nat(chunk) + spec_pow(2, 128)) as int;
        lemma_mod_div_decomp_int(h_val, p);
        lemma_mod_add_int(h_val, h_val % p, n_int, n_int, p);
        lemma_mod_mul_int(h_val + n_int, (h_val % p) + n_int, r_val, r_val, p);
        let next_a = (((h_val % p) as nat + (spec_le_bytes_to_nat(chunk) + spec_pow(2, 128))) * (r_val as nat)) % spec_poly1305_p();
        let nh_val = spec_poly1305_eval5(nh.0 as int, nh.1 as int, nh.2 as int, nh.3 as int, nh.4 as int);
        assert((nh_val % p) as nat == next_a);
        let next_tail = data.subrange((pos + 16) as int, data.len() as int);
        assert(next_tail.len() % 16 == tail.len() % 16);
        let next_padded = next_tail + spec_pad16(next_tail.len());
        assert(padded.len() >= 16);
        assert(padded.subrange(0, 16) =~= chunk);
        assert(padded.subrange(16, padded.len() as int) =~= next_padded);
        lemma_rfc8439_acc_shift(next_a, r_val as nat, padded, 16, 0);
        lemma_poly1305_blocks_from_full_mod(nh, r0, r1, r2, r3, r4, data, pos + 16);
    } else {
        let rem = (data.len() - pos) as int;
        let pad = Seq::new(16, |k: int| if k < rem { data[(pos as int) + k] } else { 0u8 });
        let t0 = spec_read_u32_le(pad, 0) as u64;
        let t1 = spec_read_u32_le(pad, 4) as u64;
        let t2 = spec_read_u32_le(pad, 8) as u64;
        let t3 = spec_read_u32_le(pad, 12) as u64;
        let nh = spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        lemma_poly1305_block_step_mod(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        lemma_le_bytes_to_nat_16(pad);
        assert(padded =~= pad);
        let n_int = (spec_le_bytes_to_nat(pad) + spec_pow(2, 128)) as int;
        lemma_mod_div_decomp_int(h_val, p);
        lemma_mod_add_int(h_val, h_val % p, n_int, n_int, p);
        lemma_mod_mul_int(h_val + n_int, (h_val % p) + n_int, r_val, r_val, p);
        let next_a = (((h_val % p) as nat + (spec_le_bytes_to_nat(pad) + spec_pow(2, 128))) * (r_val as nat)) % spec_poly1305_p();
        assert(h_val >= 0 && r_val >= 0);
        assert(padded.len() == 16);
        assert(padded.subrange(0, 16) =~= pad);
        assert(spec_rfc8439_poly1305_acc_from(next_a, r_val as nat, padded, 16) == next_a);
        assert(spec_rfc8439_poly1305_acc_from((h_val % p) as nat, r_val as nat, padded, 0) == next_a);
    }
}

proof fn lemma_poly1305_blocks_from_last16_mod(
    h: (u64, u64, u64, u64, u64),
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    last: Seq<u8>,
)
    requires
        h.0 < 0x1000_0000u64 && h.1 < 0x1000_0000u64 && h.2 < 0x1000_0000u64
            && h.3 < 0x1000_0000u64 && h.4 < 0x1000_0000u64,
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
            && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64,
        last.len() == 16,
    ensures
        ({
            let fin = spec_poly1305_blocks_from(h, r0, r1, r2, r3, r4, last, 0, 0);
            let p = spec_poly1305_p() as int;
            let r_val = spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int) as nat;
            let h_mod = (spec_poly1305_eval5(h.0 as int, h.1 as int, h.2 as int, h.3 as int, h.4 as int) % p) as nat;
            &&& fin.0 < 0x1000_0000u64 && fin.1 < 0x1000_0000u64 && fin.2 < 0x1000_0000u64
                && fin.3 < 0x1000_0000u64 && fin.4 < 0x1000_0000u64
            &&& (spec_poly1305_eval5(fin.0 as int, fin.1 as int, fin.2 as int, fin.3 as int, fin.4 as int) % p) as nat
                == ((h_mod + spec_le_bytes_to_nat(last)) * r_val) % spec_poly1305_p()
        }),
{
    let p = spec_poly1305_p() as int;
    let t0 = spec_read_u32_le(last, 0) as u64;
    let t1 = spec_read_u32_le(last, 4) as u64;
    let t2 = spec_read_u32_le(last, 8) as u64;
    let t3 = spec_read_u32_le(last, 12) as u64;
    let r_val = spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int);
    let h_val = spec_poly1305_eval5(h.0 as int, h.1 as int, h.2 as int, h.3 as int, h.4 as int);
    let nh = spec_poly1305_block_step(
        h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0,
    );
    lemma_poly1305_block_step_mod(
        h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0,
    );
    assert(spec_poly1305_blocks_from(h, r0, r1, r2, r3, r4, last, 0, 0)
        == spec_poly1305_blocks_from(nh, r0, r1, r2, r3, r4, last, 0, 16));
    assert(spec_poly1305_blocks_from(nh, r0, r1, r2, r3, r4, last, 0, 16) == nh);
    lemma_le_bytes_to_nat_16(last);
    let n_int = spec_le_bytes_to_nat(last) as int;
    assert(h_val >= 0 && r_val >= 0 && n_int >= 0);
    lemma_mod_div_decomp_int(h_val, p);
    lemma_mod_add_int(h_val, h_val % p, n_int, n_int, p);
    lemma_mod_mul_int(h_val + n_int, (h_val % p) + n_int, r_val, r_val, p);
    assert((spec_poly1305_eval5(nh.0 as int, nh.1 as int, nh.2 as int, nh.3 as int, nh.4 as int) % p)
        == (((h_val % p) + n_int) * r_val) % p);
}

/// Proves `spec_poly1305_reduce_limbs` canonically reduces ANY 5-limb input (mod `2^28` per limb)
/// into 5 strict 26-bit limbs `< 2^26` whose integer value equals `eval5(h) mod (2^130 - 5) < 2^130 - 5`.
pub proof fn lemma_poly1305_reduce_limbs_correct(h: Seq<u64>)
    requires
        h.len() == 5,
    ensures
        ({
            let (fh0, fh1, fh2, fh3, fh4) = spec_poly1305_reduce_limbs(h);
            let p = spec_poly1305_p() as int;
            let raw = spec_poly1305_eval5(
                (h[0] as int) % 0x1000_0000,
                (h[1] as int) % 0x1000_0000,
                (h[2] as int) % 0x1000_0000,
                (h[3] as int) % 0x1000_0000,
                (h[4] as int) % 0x1000_0000,
            );
            let val = spec_poly1305_eval5(fh0 as int, fh1 as int, fh2 as int, fh3 as int, fh4 as int);
            &&& fh0 < 0x0400_0000u64
            &&& fh1 < 0x0400_0000u64
            &&& fh2 < 0x0400_0000u64
            &&& fh3 < 0x0400_0000u64
            &&& fh4 < 0x0400_0000u64
            &&& 0 <= val && val < p
            &&& val == raw % p
        }),
{
    let b1 = 0x0400_0000int;
    let b5 = spec_poly1305_b5();
    let p = spec_poly1305_p() as int;

    let h0_0: int = (h[0] as int) % 0x1000_0000;
    let h1_0: int = (h[1] as int) % 0x1000_0000;
    let h2_0: int = (h[2] as int) % 0x1000_0000;
    let h3_0: int = (h[3] as int) % 0x1000_0000;
    let h4_0: int = (h[4] as int) % 0x1000_0000;
    let raw = spec_poly1305_eval5(h0_0, h1_0, h2_0, h3_0, h4_0);

    let c1: int = h1_0 / b1;
    let h1_1: int = h1_0 % b1;
    let h2_1: int = h2_0 + c1;
    let c2: int = h2_1 / b1;
    let h2_2: int = h2_1 % b1;
    let h3_1: int = h3_0 + c2;
    let c3: int = h3_1 / b1;
    let h3_2: int = h3_1 % b1;
    let h4_1: int = h4_0 + c3;
    let c4: int = h4_1 / b1;
    let h4_2: int = h4_1 % b1;
    let h0_1: int = h0_0 + c4 * 5;
    let c0: int = h0_1 / b1;
    let h0_2: int = h0_1 % b1;
    let h1_2: int = h1_1 + c0;
    let c1_2: int = h1_2 / b1;
    let h1_3: int = h1_2 % b1;
    let h2_3: int = h2_2 + c1_2;
    let c2_2: int = h2_3 / b1;
    let h2_4: int = h2_3 % b1;
    let h3_3: int = h3_2 + c2_2;
    let c3_2: int = h3_3 / b1;
    let h3_4: int = h3_3 % b1;
    let h4_3: int = h4_2 + c3_2;

    lemma_mod_div_decomp_int(h1_0, b1);
    lemma_mod_div_decomp_int(h2_1, b1);
    lemma_mod_div_decomp_int(h3_1, b1);
    lemma_mod_div_decomp_int(h4_1, b1);
    lemma_mod_div_decomp_int(h0_1, b1);
    lemma_mod_div_decomp_int(h1_2, b1);
    lemma_mod_div_decomp_int(h2_3, b1);
    lemma_mod_div_decomp_int(h3_3, b1);

    let v = spec_poly1305_eval5(h0_2, h1_3, h2_4, h3_4, h4_3);
    assert(0 <= h1_1 < b1 && 0 <= c1 && c1 <= 3);
    assert(0 <= h2_2 < b1 && 0 <= c2 && c2 <= 4);
    assert(0 <= h3_2 < b1 && 0 <= c3 && c3 <= 4);
    assert(0 <= h4_2 < b1 && 0 <= c4 && c4 <= 4);
    assert(0 <= h0_2 < b1 && 0 <= c0 && c0 <= 4);
    assert(0 <= h1_3 < b1 && 0 <= c1_2 && c1_2 <= 1);
    assert(0 <= h2_4 < b1 && 0 <= c2_2 && c2_2 <= 1);
    assert(0 <= h3_4 < b1 && 0 <= c3_2 && c3_2 <= 1);
    assert(0 <= h4_3 && h4_3 <= b1);
    if h4_3 == b1 {
        assert(c3_2 == 1 && h4_2 == b1 - 1);
        assert(h3_4 == 0 && c2_2 == 1 && h3_2 == b1 - 1);
        assert(h2_4 == 0 && c1_2 == 1 && h2_2 == b1 - 1);
        assert(h1_3 <= 3);
    }
    assert(raw - v == c4 * p);
    lemma_mod_congruent_eq(v, raw, c4, p);

    let g0_0: int = h0_2 + 5;
    let cg0: int = g0_0 / b1;
    let g0: int = g0_0 % b1;
    let g1_0: int = h1_3 + cg0;
    let cg1: int = g1_0 / b1;
    let g1: int = g1_0 % b1;
    let g2_0: int = h2_4 + cg1;
    let cg2: int = g2_0 / b1;
    let g2: int = g2_0 % b1;
    let g3_0: int = h3_4 + cg2;
    let cg3: int = g3_0 / b1;
    let g3: int = g3_0 % b1;
    let g4: int = h4_3 + cg3;

    lemma_mod_div_decomp_int(g0_0, b1);
    lemma_mod_div_decomp_int(g1_0, b1);
    lemma_mod_div_decomp_int(g2_0, b1);
    lemma_mod_div_decomp_int(g3_0, b1);

    assert(0 <= g0 < b1 && 0 <= cg0 <= 1);
    assert(0 <= g1 < b1 && 0 <= cg1 <= 1);
    assert(0 <= g2 < b1 && 0 <= cg2 <= 1);
    assert(0 <= g3 < b1 && 0 <= cg3 <= 1);
    if h4_3 == b1 {
        assert(cg1 == 0 && cg2 == 0 && cg3 == 0 && g4 == b1);
    }
    assert(0 <= g4 && g4 <= b1);
    assert(spec_poly1305_eval5(g0, g1, g2, g3, g4) == v + 5);
    assert(v + 5 < 2 * b5 - 5);
    let g4_u = g4 as u64;
    let take_g: u64 = (g4_u >> 26u64) & 1u64;
    assert((g4_u < 0x0400_0000u64 ==> take_g == 0u64)
        && (g4_u == 0x0400_0000u64 ==> take_g == 1u64)) by (bit_vector)
        requires
            g4_u <= 0x0400_0000u64,
            take_g == ((g4_u >> 26u64) & 1u64),
    ;

    let res = spec_poly1305_reduce_limbs(h);
    assert(res == if take_g == 0u64 {
        (h0_2 as u64, h1_3 as u64, h2_4 as u64, h3_4 as u64, h4_3 as u64)
    } else {
        (g0 as u64, g1 as u64, g2 as u64, g3 as u64, (g4 % b1) as u64)
    }) by {
        reveal(spec_poly1305_reduce_limbs);
    };

    if take_g == 0u64 {
        assert(g4 < b1);
        assert(h4_3 < b1);
        assert(v + 5 < b5) by (nonlinear_arith)
            requires
                b1 == spec_poly1305_b1(),
                spec_poly1305_b2() == b1 * b1,
                spec_poly1305_b3() == spec_poly1305_b2() * b1,
                spec_poly1305_b4() == spec_poly1305_b3() * b1,
                b5 == spec_poly1305_b4() * b1,
                v + 5 == spec_poly1305_eval5(g0, g1, g2, g3, g4),
                0 <= g0 && g0 < b1,
                0 <= g1 && g1 < b1,
                0 <= g2 && g2 < b1,
                0 <= g3 && g3 < b1,
                0 <= g4 && g4 < b1,
        ;
        assert(0 <= v && v < p);
        lemma_mod_small_int(v, p);
    } else {
        assert(g4 == b1);
        assert(g4 % b1 == 0) by {
            lemma_mod_congruent_eq(0, b1, 1, b1);
            lemma_mod_small_int(0, b1);
        };
        let gv = spec_poly1305_eval5(g0, g1, g2, g3, 0);
        assert(gv == v - p) by (nonlinear_arith)
            requires
                b5 == spec_poly1305_b4() * b1,
                p == b5 - 5,
                spec_poly1305_eval5(g0, g1, g2, g3, g4) == v + 5,
                g4 == b1,
                gv == spec_poly1305_eval5(g0, g1, g2, g3, 0),
        ;
        assert(0 <= gv && gv < p);
        lemma_mod_congruent_eq(gv, v, 1, p);
        lemma_mod_small_int(gv, p);
    }
}

proof fn lemma_poly1305_pack_words_bv(fh0: u64, fh1: u64, fh2: u64, fh3: u64, fh4: u64)
    requires
        fh0 < 0x0400_0000u64,
        fh1 < 0x0400_0000u64,
        fh2 < 0x0400_0000u64,
        fh3 < 0x0400_0000u64,
        fh4 < 0x0400_0000u64,
    ensures
        ({
            let u0 = (fh0 | (fh1 << 26u64)) % 0x1_0000_0000u64;
            let u1 = ((fh1 >> 6u64) | (fh2 << 20u64)) % 0x1_0000_0000u64;
            let u2 = ((fh2 >> 12u64) | (fh3 << 14u64)) % 0x1_0000_0000u64;
            let u3 = ((fh3 >> 18u64) | (fh4 << 8u64)) % 0x1_0000_0000u64;
            &&& u0 < 0x1_0000_0000u64
            &&& u1 < 0x1_0000_0000u64
            &&& u2 < 0x1_0000_0000u64
            &&& u3 < 0x1_0000_0000u64
            &&& (fh1 as int) == ((fh1 & 0x3fu64) as int) + ((fh1 >> 6u64) as int) * 64int
            &&& (fh2 as int) == ((fh2 & 0x0fffu64) as int) + ((fh2 >> 12u64) as int) * 4096int
            &&& (fh3 as int) == ((fh3 & 0x0003_ffffu64) as int) + ((fh3 >> 18u64) as int) * 262144int
            &&& (fh4 as int) == ((fh4 & 0x00ff_ffffu64) as int) + ((fh4 >> 24u64) as int) * 0x0100_0000int
            &&& (u0 as int) == (fh0 as int) + ((fh1 & 0x3fu64) as int) * 0x0400_0000int
            &&& (u1 as int) == ((fh1 >> 6u64) as int) + ((fh2 & 0x0fffu64) as int) * 0x0010_0000int
            &&& (u2 as int) == ((fh2 >> 12u64) as int) + ((fh3 & 0x0003_ffffu64) as int) * 0x4000int
            &&& (u3 as int) == ((fh3 >> 18u64) as int) + ((fh4 & 0x00ff_ffffu64) as int) * 0x100int
        }),
{
    assert((fh1 & 0x3fu64) == fh1 % 64u64 && (fh1 >> 6u64) == fh1 / 64u64) by (bit_vector);
    lemma_mod_div_decomp_int(fh1 as int, 64int);
    assert((fh2 & 0x0fffu64) == fh2 % 4096u64 && (fh2 >> 12u64) == fh2 / 4096u64) by (bit_vector);
    lemma_mod_div_decomp_int(fh2 as int, 4096int);
    assert((fh3 & 0x0003_ffffu64) == fh3 % 262144u64 && (fh3 >> 18u64) == fh3 / 262144u64) by (bit_vector);
    lemma_mod_div_decomp_int(fh3 as int, 262144int);
    assert((fh4 & 0x00ff_ffffu64) == fh4 % 0x0100_0000u64 && (fh4 >> 24u64) == fh4 / 0x0100_0000u64) by (bit_vector);
    lemma_mod_div_decomp_int(fh4 as int, 0x0100_0000int);

    let u0 = (fh0 | (fh1 << 26u64)) % 0x1_0000_0000u64;
    let u1 = ((fh1 >> 6u64) | (fh2 << 20u64)) % 0x1_0000_0000u64;
    let u2 = ((fh2 >> 12u64) | (fh3 << 14u64)) % 0x1_0000_0000u64;
    let u3 = ((fh3 >> 18u64) | (fh4 << 8u64)) % 0x1_0000_0000u64;
    assert(u0 == (fh0 | ((fh1 & 0x3fu64) << 26u64))
        && (u0 % 0x0400_0000u64) == fh0 && (u0 / 0x0400_0000u64) == (fh1 & 0x3fu64)) by (bit_vector)
        requires fh0 < 0x0400_0000u64, fh1 < 0x0400_0000u64, u0 == ((fh0 | (fh1 << 26u64)) % 0x1_0000_0000u64);
    lemma_mod_div_decomp_int(u0 as int, 0x0400_0000int);
    assert(u1 == ((fh1 >> 6u64) | ((fh2 & 0x0fffu64) << 20u64))
        && (u1 % 0x0010_0000u64) == (fh1 >> 6u64) && (u1 / 0x0010_0000u64) == (fh2 & 0x0fffu64)) by (bit_vector)
        requires fh1 < 0x0400_0000u64, fh2 < 0x0400_0000u64, u1 == (((fh1 >> 6u64) | (fh2 << 20u64)) % 0x1_0000_0000u64);
    lemma_mod_div_decomp_int(u1 as int, 0x0010_0000int);
    assert(u2 == ((fh2 >> 12u64) | ((fh3 & 0x0003_ffffu64) << 14u64))
        && (u2 % 0x4000u64) == (fh2 >> 12u64) && (u2 / 0x4000u64) == (fh3 & 0x0003_ffffu64)) by (bit_vector)
        requires fh2 < 0x0400_0000u64, fh3 < 0x0400_0000u64, u2 == (((fh2 >> 12u64) | (fh3 << 14u64)) % 0x1_0000_0000u64);
    lemma_mod_div_decomp_int(u2 as int, 0x4000int);
    assert(u3 == ((fh3 >> 18u64) | ((fh4 & 0x00ff_ffffu64) << 8u64))
        && (u3 % 0x100u64) == (fh3 >> 18u64) && (u3 / 0x100u64) == (fh4 & 0x00ff_ffffu64)) by (bit_vector)
        requires fh3 < 0x0400_0000u64, fh4 < 0x0400_0000u64, u3 == (((fh3 >> 18u64) | (fh4 << 8u64)) % 0x1_0000_0000u64);
    lemma_mod_div_decomp_int(u3 as int, 0x100int);
}

proof fn lemma_u32_le_byte_matches_div(v: u32, idx: int)
    requires
        0 <= idx < 4,
    ensures
        spec_u32_le_byte(v, idx) == (((v as nat) / spec_pow(256, idx as nat)) % 256) as u8,
{
    lemma_poly1305_constants();
    if idx == 0 {
        assert((v & 0xffu32) == (v % 256u32)) by (bit_vector);
        assert(spec_pow(256, 0) == 1nat);
        assert((v as nat) / 1nat == (v as nat));
        assert((v % 256u32) as nat == (v as nat) % 256nat);
    } else if idx == 1 {
        assert(((v >> 8u32) & 0xffu32) == ((v / 0x100u32) % 256u32)) by (bit_vector);
        assert((v / 0x100u32) as nat == (v as nat) / 0x100nat);
    } else if idx == 2 {
        assert(((v >> 16u32) & 0xffu32) == ((v / 0x1_0000u32) % 256u32)) by (bit_vector);
        assert((v / 0x1_0000u32) as nat == (v as nat) / 0x1_0000nat);
    } else {
        assert(((v >> 24u32) & 0xffu32) == ((v / 0x100_0000u32) % 256u32)) by (bit_vector);
        assert((v / 0x100_0000u32) as nat == (v as nat) / 0x100_0000nat);
    }
}

proof fn lemma_div_mod_word_byte(x: int, w: int, idx: int)
    requires
        x >= 0,
        0 <= w < 4,
        0 <= idx < 4,
    ensures
        (((x / spec_pow(256, (w * 4) as nat) as int) % 0x1_0000_0000int)
            / spec_pow(256, idx as nat) as int) % 256
            == ((x % spec_pow(2, 128) as int) / spec_pow(256, (w * 4 + idx) as nat) as int) % 256,
{
    lemma_poly1305_constants();
    let pw = spec_pow(256, (w * 4) as nat) as int;
    let pi = spec_pow(256, idx as nat) as int;
    let pwi = spec_pow(256, (w * 4 + idx) as nat) as int;
    let m128 = spec_pow(2, 128) as int;
    let w32 = 0x1_0000_0000int;
    assert(pwi == pw * pi) by {
        lemma_pow_add(256, (w * 4) as nat, idx as nat);
    };
    let rem_hi = (3 - w) * 4;
    let p_hi = spec_pow(256, rem_hi as nat) as int;
    assert(m128 == pw * w32 * p_hi) by {
        assert(pw * w32 == spec_pow(256, (w * 4 + 4) as nat) as int) by {
            lemma_pow_add(256, (w * 4) as nat, 4);
        };
        lemma_pow_add(256, (w * 4 + 4) as nat, rem_hi as nat);
        lemma_pow256_eq_pow2_8(16);
    };
    let p_lo = spec_pow(256, (3 - idx) as nat) as int;
    assert(w32 == pi * 256 * p_lo) by {
        assert(pi * 256 == spec_pow(256, (idx + 1) as nat) as int) by {
            lemma_pow_add(256, idx as nat, 1);
        };
        lemma_pow_add(256, (idx + 1) as nat, (3 - idx) as nat);
    };
    assert(pw > 0 && pi > 0 && p_hi > 0 && p_lo > 0);
    // Decompose `x = q_hi * m128 + x_lo`, and peel off `pw`, `w32`, `pi`, `256` linearly.
    let x_lo = x % m128;
    let q_hi = x / m128;
    lemma_mod_div_decomp_int(x, m128);
    let q_w = x_lo / pw;
    let r_w = x_lo % pw;
    lemma_mod_div_decomp_int(x_lo, pw);
    assert(x == (q_hi * w32 * p_hi + q_w) * pw + r_w) by (nonlinear_arith)
        requires
            x == q_hi * m128 + x_lo,
            m128 == pw * w32 * p_hi,
            x_lo == q_w * pw + r_w;
    let x_div_pw = q_hi * w32 * p_hi + q_w;
    assert(x / pw == x_div_pw) by (nonlinear_arith)
        requires
            pw > 0,
            x == x_div_pw * pw + r_w,
            0 <= r_w < pw;
    let t_q = q_w / w32;
    let t_r = q_w % w32;
    lemma_mod_div_decomp_int(q_w, w32);
    assert(x_div_pw == (q_hi * p_hi + t_q) * w32 + t_r) by (nonlinear_arith)
        requires
            x_div_pw == q_hi * w32 * p_hi + q_w,
            q_w == t_q * w32 + t_r;
    lemma_mod_congruent_eq(t_r, x_div_pw, q_hi * p_hi + t_q, w32);
    lemma_mod_small_int(t_r, w32);
    assert(x_div_pw % w32 == t_r);
    // Also decompose `x_lo` at `pwi = pw * pi`
    let s_q = t_r / pi;
    let s_r = t_r % pi;
    lemma_mod_div_decomp_int(t_r, pi);
    assert(x_lo == (t_q * (256 * p_lo) + s_q) * pwi + (s_r * pw + r_w)) by (nonlinear_arith)
        requires
            x_lo == q_w * pw + r_w,
            q_w == t_q * w32 + t_r,
            t_r == s_q * pi + s_r,
            pwi == pw * pi,
            w32 == pi * 256 * p_lo;
    assert(0 <= s_r * pw + r_w && s_r * pw + r_w < pwi) by (nonlinear_arith)
        requires
            0 <= r_w < pw,
            0 <= s_r < pi,
            pwi == pw * pi;
    assert(x_lo / pwi == t_q * (256 * p_lo) + s_q) by (nonlinear_arith)
        requires
            pwi > 0,
            x_lo == (t_q * (256 * p_lo) + s_q) * pwi + (s_r * pw + r_w),
            0 <= s_r * pw + r_w < pwi;
    lemma_mul_const_l(256, t_q, p_lo);
    lemma_mod_congruent_eq(s_q, t_q * (p_lo * 256) + s_q, t_q * p_lo, 256);
}

proof fn lemma_div_exact_rem(x: int, q: int, r: int, d: int)
    requires
        d > 0,
        x == q * d + r,
        0 <= r < d,
    ensures
        x / d == q,
        x % d == r,
{
    lemma_mod_div_decomp_int(x, d);
    assert((x / d - q) * d == r - (x % d)) by (nonlinear_arith)
        requires
            x == q * d + r,
            x == (x / d) * d + (x % d);
    assert(x / d - q == 0) by (nonlinear_arith)
        requires
            d > 0,
            -d < r - (x % d) < d,
            (x / d - q) * d == r - (x % d);
}

proof fn lemma_poly1305_finalize_correct(
    h: Seq<u64>,
    s0: u64,
    s1: u64,
    s2: u64,
    s3: u64,
)
    requires
        h.len() == 5,
        s0 <= 0xffff_ffffu64,
        s1 <= 0xffff_ffffu64,
        s2 <= 0xffff_ffffu64,
        s3 <= 0xffff_ffffu64,
    ensures
        ({
            let raw = spec_poly1305_eval5(
                (h[0] as int) % 0x1000_0000,
                (h[1] as int) % 0x1000_0000,
                (h[2] as int) % 0x1000_0000,
                (h[3] as int) % 0x1000_0000,
                (h[4] as int) % 0x1000_0000,
            );
            let s_val = (s0 as nat)
                + (s1 as nat) * 0x1_0000_0000nat
                + (s2 as nat) * 0x1_0000_0000_0000_0000nat
                + (s3 as nat) * 0x1_0000_0000_0000_0000_0000_0000nat;
            let a = (raw % (spec_poly1305_p() as int)) as nat;
            spec_poly1305_finalize(h, s0, s1, s2, s3)
                == spec_nat_to_le16((a + s_val) % spec_pow(2, 128))
        }),
{
    lemma_poly1305_constants();
    lemma_poly1305_reduce_limbs_correct(h);
    let (fh0, fh1, fh2, fh3, fh4) = spec_poly1305_reduce_limbs(h);
    lemma_poly1305_pack_words_bv(fh0, fh1, fh2, fh3, fh4);

    let a_int = spec_poly1305_eval5(fh0 as int, fh1 as int, fh2 as int, fh3 as int, fh4 as int);
    let u0 = ((fh0 | (fh1 << 26u64)) as int) % 0x1_0000_0000int;
    let u1 = (((fh1 >> 6u64) | (fh2 << 20u64)) as int) % 0x1_0000_0000int;
    let u2 = (((fh2 >> 12u64) | (fh3 << 14u64)) as int) % 0x1_0000_0000int;
    let u3 = (((fh3 >> 18u64) | (fh4 << 8u64)) as int) % 0x1_0000_0000int;
    let top = (fh4 >> 24u64) as int;
    let m128 = 0x1_0000_0000_0000_0000_0000_0000_0000_0000int;
    let w32 = 0x1_0000_0000int;
    let w64 = 0x1_0000_0000_0000_0000int;
    let w96 = 0x1_0000_0000_0000_0000_0000_0000int;
    let u_sum = u0 + u1 * w32 + u2 * w64 + u3 * w96;
    assert(a_int == u_sum + top * m128);
    assert(0 <= u_sum && u_sum < m128);

    let w0: int = u0 + (s0 as int);
    let w1: int = u1 + (s1 as int) + (w0 / w32);
    let w2: int = u2 + (s2 as int) + (w1 / w32);
    let w3: int = u3 + (s3 as int) + (w2 / w32);
    let v0: int = w0 % w32;
    let v1: int = w1 % w32;
    let v2: int = w2 % w32;
    let v3: int = w3 % w32;
    let c_top: int = w3 / w32;

    lemma_mod_div_decomp_int(w0, w32);
    lemma_mod_div_decomp_int(w1, w32);
    lemma_mod_div_decomp_int(w2, w32);
    lemma_mod_div_decomp_int(w3, w32);

    let s_int = (s0 as int) + (s1 as int) * w32 + (s2 as int) * w64 + (s3 as int) * w96;
    let v_sum = v0 + v1 * w32 + v2 * w64 + v3 * w96;
    assert(a_int + s_int - v_sum == (top + c_top) * m128);
    lemma_mod_congruent_eq(v_sum, a_int + s_int, top + c_top, m128);
    assert(0 <= v_sum && v_sum < m128);
    lemma_mod_small_int(v_sum, m128);
    let total = (a_int + s_int) % m128;
    assert(total == v_sum);

    let out = spec_poly1305_finalize(h, s0, s1, s2, s3);
    let target = spec_nat_to_le16(((a_int as nat) + (s_int as nat)) % spec_pow(2, 128));
    lemma_pack_le16_bytes(v0 as u32, v1 as u32, v2 as u32, v3 as u32);
    assert(out =~= target) by {
        reveal(spec_poly1305_finalize);
    };
}

proof fn lemma_pack_le16_bytes(v0: u32, v1: u32, v2: u32, v3: u32)
    ensures
        ({
            let v_sum = (v0 as nat)
                + (v1 as nat) * 0x1_0000_0000nat
                + (v2 as nat) * 0x1_0000_0000_0000_0000nat
                + (v3 as nat) * 0x1_0000_0000_0000_0000_0000_0000nat;
            Seq::new(16, |k: int|
                if k < 4 {
                    spec_u32_le_byte(v0, k)
                } else if k < 8 {
                    spec_u32_le_byte(v1, k - 4)
                } else if k < 12 {
                    spec_u32_le_byte(v2, k - 8)
                } else {
                    spec_u32_le_byte(v3, k - 12)
                }
            ) =~= spec_nat_to_le16(v_sum)
        }),
{
    lemma_poly1305_constants();
    let w32 = 0x1_0000_0000int;
    let w64 = 0x1_0000_0000_0000_0000int;
    let w96 = 0x1_0000_0000_0000_0000_0000_0000int;
    let m128 = 0x1_0000_0000_0000_0000_0000_0000_0000_0000int;
    let v_sum = (v0 as int) + (v1 as int) * w32 + (v2 as int) * w64 + (v3 as int) * w96;
    assert(0 <= v_sum && v_sum < m128);
    lemma_mod_small_int(v_sum, m128);
    let out = Seq::new(16, |k: int|
        if k < 4 {
            spec_u32_le_byte(v0, k)
        } else if k < 8 {
            spec_u32_le_byte(v1, k - 4)
        } else if k < 12 {
            spec_u32_le_byte(v2, k - 8)
        } else {
            spec_u32_le_byte(v3, k - 12)
        }
    );
    let target = spec_nat_to_le16(v_sum as nat);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] out[k] == target[k] by {
        let w_idx = k / 4;
        let b_idx = k % 4;
        let pw = spec_pow(256, (w_idx * 4) as nat) as int;
        if w_idx == 0 {
            assert(pw == 1 && v_sum / 1 == v_sum);
            lemma_mod_congruent_eq(v0 as int, v_sum, (v1 as int) + (v2 as int) * w32 + (v3 as int) * w64, w32);
            lemma_mod_small_int(v0 as int, w32);
            lemma_u32_le_byte_matches_div(v0, b_idx);
        } else if w_idx == 1 {
            assert(pw == w32);
            let q = (v1 as int) + (v2 as int) * w32 + (v3 as int) * w64;
            lemma_div_exact_rem(v_sum, q, v0 as int, w32);
            lemma_mod_congruent_eq(v1 as int, q, (v2 as int) + (v3 as int) * w32, w32);
            lemma_mod_small_int(v1 as int, w32);
            lemma_u32_le_byte_matches_div(v1, b_idx);
        } else if w_idx == 2 {
            assert(pw == w64);
            let q = (v2 as int) + (v3 as int) * w32;
            let r = (v0 as int) + (v1 as int) * w32;
            lemma_div_exact_rem(v_sum, q, r, w64);
            lemma_mod_congruent_eq(v2 as int, q, v3 as int, w32);
            lemma_mod_small_int(v2 as int, w32);
            lemma_u32_le_byte_matches_div(v2, b_idx);
        } else {
            assert(pw == w96);
            let r = (v0 as int) + (v1 as int) * w32 + (v2 as int) * w64;
            lemma_div_exact_rem(v_sum, v3 as int, r, w96);
            lemma_mod_small_int(v3 as int, w32);
            lemma_u32_le_byte_matches_div(v3, b_idx);
        }
        lemma_div_mod_word_byte(v_sum, w_idx, b_idx);
    };
}

/// End-to-end equivalence theorem: the 5x26-bit limb `spec_poly1305_mac(msg, key)` equals
/// the transparent RFC 8439 §2.5 mathematical specification `spec_rfc8439_poly1305_mac(key, msg)`
/// over `Z/(2^130 - 5)Z` for every message `msg` and every 32-byte key `key`.
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn lemma_poly1305_mac_rfc8439_equiv(msg: Seq<u8>, key: Seq<u8>)
    requires
        key.len() == 32,
    ensures
        spec_poly1305_mac(msg, key) == spec_rfc8439_poly1305_mac(key, msg),
{
    lemma_poly1305_constants();
    let t0 = spec_read_u32_le(key, 0) as u64;
    let t1 = spec_read_u32_le(key, 4) as u64;
    let t2 = spec_read_u32_le(key, 8) as u64;
    let t3 = spec_read_u32_le(key, 12) as u64;
    let r0 = t0 & 0x03ff_ffffu64;
    let r1 = ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64;
    let r2 = ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64;
    let r3 = ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64;
    let r4 = (t3 >> 8u64) & 0x000f_ffffu64;
    let r = seq![r0, r1, r2, r3, r4];
    lemma_poly1305_clamp_r_equiv(key);
    let r_nat = spec_rfc8439_clamp_r(key);
    assert(spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int) == r_nat as int);
    assert((r0 as int) % 0x0400_0000 == r0 as int) by { lemma_mod_small_int(r0 as int, 0x0400_0000); };
    assert((r1 as int) % 0x0400_0000 == r1 as int) by { lemma_mod_small_int(r1 as int, 0x0400_0000); };
    assert((r2 as int) % 0x0400_0000 == r2 as int) by { lemma_mod_small_int(r2 as int, 0x0400_0000); };
    assert((r3 as int) % 0x0400_0000 == r3 as int) by { lemma_mod_small_int(r3 as int, 0x0400_0000); };
    assert((r4 as int) % 0x0400_0000 == r4 as int) by { lemma_mod_small_int(r4 as int, 0x0400_0000); };

    let h0 = seq![0u64, 0u64, 0u64, 0u64, 0u64];
    let n = msg.len();
    let full_len = n - (n % 16);
    let full_part = msg.subrange(0, full_len as int);
    let rem = n - full_len;
    let p = spec_poly1305_p() as int;

    let h1 = if full_len > 0 {
        spec_poly1305_blocks(h0, r, full_part, 0x0100_0000u64)
    } else {
        h0
    };
    let a1 = spec_rfc8439_poly1305_acc_from(0, r_nat, full_part, 0);
    if full_len > 0 {
        assert(h1 == {
            let fin = spec_poly1305_blocks_from((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, full_part, 0x0100_0000u64, 0);
            seq![fin.0, fin.1, fin.2, fin.3, fin.4]
        }) by {
            reveal(spec_poly1305_blocks);
        };
        lemma_poly1305_blocks_from_full_mod((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, full_part, 0);
        assert(full_part.subrange(0, full_part.len() as int) =~= full_part);
        assert(spec_pad16(full_part.len()) =~= Seq::<u8>::empty());
        assert(full_part + spec_pad16(full_part.len()) =~= full_part);
        assert(0int % p == 0) by { lemma_mod_small_int(0, p); };
    } else {
        assert(full_part =~= Seq::<u8>::empty());
        assert(0int % p == 0) by { lemma_mod_small_int(0, p); };
    }
    assert(h1.len() == 5);
    let h1_t = (h1[0], h1[1], h1[2], h1[3], h1[4]);
    assert(h1_t.0 < 0x1000_0000u64 && h1_t.1 < 0x1000_0000u64 && h1_t.2 < 0x1000_0000u64
        && h1_t.3 < 0x1000_0000u64 && h1_t.4 < 0x1000_0000u64);
    assert((spec_poly1305_eval5(h1_t.0 as int, h1_t.1 as int, h1_t.2 as int, h1_t.3 as int, h1_t.4 as int) % p) as nat == a1);

    let h2 = if rem > 0 {
        let last = msg.subrange(full_len as int, n as int)
            + seq![1u8]
            + Seq::new((15 - rem) as nat, |_k: int| 0u8);
        spec_poly1305_blocks(h1, r, last, 0)
    } else {
        h1
    };
    let a2 = spec_rfc8439_poly1305_acc_from(0, r_nat, msg, 0);
    if rem > 0 {
        let tail = msg.subrange(full_len as int, n as int);
        let zeros = Seq::new((15 - rem) as nat, |_k: int| 0u8);
        let last = tail + seq![1u8] + zeros;
        assert(last.len() == 16);
        assert(h1_t.0 < 0x0800_0000u64 && h1_t.1 < 0x0800_0000u64 && h1_t.2 < 0x0800_0000u64
            && h1_t.3 < 0x0800_0000u64 && h1_t.4 < 0x0800_0000u64) by {
            // Even when full_len > 0, h1 limbs are strictly < 0x0400_0083 < 0x0800_0000.
            if full_len > 0 {
                lemma_poly1305_blocks_from_full_tight(r0, r1, r2, r3, r4, full_part);
            }
        };
        assert(h2 == {
            let fin = spec_poly1305_blocks_from(h1_t, r0, r1, r2, r3, r4, last, 0, 0);
            seq![fin.0, fin.1, fin.2, fin.3, fin.4]
        }) by {
            reveal(spec_poly1305_blocks);
            assert((h1[0] as int) % 0x0800_0000 == h1[0] as int) by { lemma_mod_small_int(h1[0] as int, 0x0800_0000); };
            assert((h1[1] as int) % 0x0800_0000 == h1[1] as int) by { lemma_mod_small_int(h1[1] as int, 0x0800_0000); };
            assert((h1[2] as int) % 0x0800_0000 == h1[2] as int) by { lemma_mod_small_int(h1[2] as int, 0x0800_0000); };
            assert((h1[3] as int) % 0x0800_0000 == h1[3] as int) by { lemma_mod_small_int(h1[3] as int, 0x0800_0000); };
            assert((h1[4] as int) % 0x0800_0000 == h1[4] as int) by { lemma_mod_small_int(h1[4] as int, 0x0800_0000); };
        };
        lemma_poly1305_blocks_from_last16_mod(h1_t, r0, r1, r2, r3, r4, last);
        lemma_poly1305_last_block_val(tail);
        assert(tail.len() == rem);
        assert(msg =~= full_part + tail);
        lemma_rfc8439_acc_concat(0, r_nat, full_part, tail);
        assert(tail.subrange(0, rem as int) =~= tail);
        let tail_next = ((a1 + spec_le_bytes_to_nat(last)) * r_nat) % spec_poly1305_p();
        assert(spec_rfc8439_poly1305_acc_from(tail_next, r_nat, tail, rem as nat) == tail_next);
        assert(spec_rfc8439_poly1305_acc_from(a1, r_nat, tail, 0) == tail_next);
    } else {
        assert(msg =~= full_part);
    }

    assert(h2.len() == 5);
    assert(h2[0] < 0x1000_0000u64 && h2[1] < 0x1000_0000u64 && h2[2] < 0x1000_0000u64
        && h2[3] < 0x1000_0000u64 && h2[4] < 0x1000_0000u64);
    assert((h2[0] as int) % 0x1000_0000 == h2[0] as int) by { lemma_mod_small_int(h2[0] as int, 0x1000_0000); };
    assert((h2[1] as int) % 0x1000_0000 == h2[1] as int) by { lemma_mod_small_int(h2[1] as int, 0x1000_0000); };
    assert((h2[2] as int) % 0x1000_0000 == h2[2] as int) by { lemma_mod_small_int(h2[2] as int, 0x1000_0000); };
    assert((h2[3] as int) % 0x1000_0000 == h2[3] as int) by { lemma_mod_small_int(h2[3] as int, 0x1000_0000); };
    assert((h2[4] as int) % 0x1000_0000 == h2[4] as int) by { lemma_mod_small_int(h2[4] as int, 0x1000_0000); };

    let s0 = spec_read_u32_le(key, 16) as u64;
    let s1 = spec_read_u32_le(key, 20) as u64;
    let s2 = spec_read_u32_le(key, 24) as u64;
    let s3 = spec_read_u32_le(key, 28) as u64;
    let s_sub = key.subrange(16, 32);
    lemma_le_bytes_to_nat_16(s_sub);
    assert(spec_read_u32_le(s_sub, 0) == spec_read_u32_le(key, 16));
    assert(spec_read_u32_le(s_sub, 4) == spec_read_u32_le(key, 20));
    assert(spec_read_u32_le(s_sub, 8) == spec_read_u32_le(key, 24));
    assert(spec_read_u32_le(s_sub, 12) == spec_read_u32_le(key, 28));
    lemma_poly1305_finalize_correct(h2, s0, s1, s2, s3);
}

proof fn lemma_poly1305_last_block_val(tail: Seq<u8>)
    requires
        1 <= tail.len() < 16,
    ensures
        ({
            let rem = tail.len();
            let last = tail + seq![1u8] + Seq::new((15 - rem) as nat, |_k: int| 0u8);
            last.len() == 16
                && spec_le_bytes_to_nat(last) == spec_le_bytes_to_nat(tail) + spec_pow(2, 8 * rem)
        }),
{
    let rem = tail.len();
    let one = seq![1u8];
    let zeros = Seq::new((15 - rem) as nat, |_k: int| 0u8);
    let prefix = tail + one;
    let last = prefix + zeros;
    lemma_le_bytes_to_nat_concat(prefix, zeros);
    lemma_le_bytes_to_nat_zeros((15 - rem) as nat);
    assert(spec_pow(256, prefix.len()) * 0nat == 0nat);
    assert(spec_le_bytes_to_nat(last) == spec_le_bytes_to_nat(prefix));
    lemma_le_bytes_to_nat_concat(tail, one);
    assert(spec_le_bytes_to_nat(one) == 1nat) by {
        assert(one.subrange(1, 1) =~= Seq::<u8>::empty());
        reveal_with_fuel(spec_le_bytes_to_nat, 2);
    };
    assert(spec_pow(256, rem) * 1nat == spec_pow(256, rem));
    lemma_pow256_eq_pow2_8(rem);
}

proof fn lemma_poly1305_blocks_from_full_tight_step(
    h: (u64, u64, u64, u64, u64),
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    data: Seq<u8>,
    pos: nat,
)
    requires
        h.0 < 0x0400_0000u64 && h.1 < 0x0400_0083u64 && h.2 < 0x0400_0000u64
            && h.3 < 0x0400_0000u64 && h.4 < 0x0400_0000u64,
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
            && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64,
        pos <= data.len(),
    ensures
        ({
            let fin = spec_poly1305_blocks_from(h, r0, r1, r2, r3, r4, data, 0x0100_0000u64, pos);
            fin.0 < 0x0400_0000u64 && fin.1 < 0x0400_0083u64 && fin.2 < 0x0400_0000u64
                && fin.3 < 0x0400_0000u64 && fin.4 < 0x0400_0000u64
        }),
    decreases data.len() - pos,
{
    if pos >= data.len() {
    } else if data.len() - pos >= 16 {
        let p = pos as int;
        let t0 = spec_read_u32_le(data, p) as u64;
        let t1 = spec_read_u32_le(data, p + 4) as u64;
        let t2 = spec_read_u32_le(data, p + 8) as u64;
        let t3 = spec_read_u32_le(data, p + 12) as u64;
        let nh = spec_poly1305_block_step(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        lemma_poly1305_block_step_mod(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
        lemma_poly1305_blocks_from_full_tight_step(nh, r0, r1, r2, r3, r4, data, pos + 16);
    } else {
        let rem = (data.len() - pos) as int;
        let pad = Seq::new(16, |k: int| if k < rem { data[(pos as int) + k] } else { 0u8 });
        let t0 = spec_read_u32_le(pad, 0) as u64;
        let t1 = spec_read_u32_le(pad, 4) as u64;
        let t2 = spec_read_u32_le(pad, 8) as u64;
        let t3 = spec_read_u32_le(pad, 12) as u64;
        lemma_poly1305_block_step_mod(
            h.0, h.1, h.2, h.3, h.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, 0x0100_0000u64,
        );
    }
}

proof fn lemma_poly1305_blocks_from_full_tight(
    r0: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    data: Seq<u8>,
)
    requires
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
            && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64,
    ensures
        ({
            let fin = spec_poly1305_blocks_from((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, data, 0x0100_0000u64, 0);
            fin.0 < 0x0400_0000u64 && fin.1 < 0x0400_0083u64 && fin.2 < 0x0400_0000u64
                && fin.3 < 0x0400_0000u64 && fin.4 < 0x0400_0000u64
        }),
{
    lemma_poly1305_blocks_from_full_tight_step((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, data, 0);
}

proof fn lemma_u64_to_le8_eq_words(v: u64)
    ensures
        ({
            let v0 = ((v as int) % 0x1_0000_0000) as u32;
            let v1 = ((v as int) / 0x1_0000_0000) as u32;
            spec_u64_to_le8(v) =~= Seq::new(8, |k: int|
                if k < 4 { spec_u32_le_byte(v0, k) } else { spec_u32_le_byte(v1, k - 4) }
            )
        }),
{
    lemma_poly1305_constants();
    let v0 = ((v as int) % 0x1_0000_0000) as u32;
    let v1 = ((v as int) / 0x1_0000_0000) as u32;
    assert forall|k: int| 0 <= k < 8 implies
        #[trigger] spec_u64_to_le8(v)[k]
            == (if k < 4 { spec_u32_le_byte(v0, k) } else { spec_u32_le_byte(v1, k - 4) })
    by {
        let w32 = 0x1_0000_0000int;
        let vi = v as int;
        let qh = vi / w32;
        let rl = vi % w32;
        lemma_mod_div_decomp_int(vi, w32);
        if k < 4 {
            lemma_u32_le_byte_matches_div(v0, k);
            let pi = spec_pow(256, k as nat) as int;
            let p_lo = spec_pow(256, (3 - k) as nat) as int;
            assert(w32 == pi * 256 * p_lo) by {
                assert(pi * 256 == spec_pow(256, (k + 1) as nat) as int) by {
                    lemma_pow_add(256, k as nat, 1);
                };
                lemma_pow_add(256, (k + 1) as nat, (3 - k) as nat);
            };
            let rq = rl / pi;
            let rr = rl % pi;
            lemma_mod_div_decomp_int(rl, pi);
            assert(vi == (qh * (256 * p_lo) + rq) * pi + rr) by (nonlinear_arith)
                requires
                    vi == qh * w32 + rl,
                    w32 == pi * 256 * p_lo,
                    rl == rq * pi + rr;
            lemma_div_exact_rem(vi, qh * (256 * p_lo) + rq, rr, pi);
            lemma_mul_const_l(256, qh, p_lo);
            lemma_mod_congruent_eq(rq, qh * (p_lo * 256) + rq, qh * p_lo, 256);
        } else {
            let idx = k - 4;
            lemma_u32_le_byte_matches_div(v1, idx);
            let pi = spec_pow(256, idx as nat) as int;
            let pk = spec_pow(256, k as nat) as int;
            assert(pk == w32 * pi) by {
                lemma_pow_add(256, 4, idx as nat);
            };
            let qq = qh / pi;
            let qr = qh % pi;
            lemma_mod_div_decomp_int(qh, pi);
            assert(vi == qq * pk + (qr * w32 + rl)) by (nonlinear_arith)
                requires
                    vi == qh * w32 + rl,
                    qh == qq * pi + qr,
                    pk == w32 * pi;
            assert(0 <= qr * w32 + rl && qr * w32 + rl < pk) by (nonlinear_arith)
                requires
                    0 <= rl < w32,
                    0 <= qr < pi,
                    pk == w32 * pi;
            lemma_div_exact_rem(vi, qq, qr * w32 + rl, pk);
        }
    };
}

/// End-to-end equivalence theorem for RFC 8439 §2.8 ChaCha20-Poly1305 AEAD tag computation.
pub proof fn lemma_chacha20_poly1305_tag_rfc8439_equiv(
    key: Seq<u8>,
    nonce: Seq<u8>,
    aad: Seq<u8>,
    ciphertext: Seq<u8>,
)
    ensures
        spec_chacha20_poly1305_tag(key, nonce, aad, ciphertext)
            == spec_rfc8439_chacha20_poly1305_tag(key, nonce, aad, ciphertext),
{
    lemma_poly1305_constants();
    let otk = spec_chacha20_block(key, 0, nonce).subrange(0, 32);
    assert(otk.len() == 32);
    let t0 = spec_read_u32_le(otk, 0) as u64;
    let t1 = spec_read_u32_le(otk, 4) as u64;
    let t2 = spec_read_u32_le(otk, 8) as u64;
    let t3 = spec_read_u32_le(otk, 12) as u64;
    let r0 = t0 & 0x03ff_ffffu64;
    let r1 = ((t0 >> 26u64) | (t1 << 6u64)) & 0x03ff_ff03u64;
    let r2 = ((t1 >> 20u64) | (t2 << 12u64)) & 0x03ff_c0ffu64;
    let r3 = ((t2 >> 14u64) | (t3 << 18u64)) & 0x03f0_3fffu64;
    let r4 = (t3 >> 8u64) & 0x000f_ffffu64;
    let r = seq![r0, r1, r2, r3, r4];
    lemma_poly1305_clamp_r_equiv(otk);
    let r_nat = spec_rfc8439_clamp_r(otk);
    assert(spec_poly1305_eval5(r0 as int, r1 as int, r2 as int, r3 as int, r4 as int) == r_nat as int);
    assert((r0 as int) % 0x0400_0000 == r0 as int) by { lemma_mod_small_int(r0 as int, 0x0400_0000); };
    assert((r1 as int) % 0x0400_0000 == r1 as int) by { lemma_mod_small_int(r1 as int, 0x0400_0000); };
    assert((r2 as int) % 0x0400_0000 == r2 as int) by { lemma_mod_small_int(r2 as int, 0x0400_0000); };
    assert((r3 as int) % 0x0400_0000 == r3 as int) by { lemma_mod_small_int(r3 as int, 0x0400_0000); };
    assert((r4 as int) % 0x0400_0000 == r4 as int) by { lemma_mod_small_int(r4 as int, 0x0400_0000); };

    let h0 = seq![0u64, 0u64, 0u64, 0u64, 0u64];
    let h2 = spec_poly1305_blocks(h0, r, aad, 0x0100_0000u64);
    let h4 = spec_poly1305_blocks(h2, r, ciphertext, 0x0100_0000u64);
    let al = aad.len() as u64;
    let cl = ciphertext.len() as u64;
    let v0 = ((al as int) % 0x1_0000_0000) as u32;
    let v1 = ((al as int) / 0x1_0000_0000) as u32;
    let v2 = ((cl as int) % 0x1_0000_0000) as u32;
    let v3 = ((cl as int) / 0x1_0000_0000) as u32;
    let lens = Seq::new(16, |k: int|
        if k < 4 {
            spec_u32_le_byte(v0, k)
        } else if k < 8 {
            spec_u32_le_byte(v1, k - 4)
        } else if k < 12 {
            spec_u32_le_byte(v2, k - 8)
        } else {
            spec_u32_le_byte(v3, k - 12)
        }
    );
    let h5 = spec_poly1305_blocks(h4, r, lens, 0x0100_0000u64);
    let p = spec_poly1305_p() as int;

    let aad_p = aad + spec_pad16(aad.len());
    let ct_p = ciphertext + spec_pad16(ciphertext.len());
    lemma_u64_to_le8_eq_words(al);
    lemma_u64_to_le8_eq_words(cl);
    assert(lens =~= spec_u64_to_le8(al) + spec_u64_to_le8(cl));
    assert(aad_p.len() % 16 == 0);
    assert(ct_p.len() % 16 == 0);
    assert(lens.len() == 16);

    // Step 1: aad
    assert(h2 == {
        let fin = spec_poly1305_blocks_from((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, aad, 0x0100_0000u64, 0);
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
    };
    lemma_poly1305_blocks_from_full_tight(r0, r1, r2, r3, r4, aad);
    lemma_poly1305_blocks_from_full_mod((0, 0, 0, 0, 0), r0, r1, r2, r3, r4, aad, 0);
    assert(aad.subrange(0, aad.len() as int) =~= aad);
    assert(0int % p == 0) by { lemma_mod_small_int(0, p); };
    let a2 = spec_rfc8439_poly1305_acc_from(0, r_nat, aad_p, 0);
    assert(h2.len() == 5 && h2[0] < 0x0400_0000u64 && h2[1] < 0x0400_0083u64
        && h2[2] < 0x0400_0000u64 && h2[3] < 0x0400_0000u64 && h2[4] < 0x0400_0000u64);
    assert((spec_poly1305_eval5(h2[0] as int, h2[1] as int, h2[2] as int, h2[3] as int, h2[4] as int) % p) as nat == a2);

    // Step 2: ciphertext
    let h2_t = (h2[0], h2[1], h2[2], h2[3], h2[4]);
    assert(h4 == {
        let fin = spec_poly1305_blocks_from(h2_t, r0, r1, r2, r3, r4, ciphertext, 0x0100_0000u64, 0);
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
        assert((h2[0] as int) % 0x0800_0000 == h2[0] as int) by { lemma_mod_small_int(h2[0] as int, 0x0800_0000); };
        assert((h2[1] as int) % 0x0800_0000 == h2[1] as int) by { lemma_mod_small_int(h2[1] as int, 0x0800_0000); };
        assert((h2[2] as int) % 0x0800_0000 == h2[2] as int) by { lemma_mod_small_int(h2[2] as int, 0x0800_0000); };
        assert((h2[3] as int) % 0x0800_0000 == h2[3] as int) by { lemma_mod_small_int(h2[3] as int, 0x0800_0000); };
        assert((h2[4] as int) % 0x0800_0000 == h2[4] as int) by { lemma_mod_small_int(h2[4] as int, 0x0800_0000); };
    };
    lemma_poly1305_blocks_from_full_tight_step(h2_t, r0, r1, r2, r3, r4, ciphertext, 0);
    lemma_poly1305_blocks_from_full_mod(h2_t, r0, r1, r2, r3, r4, ciphertext, 0);
    assert(ciphertext.subrange(0, ciphertext.len() as int) =~= ciphertext);
    let a4 = spec_rfc8439_poly1305_acc_from(a2, r_nat, ct_p, 0);
    assert(h4.len() == 5 && h4[0] < 0x0400_0000u64 && h4[1] < 0x0400_0083u64
        && h4[2] < 0x0400_0000u64 && h4[3] < 0x0400_0000u64 && h4[4] < 0x0400_0000u64);
    assert((spec_poly1305_eval5(h4[0] as int, h4[1] as int, h4[2] as int, h4[3] as int, h4[4] as int) % p) as nat == a4);

    // Step 3: length footer
    let h4_t = (h4[0], h4[1], h4[2], h4[3], h4[4]);
    assert(h5 == {
        let fin = spec_poly1305_blocks_from(h4_t, r0, r1, r2, r3, r4, lens, 0x0100_0000u64, 0);
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
        assert((h4[0] as int) % 0x0800_0000 == h4[0] as int) by { lemma_mod_small_int(h4[0] as int, 0x0800_0000); };
        assert((h4[1] as int) % 0x0800_0000 == h4[1] as int) by { lemma_mod_small_int(h4[1] as int, 0x0800_0000); };
        assert((h4[2] as int) % 0x0800_0000 == h4[2] as int) by { lemma_mod_small_int(h4[2] as int, 0x0800_0000); };
        assert((h4[3] as int) % 0x0800_0000 == h4[3] as int) by { lemma_mod_small_int(h4[3] as int, 0x0800_0000); };
        assert((h4[4] as int) % 0x0800_0000 == h4[4] as int) by { lemma_mod_small_int(h4[4] as int, 0x0800_0000); };
    };
    lemma_poly1305_blocks_from_full_mod(h4_t, r0, r1, r2, r3, r4, lens, 0);
    assert(lens.subrange(0, 16) =~= lens);
    assert(spec_pad16(lens.len()) =~= Seq::<u8>::empty());
    assert(lens + spec_pad16(lens.len()) =~= lens);
    let a5 = spec_rfc8439_poly1305_acc_from(a4, r_nat, lens, 0);

    let mac_data = spec_rfc8439_chacha20_poly1305_mac_data(aad, ciphertext);
    assert(mac_data =~= aad_p + (ct_p + lens));
    lemma_rfc8439_acc_concat(0, r_nat, aad_p, ct_p + lens);
    lemma_rfc8439_acc_concat(a2, r_nat, ct_p, lens);
    assert(spec_rfc8439_poly1305_acc_from(0, r_nat, mac_data, 0) == a5);

    assert(h5.len() == 5);
    assert(h5[0] < 0x1000_0000u64 && h5[1] < 0x1000_0000u64 && h5[2] < 0x1000_0000u64
        && h5[3] < 0x1000_0000u64 && h5[4] < 0x1000_0000u64);
    assert((h5[0] as int) % 0x1000_0000 == h5[0] as int) by { lemma_mod_small_int(h5[0] as int, 0x1000_0000); };
    assert((h5[1] as int) % 0x1000_0000 == h5[1] as int) by { lemma_mod_small_int(h5[1] as int, 0x1000_0000); };
    assert((h5[2] as int) % 0x1000_0000 == h5[2] as int) by { lemma_mod_small_int(h5[2] as int, 0x1000_0000); };
    assert((h5[3] as int) % 0x1000_0000 == h5[3] as int) by { lemma_mod_small_int(h5[3] as int, 0x1000_0000); };
    assert((h5[4] as int) % 0x1000_0000 == h5[4] as int) by { lemma_mod_small_int(h5[4] as int, 0x1000_0000); };

    let s0 = spec_read_u32_le(otk, 16) as u64;
    let s1 = spec_read_u32_le(otk, 20) as u64;
    let s2 = spec_read_u32_le(otk, 24) as u64;
    let s3 = spec_read_u32_le(otk, 28) as u64;
    let s_sub = otk.subrange(16, 32);
    lemma_le_bytes_to_nat_16(s_sub);
    assert(spec_read_u32_le(s_sub, 0) == spec_read_u32_le(otk, 16));
    assert(spec_read_u32_le(s_sub, 4) == spec_read_u32_le(otk, 20));
    assert(spec_read_u32_le(s_sub, 8) == spec_read_u32_le(otk, 24));
    assert(spec_read_u32_le(s_sub, 12) == spec_read_u32_le(otk, 28));
    lemma_poly1305_finalize_correct(h5, s0, s1, s2, s3);
    assert(spec_chacha20_poly1305_tag(key, nonce, aad, ciphertext)
        == spec_poly1305_finalize(h5, s0, s1, s2, s3)) by {
        reveal(spec_chacha20_poly1305_tag);
    };
}


} // verus!
