//! ML-KEM-768 (FIPS 203) `ByteEncode_d` / `ByteDecode_d` (Algorithms 5 and 6) and the bit
//! conversions they are built from, at the level of individual bits.
//!
//! The exec functions are generated for `d in {12, 10, 4, 1}` with a literal `d`, so the index
//! arithmetic `t / d`, `t % d` is division by a constant (a multiply-shift), never a variable
//! divide. All indices and shift counts are loop counters (public).

use vstd::prelude::*;

use crate::mlkem::field::*;

verus! {

/// `2^n`.
pub open spec fn spec_p2(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * spec_p2((n - 1) as nat)
    }
}

pub proof fn lemma_p2_succ(n: nat)
    ensures
        spec_p2(n + 1) == 2 * spec_p2(n),
{
    assert(((n + 1 - 1) as nat) == n);
}

pub proof fn lemma_p2_pos(n: nat)
    ensures
        spec_p2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_p2_pos((n - 1) as nat);
    }
}

/// Bit `t` of the little-endian bit string of `d`-bit values `f[0], f[1], ...`
/// (FIPS 203 Algorithm 5, inner loop: `b[i*d + j] = (a / 2^j) mod 2`).
pub open spec fn spec_fbit(f: Seq<u16>, d: int, t: int) -> int {
    ((f[t / d] >> ((t % d) as u16)) & 1u16) as int
}

/// `sum_{l < n} b[8k + l] * 2^l` (FIPS 203 Algorithm 3, `BitsToBytes`).
pub open spec fn spec_enc_partial(f: Seq<u16>, d: int, k: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        spec_enc_partial(f, d, k, (n - 1) as nat) + spec_fbit(f, d, 8 * k + (n - 1) as int)
            * spec_p2((n - 1) as nat)
    }
}

pub open spec fn spec_enc_byte(f: Seq<u16>, d: int, k: int) -> u8 {
    spec_enc_partial(f, d, k, 8) as u8
}

/// FIPS 203 Algorithm 5 `ByteEncode_d`: 256 `d`-bit integers to `32 * d` bytes.
pub open spec fn spec_byte_encode(d: int, f: Seq<u16>) -> Seq<u8> {
    Seq::new((32 * d) as nat, |k: int| spec_enc_byte(f, d, k))
}

/// Bit `t` of the little-endian bit string of the bytes `b` (FIPS 203 Algorithm 4,
/// `BytesToBits`).
pub open spec fn spec_bbit(b: Seq<u8>, t: int) -> int {
    ((b[t / 8] >> ((t % 8) as u8)) & 1u8) as int
}

/// `sum_{j < n} b[s + j] * 2^j`.
pub open spec fn spec_bits_val(b: Seq<u8>, s: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        spec_bits_val(b, s, (n - 1) as nat) + spec_bbit(b, s + (n - 1) as int) * spec_p2(
            (n - 1) as nat,
        )
    }
}

/// Coefficient `i` of FIPS 203 Algorithm 6 `ByteDecode_d`: `(sum_j b[i*d + j] 2^j) mod m`.
pub open spec fn spec_dec_coeff(b: Seq<u8>, d: int, m: int, i: int) -> int {
    spec_bits_val(b, i * d, d as nat) % m
}

/// FIPS 203 Algorithm 6 `ByteDecode_d` with modulus `m` (`2^d` for `d < 12`, `q` for `d = 12`).
pub open spec fn spec_byte_decode(d: int, m: int, b: Seq<u8>) -> Seq<u16> {
    Seq::new(256, |i: int| spec_dec_coeff(b, d, m, i) as u16)
}

proof fn lemma_enc_partial_succ(f: Seq<u16>, d: int, k: int, n: nat)
    ensures
        spec_enc_partial(f, d, k, n + 1) == spec_enc_partial(f, d, k, n) + spec_fbit(
            f,
            d,
            8 * k + n as int,
        ) * spec_p2(n),
{
    assert(((n + 1 - 1) as nat) == n);
}

proof fn lemma_bits_val_succ(b: Seq<u8>, s: int, n: nat)
    ensures
        spec_bits_val(b, s, n + 1) == spec_bits_val(b, s, n) + spec_bbit(b, s + n as int)
            * spec_p2(n),
{
    assert(((n + 1 - 1) as nat) == n);
}

pub open spec fn spec_p2_tab(n: nat) -> int {
    if n == 0 { 1int } else if n == 1 { 2int } else if n == 2 { 4int } else if n == 3 { 8int }
    else if n == 4 { 16int } else if n == 5 { 32int } else if n == 6 { 64int } else if n == 7 { 128int }
    else if n == 8 { 256int } else if n == 9 { 512int } else if n == 10 { 1024int }
    else if n == 11 { 2048int } else if n == 12 { 4096int } else { 0int }
}

proof fn lemma_p2_table(n: nat)
    requires
        n <= 12,
    ensures
        spec_p2(n) == spec_p2_tab(n),
{
    reveal_with_fuel(spec_p2, 13);
}


proof fn lemma_bit_sum_8(
    b0: u16,
    b1: u16,
    b2: u16,
    b3: u16,
    b4: u16,
    b5: u16,
    b6: u16,
    b7: u16,
    r: u8,
)
    requires
        b0 <= 1 && b1 <= 1 && b2 <= 1 && b3 <= 1 && b4 <= 1 && b5 <= 1 && b6 <= 1 && b7 <= 1,
        (r as u16) == (b0 | (b1 << 1u16) | (b2 << 2u16) | (b3 << 3u16) | (b4 << 4u16)
            | (b5 << 5u16) | (b6 << 6u16) | (b7 << 7u16)),
    ensures
        b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 == r as int,
{
    assert(add(
        add(add(b0, mul(b1, 2u16)), add(mul(b2, 4u16), mul(b3, 8u16))),
        add(add(mul(b4, 16u16), mul(b5, 32u16)), add(mul(b6, 64u16), mul(b7, 128u16))),
    ) == (b0 | (b1 << 1u16) | (b2 << 2u16) | (b3 << 3u16) | (b4 << 4u16) | (b5 << 5u16)
        | (b6 << 6u16) | (b7 << 7u16))) by (bit_vector)
        requires
            b0 <= 1u16 && b1 <= 1u16 && b2 <= 1u16 && b3 <= 1u16 && b4 <= 1u16 && b5 <= 1u16
                && b6 <= 1u16 && b7 <= 1u16,
    ;
}

proof fn lemma_enc12_group(f: Seq<u16>, g: int)
    requires
        f.len() == 256,
        0 <= g < 128,
    ensures
        spec_enc_byte(f, 12, 3 * g) == (f[2 * g] & 0xffu16) as u8,
        spec_enc_byte(f, 12, 3 * g + 1)
            == (((f[2 * g] >> 8u16) & 0x0fu16) | ((f[2 * g + 1] & 0x0fu16) << 4u16)) as u8,
        spec_enc_byte(f, 12, 3 * g + 2) == ((f[2 * g + 1] >> 4u16) & 0xffu16) as u8,
{
    reveal_with_fuel(spec_enc_partial, 9);
    reveal_with_fuel(spec_p2, 9);
    let c0 = f[2 * g];
    let c1 = f[2 * g + 1];
    let r0 = (c0 & 0xffu16) as u8;
    let r1 = (((c0 >> 8u16) & 0x0fu16) | ((c1 & 0x0fu16) << 4u16)) as u8;
    let r2 = ((c1 >> 4u16) & 0xffu16) as u8;
    assert((r0 as u16) == (((c0 >> 0u16) & 1u16) | (((c0 >> 1u16) & 1u16) << 1u16)
        | (((c0 >> 2u16) & 1u16) << 2u16) | (((c0 >> 3u16) & 1u16) << 3u16)
        | (((c0 >> 4u16) & 1u16) << 4u16) | (((c0 >> 5u16) & 1u16) << 5u16)
        | (((c0 >> 6u16) & 1u16) << 6u16) | (((c0 >> 7u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r0 == (c0 & 0xffu16) as u8,
    ;
    assert((r1 as u16) == (((c0 >> 8u16) & 1u16) | (((c0 >> 9u16) & 1u16) << 1u16)
        | (((c0 >> 10u16) & 1u16) << 2u16) | (((c0 >> 11u16) & 1u16) << 3u16)
        | (((c1 >> 0u16) & 1u16) << 4u16) | (((c1 >> 1u16) & 1u16) << 5u16)
        | (((c1 >> 2u16) & 1u16) << 6u16) | (((c1 >> 3u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r1 == (((c0 >> 8u16) & 0x0fu16) | ((c1 & 0x0fu16) << 4u16)) as u8,
    ;
    assert((r2 as u16) == (((c1 >> 4u16) & 1u16) | (((c1 >> 5u16) & 1u16) << 1u16)
        | (((c1 >> 6u16) & 1u16) << 2u16) | (((c1 >> 7u16) & 1u16) << 3u16)
        | (((c1 >> 8u16) & 1u16) << 4u16) | (((c1 >> 9u16) & 1u16) << 5u16)
        | (((c1 >> 10u16) & 1u16) << 6u16) | (((c1 >> 11u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r2 == ((c1 >> 4u16) & 0xffu16) as u8,
    ;
    assert(((c0 >> 0u16) & 1u16) <= 1u16 && ((c0 >> 1u16) & 1u16) <= 1u16
        && ((c0 >> 2u16) & 1u16) <= 1u16 && ((c0 >> 3u16) & 1u16) <= 1u16
        && ((c0 >> 4u16) & 1u16) <= 1u16 && ((c0 >> 5u16) & 1u16) <= 1u16
        && ((c0 >> 6u16) & 1u16) <= 1u16 && ((c0 >> 7u16) & 1u16) <= 1u16
        && ((c0 >> 8u16) & 1u16) <= 1u16 && ((c0 >> 9u16) & 1u16) <= 1u16
        && ((c0 >> 10u16) & 1u16) <= 1u16 && ((c0 >> 11u16) & 1u16) <= 1u16
        && ((c1 >> 0u16) & 1u16) <= 1u16 && ((c1 >> 1u16) & 1u16) <= 1u16
        && ((c1 >> 2u16) & 1u16) <= 1u16 && ((c1 >> 3u16) & 1u16) <= 1u16
        && ((c1 >> 4u16) & 1u16) <= 1u16 && ((c1 >> 5u16) & 1u16) <= 1u16
        && ((c1 >> 6u16) & 1u16) <= 1u16 && ((c1 >> 7u16) & 1u16) <= 1u16
        && ((c1 >> 8u16) & 1u16) <= 1u16 && ((c1 >> 9u16) & 1u16) <= 1u16
        && ((c1 >> 10u16) & 1u16) <= 1u16 && ((c1 >> 11u16) & 1u16) <= 1u16) by (bit_vector);
    lemma_bit_sum_8(
        (c0 >> 0u16) & 1u16, (c0 >> 1u16) & 1u16, (c0 >> 2u16) & 1u16, (c0 >> 3u16) & 1u16,
        (c0 >> 4u16) & 1u16, (c0 >> 5u16) & 1u16, (c0 >> 6u16) & 1u16, (c0 >> 7u16) & 1u16,
        r0,
    );
    lemma_bit_sum_8(
        (c0 >> 8u16) & 1u16, (c0 >> 9u16) & 1u16, (c0 >> 10u16) & 1u16, (c0 >> 11u16) & 1u16,
        (c1 >> 0u16) & 1u16, (c1 >> 1u16) & 1u16, (c1 >> 2u16) & 1u16, (c1 >> 3u16) & 1u16,
        r1,
    );
    lemma_bit_sum_8(
        (c1 >> 4u16) & 1u16, (c1 >> 5u16) & 1u16, (c1 >> 6u16) & 1u16, (c1 >> 7u16) & 1u16,
        (c1 >> 8u16) & 1u16, (c1 >> 9u16) & 1u16, (c1 >> 10u16) & 1u16, (c1 >> 11u16) & 1u16,
        r2,
    );
}

proof fn lemma_enc10_group(f: Seq<u16>, g: int)
    requires
        f.len() == 256,
        0 <= g < 64,
    ensures
        spec_enc_byte(f, 10, 5 * g) == (f[4 * g] & 0xffu16) as u8,
        spec_enc_byte(f, 10, 5 * g + 1)
            == (((f[4 * g] >> 8u16) & 0x03u16) | ((f[4 * g + 1] & 0x3fu16) << 2u16)) as u8,
        spec_enc_byte(f, 10, 5 * g + 2)
            == (((f[4 * g + 1] >> 6u16) & 0x0fu16) | ((f[4 * g + 2] & 0x0fu16) << 4u16)) as u8,
        spec_enc_byte(f, 10, 5 * g + 3)
            == (((f[4 * g + 2] >> 4u16) & 0x3fu16) | ((f[4 * g + 3] & 0x03u16) << 6u16)) as u8,
        spec_enc_byte(f, 10, 5 * g + 4) == ((f[4 * g + 3] >> 2u16) & 0xffu16) as u8,
{
    reveal_with_fuel(spec_enc_partial, 9);
    reveal_with_fuel(spec_p2, 9);
    let c0 = f[4 * g];
    let c1 = f[4 * g + 1];
    let c2 = f[4 * g + 2];
    let c3 = f[4 * g + 3];
    let r0 = (c0 & 0xffu16) as u8;
    let r1 = (((c0 >> 8u16) & 0x03u16) | ((c1 & 0x3fu16) << 2u16)) as u8;
    let r2 = (((c1 >> 6u16) & 0x0fu16) | ((c2 & 0x0fu16) << 4u16)) as u8;
    let r3 = (((c2 >> 4u16) & 0x3fu16) | ((c3 & 0x03u16) << 6u16)) as u8;
    let r4 = ((c3 >> 2u16) & 0xffu16) as u8;
    assert((r0 as u16) == (((c0 >> 0u16) & 1u16) | (((c0 >> 1u16) & 1u16) << 1u16)
        | (((c0 >> 2u16) & 1u16) << 2u16) | (((c0 >> 3u16) & 1u16) << 3u16)
        | (((c0 >> 4u16) & 1u16) << 4u16) | (((c0 >> 5u16) & 1u16) << 5u16)
        | (((c0 >> 6u16) & 1u16) << 6u16) | (((c0 >> 7u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r0 == (c0 & 0xffu16) as u8,
    ;
    assert((r1 as u16) == (((c0 >> 8u16) & 1u16) | (((c0 >> 9u16) & 1u16) << 1u16)
        | (((c1 >> 0u16) & 1u16) << 2u16) | (((c1 >> 1u16) & 1u16) << 3u16)
        | (((c1 >> 2u16) & 1u16) << 4u16) | (((c1 >> 3u16) & 1u16) << 5u16)
        | (((c1 >> 4u16) & 1u16) << 6u16) | (((c1 >> 5u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r1 == (((c0 >> 8u16) & 0x03u16) | ((c1 & 0x3fu16) << 2u16)) as u8,
    ;
    assert((r2 as u16) == (((c1 >> 6u16) & 1u16) | (((c1 >> 7u16) & 1u16) << 1u16)
        | (((c1 >> 8u16) & 1u16) << 2u16) | (((c1 >> 9u16) & 1u16) << 3u16)
        | (((c2 >> 0u16) & 1u16) << 4u16) | (((c2 >> 1u16) & 1u16) << 5u16)
        | (((c2 >> 2u16) & 1u16) << 6u16) | (((c2 >> 3u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r2 == (((c1 >> 6u16) & 0x0fu16) | ((c2 & 0x0fu16) << 4u16)) as u8,
    ;
    assert((r3 as u16) == (((c2 >> 4u16) & 1u16) | (((c2 >> 5u16) & 1u16) << 1u16)
        | (((c2 >> 6u16) & 1u16) << 2u16) | (((c2 >> 7u16) & 1u16) << 3u16)
        | (((c2 >> 8u16) & 1u16) << 4u16) | (((c2 >> 9u16) & 1u16) << 5u16)
        | (((c3 >> 0u16) & 1u16) << 6u16) | (((c3 >> 1u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r3 == (((c2 >> 4u16) & 0x3fu16) | ((c3 & 0x03u16) << 6u16)) as u8,
    ;
    assert((r4 as u16) == (((c3 >> 2u16) & 1u16) | (((c3 >> 3u16) & 1u16) << 1u16)
        | (((c3 >> 4u16) & 1u16) << 2u16) | (((c3 >> 5u16) & 1u16) << 3u16)
        | (((c3 >> 6u16) & 1u16) << 4u16) | (((c3 >> 7u16) & 1u16) << 5u16)
        | (((c3 >> 8u16) & 1u16) << 6u16) | (((c3 >> 9u16) & 1u16) << 7u16))) by (bit_vector)
        requires
            r4 == ((c3 >> 2u16) & 0xffu16) as u8,
    ;
    assert(((c0 >> 0u16) & 1u16) <= 1u16 && ((c0 >> 1u16) & 1u16) <= 1u16
        && ((c0 >> 2u16) & 1u16) <= 1u16 && ((c0 >> 3u16) & 1u16) <= 1u16
        && ((c0 >> 4u16) & 1u16) <= 1u16 && ((c0 >> 5u16) & 1u16) <= 1u16
        && ((c0 >> 6u16) & 1u16) <= 1u16 && ((c0 >> 7u16) & 1u16) <= 1u16
        && ((c0 >> 8u16) & 1u16) <= 1u16 && ((c0 >> 9u16) & 1u16) <= 1u16
        && ((c1 >> 0u16) & 1u16) <= 1u16 && ((c1 >> 1u16) & 1u16) <= 1u16
        && ((c1 >> 2u16) & 1u16) <= 1u16 && ((c1 >> 3u16) & 1u16) <= 1u16
        && ((c1 >> 4u16) & 1u16) <= 1u16 && ((c1 >> 5u16) & 1u16) <= 1u16
        && ((c1 >> 6u16) & 1u16) <= 1u16 && ((c1 >> 7u16) & 1u16) <= 1u16
        && ((c1 >> 8u16) & 1u16) <= 1u16 && ((c1 >> 9u16) & 1u16) <= 1u16
        && ((c2 >> 0u16) & 1u16) <= 1u16 && ((c2 >> 1u16) & 1u16) <= 1u16
        && ((c2 >> 2u16) & 1u16) <= 1u16 && ((c2 >> 3u16) & 1u16) <= 1u16
        && ((c2 >> 4u16) & 1u16) <= 1u16 && ((c2 >> 5u16) & 1u16) <= 1u16
        && ((c2 >> 6u16) & 1u16) <= 1u16 && ((c2 >> 7u16) & 1u16) <= 1u16
        && ((c2 >> 8u16) & 1u16) <= 1u16 && ((c2 >> 9u16) & 1u16) <= 1u16
        && ((c3 >> 0u16) & 1u16) <= 1u16 && ((c3 >> 1u16) & 1u16) <= 1u16
        && ((c3 >> 2u16) & 1u16) <= 1u16 && ((c3 >> 3u16) & 1u16) <= 1u16
        && ((c3 >> 4u16) & 1u16) <= 1u16 && ((c3 >> 5u16) & 1u16) <= 1u16
        && ((c3 >> 6u16) & 1u16) <= 1u16 && ((c3 >> 7u16) & 1u16) <= 1u16
        && ((c3 >> 8u16) & 1u16) <= 1u16 && ((c3 >> 9u16) & 1u16) <= 1u16) by (bit_vector);
    lemma_bit_sum_8(
        (c0 >> 0u16) & 1u16, (c0 >> 1u16) & 1u16, (c0 >> 2u16) & 1u16, (c0 >> 3u16) & 1u16,
        (c0 >> 4u16) & 1u16, (c0 >> 5u16) & 1u16, (c0 >> 6u16) & 1u16, (c0 >> 7u16) & 1u16,
        r0,
    );
    lemma_bit_sum_8(
        (c0 >> 8u16) & 1u16, (c0 >> 9u16) & 1u16, (c1 >> 0u16) & 1u16, (c1 >> 1u16) & 1u16,
        (c1 >> 2u16) & 1u16, (c1 >> 3u16) & 1u16, (c1 >> 4u16) & 1u16, (c1 >> 5u16) & 1u16,
        r1,
    );
    lemma_bit_sum_8(
        (c1 >> 6u16) & 1u16, (c1 >> 7u16) & 1u16, (c1 >> 8u16) & 1u16, (c1 >> 9u16) & 1u16,
        (c2 >> 0u16) & 1u16, (c2 >> 1u16) & 1u16, (c2 >> 2u16) & 1u16, (c2 >> 3u16) & 1u16,
        r2,
    );
    lemma_bit_sum_8(
        (c2 >> 4u16) & 1u16, (c2 >> 5u16) & 1u16, (c2 >> 6u16) & 1u16, (c2 >> 7u16) & 1u16,
        (c2 >> 8u16) & 1u16, (c2 >> 9u16) & 1u16, (c3 >> 0u16) & 1u16, (c3 >> 1u16) & 1u16,
        r3,
    );
    lemma_bit_sum_8(
        (c3 >> 2u16) & 1u16, (c3 >> 3u16) & 1u16, (c3 >> 4u16) & 1u16, (c3 >> 5u16) & 1u16,
        (c3 >> 6u16) & 1u16, (c3 >> 7u16) & 1u16, (c3 >> 8u16) & 1u16, (c3 >> 9u16) & 1u16,
        r4,
    );
}

/// FIPS 203 Algorithm 5 `ByteEncode_12`: writes `384` bytes at `out[off..]`.
pub fn byte_encode_12(p: &Poly, out: &mut [u8], off: usize)
    requires
        off + 384 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(off as int, (off + 384) as int) == spec_byte_encode(12, p@),
        forall|m: int|
            0 <= m < final(out)@.len() && (m < off || m >= off + 384) ==> final(out)@[m]
                == old(out)@[m],
{
    let _n: usize = out.len();
    let mut g: usize = 0;
    while g < 128
        invariant
            0 <= g <= 128,
            _n == out@.len(),
            off + 384 <= old(out)@.len(),
            out@.len() == old(out)@.len(),
            forall|m: int|
                0 <= m < 3 * (g as int) ==> #[trigger] out@[off + m] == spec_enc_byte(p@, 12, m),
            forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + 3 * (g as int))
                    ==> #[trigger] out@[m] == old(out)@[m],
        decreases 128 - g,
    {
        let c0: u16 = p[2 * g];
        let c1: u16 = p[2 * g + 1];
        let b0: u8 = (c0 & 0xff) as u8;
        let b1: u8 = (((c0 >> 8) & 0x0f) | ((c1 & 0x0f) << 4)) as u8;
        let b2: u8 = ((c1 >> 4) & 0xff) as u8;
        let ghost prev = out@;
        let base: usize = off + 3 * g;
        out[base] = b0;
        out[base + 1] = b1;
        out[base + 2] = b2;
        proof {
            lemma_enc12_group(p@, g as int);
            assert forall|m: int| 0 <= m < 3 * ((g + 1) as int)
                implies #[trigger] out@[off + m] == spec_enc_byte(p@, 12, m)
            by {
                if m < 3 * (g as int) {
                    assert(out@[off + m] == prev[off + m]);
                }
            }
            assert forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + 3 * ((g + 1) as int))
                implies #[trigger] out@[m] == old(out)@[m]
            by {
                assert(out@[m] == prev[m]);
            }
        }
        g += 1;
    }
    proof {
        assert forall|m: int| 0 <= m < 384 implies out@.subrange(off as int, (off + 384) as int)[m]
            == spec_byte_encode(12, p@)[m] by {
            assert(out@[off + m] == spec_enc_byte(p@, 12, m));
        }
        assert(out@.subrange(off as int, (off + 384) as int) =~= spec_byte_encode(12, p@));
    }
}

/// FIPS 203 Algorithm 6 `ByteDecode_12`: reads `384` bytes at `inp[off..]`.
pub fn byte_decode_12(inp: &[u8], off: usize, f: &mut Poly)
    requires
        off + 384 <= inp@.len(),
    ensures
        final(f)@ == spec_byte_decode(12, 3329, inp@.subrange(off as int, (off + 384) as int)),
        spec_poly_lt(final(f)@, 3329),
{
    let ghost bs = inp@.subrange(off as int, (off + 384) as int);
    let _n: usize = inp.len();
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            _n == inp@.len(),
            off + 384 <= inp@.len(),
            bs == inp@.subrange(off as int, (off + 384) as int),
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] == spec_dec_coeff(bs, 12, 3329, m) as u16,
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] < 3329,
        decreases 256 - i,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut j: usize = 0;
        while j < 12
            invariant
                0 <= j <= 12,
                i < 256,
                _n == inp@.len(),
                off + 384 <= inp@.len(),
                bs == inp@.subrange(off as int, (off + 384) as int),
                pw as int == spec_p2(j as nat),
                acc as int == spec_bits_val(bs, (12 * i) as int, j as nat),
                acc < pw,
            decreases 12 - j,
        {
            let t: usize = 12 * i + j;
            let byte: u8 = inp[off + t / 8];
            let sh: u8 = (t % 8) as u8;
            let bit: u32 = ((byte >> sh) & 1) as u32;
            proof {
                lemma_p2_table(j as nat);
                lemma_p2_succ(j as nat);
                lemma_bits_val_succ(bs, (12 * i) as int, j as nat);
                assert(pw <= 2048);
                assert(((byte >> sh) & 1u8) <= 1u8) by (bit_vector);
                assert(bs[(t / 8) as int] == inp@[(off + t / 8) as int]);
                assert((bit as int) == spec_bbit(bs, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            j += 1;
        }
        proof {
            lemma_p2_table(12 as nat);
            assert(acc < 4096);
        }
        let r = barrett_reduce(acc);
        f[i] = r as u16;
        i += 1;
    }
    proof {
        assert(f@ =~= spec_byte_decode(12, 3329, bs));
    }
}

/// FIPS 203 Algorithm 5 `ByteEncode_10`: writes `320` bytes at `out[off..]`.
pub fn byte_encode_10(p: &Poly, out: &mut [u8], off: usize)
    requires
        off + 320 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(off as int, (off + 320) as int) == spec_byte_encode(10, p@),
        forall|m: int|
            0 <= m < final(out)@.len() && (m < off || m >= off + 320) ==> final(out)@[m]
                == old(out)@[m],
{
    let _n: usize = out.len();
    let mut g: usize = 0;
    while g < 64
        invariant
            0 <= g <= 64,
            _n == out@.len(),
            off + 320 <= old(out)@.len(),
            out@.len() == old(out)@.len(),
            forall|m: int|
                0 <= m < 5 * (g as int) ==> #[trigger] out@[off + m] == spec_enc_byte(p@, 10, m),
            forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + 5 * (g as int))
                    ==> #[trigger] out@[m] == old(out)@[m],
        decreases 64 - g,
    {
        let c0: u16 = p[4 * g];
        let c1: u16 = p[4 * g + 1];
        let c2: u16 = p[4 * g + 2];
        let c3: u16 = p[4 * g + 3];
        let b0: u8 = (c0 & 0xff) as u8;
        let b1: u8 = (((c0 >> 8) & 0x03) | ((c1 & 0x3f) << 2)) as u8;
        let b2: u8 = (((c1 >> 6) & 0x0f) | ((c2 & 0x0f) << 4)) as u8;
        let b3: u8 = (((c2 >> 4) & 0x3f) | ((c3 & 0x03) << 6)) as u8;
        let b4: u8 = ((c3 >> 2) & 0xff) as u8;
        let ghost prev = out@;
        let base: usize = off + 5 * g;
        out[base] = b0;
        out[base + 1] = b1;
        out[base + 2] = b2;
        out[base + 3] = b3;
        out[base + 4] = b4;
        proof {
            lemma_enc10_group(p@, g as int);
            assert forall|m: int| 0 <= m < 5 * ((g + 1) as int)
                implies #[trigger] out@[off + m] == spec_enc_byte(p@, 10, m)
            by {
                if m < 5 * (g as int) {
                    assert(out@[off + m] == prev[off + m]);
                }
            }
            assert forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + 5 * ((g + 1) as int))
                implies #[trigger] out@[m] == old(out)@[m]
            by {
                assert(out@[m] == prev[m]);
            }
        }
        g += 1;
    }
    proof {
        assert forall|m: int| 0 <= m < 320 implies out@.subrange(off as int, (off + 320) as int)[m]
            == spec_byte_encode(10, p@)[m] by {
            assert(out@[off + m] == spec_enc_byte(p@, 10, m));
        }
        assert(out@.subrange(off as int, (off + 320) as int) =~= spec_byte_encode(10, p@));
    }
}

/// FIPS 203 Algorithm 6 `ByteDecode_10`: reads `320` bytes at `inp[off..]`.
pub fn byte_decode_10(inp: &[u8], off: usize, f: &mut Poly)
    requires
        off + 320 <= inp@.len(),
    ensures
        final(f)@ == spec_byte_decode(10, 1024, inp@.subrange(off as int, (off + 320) as int)),
        spec_poly_lt(final(f)@, 1024),
{
    let ghost bs = inp@.subrange(off as int, (off + 320) as int);
    let _n: usize = inp.len();
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            _n == inp@.len(),
            off + 320 <= inp@.len(),
            bs == inp@.subrange(off as int, (off + 320) as int),
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] == spec_dec_coeff(bs, 10, 1024, m) as u16,
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] < 1024,
        decreases 256 - i,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut j: usize = 0;
        while j < 10
            invariant
                0 <= j <= 10,
                i < 256,
                _n == inp@.len(),
                off + 320 <= inp@.len(),
                bs == inp@.subrange(off as int, (off + 320) as int),
                pw as int == spec_p2(j as nat),
                acc as int == spec_bits_val(bs, (10 * i) as int, j as nat),
                acc < pw,
            decreases 10 - j,
        {
            let t: usize = 10 * i + j;
            let byte: u8 = inp[off + t / 8];
            let sh: u8 = (t % 8) as u8;
            let bit: u32 = ((byte >> sh) & 1) as u32;
            proof {
                lemma_p2_table(j as nat);
                lemma_p2_succ(j as nat);
                lemma_bits_val_succ(bs, (10 * i) as int, j as nat);
                assert(pw <= 2048);
                assert(((byte >> sh) & 1u8) <= 1u8) by (bit_vector);
                assert(bs[(t / 8) as int] == inp@[(off + t / 8) as int]);
                assert((bit as int) == spec_bbit(bs, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            j += 1;
        }
        proof {
            lemma_p2_table(10 as nat);
            assert(acc < 1024);
        }
        proof {
            vstd::arithmetic::div_mod::lemma_small_mod(acc as nat, 1024 as nat);
        }
        f[i] = acc as u16;
        i += 1;
    }
    proof {
        assert(f@ =~= spec_byte_decode(10, 1024, bs));
    }
}

/// FIPS 203 Algorithm 5 `ByteEncode_4`: writes `128` bytes at `out[off..]`.
pub fn byte_encode_4(p: &Poly, out: &mut [u8], off: usize)
    requires
        off + 128 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(off as int, (off + 128) as int) == spec_byte_encode(4, p@),
        forall|m: int|
            0 <= m < final(out)@.len() && (m < off || m >= off + 128) ==> final(out)@[m]
                == old(out)@[m],
{
    let _n: usize = out.len();
    let mut k: usize = 0;
    while k < 128
        invariant
            0 <= k <= 128,
            _n == out@.len(),
            off + 128 <= old(out)@.len(),
            out@.len() == old(out)@.len(),
            forall|m: int| 0 <= m < k ==> #[trigger] out@[off + m] == spec_enc_byte(p@, 4, m),
            forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + k) ==> #[trigger] out@[m]
                    == old(out)@[m],
        decreases 128 - k,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut l: usize = 0;
        while l < 8
            invariant
                0 <= l <= 8,
                k < 128,
                pw as int == spec_p2(l as nat),
                acc as int == spec_enc_partial(p@, 4, k as int, l as nat),
                acc < pw,
            decreases 8 - l,
        {
            let t: usize = 8 * k + l;
            let c: u16 = p[t / 4];
            let sh: u16 = (t % 4) as u16;
            let bit: u32 = ((c >> sh) & 1) as u32;
            proof {
                lemma_p2_table(l as nat);
                lemma_p2_succ(l as nat);
                lemma_enc_partial_succ(p@, 4, k as int, l as nat);
                assert(pw <= 128);
                assert(((c >> sh) & 1u16) <= 1u16) by (bit_vector);
                assert((bit as int) == spec_fbit(p@, 4, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            l += 1;
        }
        proof {
            lemma_p2_table(8);
            assert(acc < 256);
        }
        let ghost prev = out@;
        let idx: usize = off + k;
        out[idx] = acc as u8;
        k += 1;
    }
    proof {
        assert forall|m: int| 0 <= m < 128 implies out@.subrange(off as int, (off + 128) as int)[m]
            == spec_byte_encode(4, p@)[m] by {
            assert(out@[off + m] == spec_enc_byte(p@, 4, m));
        }
        assert(out@.subrange(off as int, (off + 128) as int) =~= spec_byte_encode(4, p@));
    }
}

/// FIPS 203 Algorithm 6 `ByteDecode_4`: reads `128` bytes at `inp[off..]`.
pub fn byte_decode_4(inp: &[u8], off: usize, f: &mut Poly)
    requires
        off + 128 <= inp@.len(),
    ensures
        final(f)@ == spec_byte_decode(4, 16, inp@.subrange(off as int, (off + 128) as int)),
        spec_poly_lt(final(f)@, 16),
{
    let ghost bs = inp@.subrange(off as int, (off + 128) as int);
    let _n: usize = inp.len();
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            _n == inp@.len(),
            off + 128 <= inp@.len(),
            bs == inp@.subrange(off as int, (off + 128) as int),
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] == spec_dec_coeff(bs, 4, 16, m) as u16,
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] < 16,
        decreases 256 - i,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut j: usize = 0;
        while j < 4
            invariant
                0 <= j <= 4,
                i < 256,
                _n == inp@.len(),
                off + 128 <= inp@.len(),
                bs == inp@.subrange(off as int, (off + 128) as int),
                pw as int == spec_p2(j as nat),
                acc as int == spec_bits_val(bs, (4 * i) as int, j as nat),
                acc < pw,
            decreases 4 - j,
        {
            let t: usize = 4 * i + j;
            let byte: u8 = inp[off + t / 8];
            let sh: u8 = (t % 8) as u8;
            let bit: u32 = ((byte >> sh) & 1) as u32;
            proof {
                lemma_p2_table(j as nat);
                lemma_p2_succ(j as nat);
                lemma_bits_val_succ(bs, (4 * i) as int, j as nat);
                assert(pw <= 2048);
                assert(((byte >> sh) & 1u8) <= 1u8) by (bit_vector);
                assert(bs[(t / 8) as int] == inp@[(off + t / 8) as int]);
                assert((bit as int) == spec_bbit(bs, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            j += 1;
        }
        proof {
            lemma_p2_table(4 as nat);
            assert(acc < 16);
        }
        proof {
            vstd::arithmetic::div_mod::lemma_small_mod(acc as nat, 16 as nat);
        }
        f[i] = acc as u16;
        i += 1;
    }
    proof {
        assert(f@ =~= spec_byte_decode(4, 16, bs));
    }
}

/// FIPS 203 Algorithm 5 `ByteEncode_1`: writes `32` bytes at `out[off..]`.
pub fn byte_encode_1(p: &Poly, out: &mut [u8], off: usize)
    requires
        off + 32 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(off as int, (off + 32) as int) == spec_byte_encode(1, p@),
        forall|m: int|
            0 <= m < final(out)@.len() && (m < off || m >= off + 32) ==> final(out)@[m]
                == old(out)@[m],
{
    let _n: usize = out.len();
    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            _n == out@.len(),
            off + 32 <= old(out)@.len(),
            out@.len() == old(out)@.len(),
            forall|m: int| 0 <= m < k ==> #[trigger] out@[off + m] == spec_enc_byte(p@, 1, m),
            forall|m: int|
                0 <= m < out@.len() && (m < off || m >= off + k) ==> #[trigger] out@[m]
                    == old(out)@[m],
        decreases 32 - k,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut l: usize = 0;
        while l < 8
            invariant
                0 <= l <= 8,
                k < 32,
                pw as int == spec_p2(l as nat),
                acc as int == spec_enc_partial(p@, 1, k as int, l as nat),
                acc < pw,
            decreases 8 - l,
        {
            let t: usize = 8 * k + l;
            let c: u16 = p[t];
            let bit: u32 = (c & 1) as u32;
            proof {
                lemma_p2_table(l as nat);
                lemma_p2_succ(l as nat);
                lemma_enc_partial_succ(p@, 1, k as int, l as nat);
                assert(pw <= 128);
                assert((c & 1u16) <= 1u16) by (bit_vector);
                assert((c >> 0u16) == c) by (bit_vector);
                assert((bit as int) == spec_fbit(p@, 1, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            l += 1;
        }
        proof {
            lemma_p2_table(8);
            assert(acc < 256);
        }
        let ghost prev = out@;
        let idx: usize = off + k;
        out[idx] = acc as u8;
        k += 1;
    }
    proof {
        assert forall|m: int| 0 <= m < 32 implies out@.subrange(off as int, (off + 32) as int)[m]
            == spec_byte_encode(1, p@)[m] by {
            assert(out@[off + m] == spec_enc_byte(p@, 1, m));
        }
        assert(out@.subrange(off as int, (off + 32) as int) =~= spec_byte_encode(1, p@));
    }
}

/// FIPS 203 Algorithm 6 `ByteDecode_1`: reads `32` bytes at `inp[off..]`.
pub fn byte_decode_1(inp: &[u8], off: usize, f: &mut Poly)
    requires
        off + 32 <= inp@.len(),
    ensures
        final(f)@ == spec_byte_decode(1, 2, inp@.subrange(off as int, (off + 32) as int)),
        spec_poly_lt(final(f)@, 2),
{
    let ghost bs = inp@.subrange(off as int, (off + 32) as int);
    let _n: usize = inp.len();
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            _n == inp@.len(),
            off + 32 <= inp@.len(),
            bs == inp@.subrange(off as int, (off + 32) as int),
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] == spec_dec_coeff(bs, 1, 2, m) as u16,
            forall|m: int| 0 <= m < i ==> #[trigger] f@[m] < 2,
        decreases 256 - i,
    {
        let mut acc: u32 = 0;
        let mut pw: u32 = 1;
        let mut j: usize = 0;
        while j < 1
            invariant
                0 <= j <= 1,
                i < 256,
                _n == inp@.len(),
                off + 32 <= inp@.len(),
                bs == inp@.subrange(off as int, (off + 32) as int),
                pw as int == spec_p2(j as nat),
                acc as int == spec_bits_val(bs, (1 * i) as int, j as nat),
                acc < pw,
            decreases 1 - j,
        {
            let t: usize = 1 * i + j;
            let byte: u8 = inp[off + t / 8];
            let sh: u8 = (t % 8) as u8;
            let bit: u32 = ((byte >> sh) & 1) as u32;
            proof {
                lemma_p2_table(j as nat);
                lemma_p2_succ(j as nat);
                lemma_bits_val_succ(bs, (1 * i) as int, j as nat);
                assert(pw <= 2048);
                assert(((byte >> sh) & 1u8) <= 1u8) by (bit_vector);
                assert(bs[(t / 8) as int] == inp@[(off + t / 8) as int]);
                assert((bit as int) == spec_bbit(bs, t as int));
                assert(bit <= 1);
                assert(bit * pw <= pw) by (nonlinear_arith)
                    requires
                        bit <= 1,
                ;
            }
            acc = acc + bit * pw;
            pw = pw * 2;
            j += 1;
        }
        proof {
            lemma_p2_table(1 as nat);
            assert(acc < 2);
        }
        proof {
            vstd::arithmetic::div_mod::lemma_small_mod(acc as nat, 2 as nat);
        }
        f[i] = acc as u16;
        i += 1;
    }
    proof {
        assert(f@ =~= spec_byte_decode(1, 2, bs));
    }
}

} // verus!
