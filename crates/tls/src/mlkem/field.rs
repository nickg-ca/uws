//! ML-KEM-768 (FIPS 203) arithmetic in `Z_q`, `q = 3329`: exact branch-free Barrett reduction,
//! `Compress_d` / `Decompress_d` for `d in {1, 4, 10}`, and the polynomial type.
//!
//! Coefficients are canonical `u16` values in `[0, q)` (or `[0, 2^d)` between `Compress` and
//! `Decompress`). Nothing here divides: reductions are a multiply, a shift, a multiply and a
//! subtract, with no data-dependent branches.

use vstd::prelude::*;

verus! {

/// A polynomial in `R_q` / `T_q`: 256 coefficients.
pub type Poly = [u16; 256];

/// `q = 3329`.
pub const Q: u32 = 3329;

/// `M = ceil(2^36 / q)`; `M * q = 2^36 + 1655`, so `(x * M) >> 36 == x / q` exactly for
/// `0 <= x <= 41_519_287`.
pub const BARRETT_M: u64 = 20_642_679;

/// Largest input accepted by `barrett_reduce` (comfortably inside the exact range).
pub const BARRETT_MAX: u32 = 40_000_000;

// ---------------------------------------------------------------------------
// Specs
// ---------------------------------------------------------------------------

pub open spec fn spec_add_q(a: int, b: int) -> int {
    (a + b) % 3329
}

pub open spec fn spec_sub_q(a: int, b: int) -> int {
    (a - b) % 3329
}

pub open spec fn spec_mul_q(a: int, b: int) -> int {
    (a * b) % 3329
}

/// FIPS 203 §4.2.1 `Compress_d(x) = round((2^d / q) * x) mod 2^d`, rounding half up, with
/// `mp = 2^d`: `floor((2 * mp * x + q) / (2q)) mod mp`.
pub open spec fn spec_compress(mp: int, x: int) -> int {
    ((2 * mp * x + 3329) / 6658) % mp
}

/// FIPS 203 §4.2.1 `Decompress_d(y) = round((q / 2^d) * y)`, rounding half up, with `mp = 2^d`:
/// `floor((2 * q * y + mp) / (2 * mp))`.
pub open spec fn spec_decompress(mp: int, y: int) -> int {
    (2 * 3329 * y + mp) / (2 * mp)
}

/// All 256 coefficients are canonical.
pub open spec fn spec_poly_canon(p: Seq<u16>) -> bool {
    p.len() == 256 && forall|i: int| 0 <= i < 256 ==> #[trigger] p[i] < 3329
}

/// All 256 coefficients are below `bound`.
pub open spec fn spec_poly_lt(p: Seq<u16>, bound: int) -> bool {
    p.len() == 256 && forall|i: int| 0 <= i < 256 ==> #[trigger] p[i] < bound
}

pub open spec fn spec_zero_poly() -> Seq<u16> {
    Seq::new(256, |i: int| 0u16)
}

pub open spec fn spec_poly_add(a: Seq<u16>, b: Seq<u16>) -> Seq<u16> {
    Seq::new(256, |i: int| spec_add_q(a[i] as int, b[i] as int) as u16)
}

pub open spec fn spec_poly_sub(a: Seq<u16>, b: Seq<u16>) -> Seq<u16> {
    Seq::new(256, |i: int| spec_sub_q(a[i] as int, b[i] as int) as u16)
}

pub open spec fn spec_poly_compress(mp: int, p: Seq<u16>) -> Seq<u16> {
    Seq::new(256, |i: int| spec_compress(mp, p[i] as int) as u16)
}

pub open spec fn spec_poly_decompress(mp: int, p: Seq<u16>) -> Seq<u16> {
    Seq::new(256, |i: int| spec_decompress(mp, p[i] as int) as u16)
}

// ---------------------------------------------------------------------------
// Zeroization (observer #2 of 2 allowed by the review)
// ---------------------------------------------------------------------------

/// Opaque DCE barrier with volatile zeroization for a polynomial.
pub use crate::primitives::observe_zeroized_poly;

/// DCE-resistant zeroization of a polynomial.
#[inline]
pub fn zeroize_poly(p: &mut Poly)
    ensures
        forall|k: int| 0 <= k < 256 ==> final(p)@[k] == 0u16,
{
    observe_zeroized_poly(p);
}

// ---------------------------------------------------------------------------
// Barrett reduction
// ---------------------------------------------------------------------------

/// `(x * M) / 2^36 == x / q` for every `0 <= x <= 40_000_000`.
proof fn lemma_barrett_quot(x: int)
    requires
        0 <= x <= 40_000_000,
    ensures
        (x * 20642679) / 0x10_0000_0000 == x / 3329,
{
    let q0 = x / 3329;
    let r0 = x % 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 3329);
    assert(x == 3329 * q0 + r0);
    assert(0 <= r0 < 3329);
    assert(0 <= q0 <= 12015);
    assert(x * 20642679 == q0 * 0x10_0000_0000 + (1655 * q0 + r0 * 20642679)) by (nonlinear_arith)
        requires
            x == 3329 * q0 + r0,
    ;
    assert(0 <= 1655 * q0 + r0 * 20642679 < 0x10_0000_0000) by (nonlinear_arith)
        requires
            0 <= q0 <= 12015,
            0 <= r0 <= 3328,
    ;
    let rem = 1655 * q0 + r0 * 20642679;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        x * 20642679,
        0x10_0000_0000,
        q0,
        rem,
    );
}

/// `x % 3329` with a multiply-and-shift quotient (no division, no branches).
#[inline(always)]
pub fn barrett_reduce(x: u32) -> (r: u32)
    requires
        x <= 40_000_000,
    ensures
        r < 3329,
        r as int == (x as int) % 3329,
{
    let prod: u64 = (x as u64) * 20_642_679u64;
    let qt: u64 = prod >> 36;
    proof {
        lemma_barrett_quot(x as int);
        assert(qt == prod / 0x10_0000_0000u64) by (bit_vector)
            requires
                qt == (prod >> 36u64),
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, 3329);
        assert(qt as int == (x as int) / 3329);
        assert((x as int) == 3329 * (qt as int) + (x as int) % 3329);
        assert((qt as int) <= 12015);
    }
    let r = x - (qt as u32) * 3329;
    r
}

/// `(a + b) mod q` for canonical inputs.
#[inline(always)]
pub fn add_mod_q(a: u32, b: u32) -> (r: u32)
    requires
        a < 3329,
        b < 3329,
    ensures
        r < 3329,
        r as int == spec_add_q(a as int, b as int),
{
    barrett_reduce(a + b)
}

/// `(a - b) mod q` for canonical inputs.
#[inline(always)]
pub fn sub_mod_q(a: u32, b: u32) -> (r: u32)
    requires
        a < 3329,
        b < 3329,
    ensures
        r < 3329,
        r as int == spec_sub_q(a as int, b as int),
{
    proof {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish((a as int) - (b as int), 3329);
    }
    barrett_reduce(a + 3329 - b)
}

/// `(a * b) mod q` for canonical inputs.
#[inline(always)]
pub fn mul_mod_q(a: u32, b: u32) -> (r: u32)
    requires
        a < 3329,
        b < 3329,
    ensures
        r < 3329,
        r as int == spec_mul_q(a as int, b as int),
{
    proof {
        assert((a as int) * (b as int) <= 3328 * 3328) by (nonlinear_arith)
            requires
                0 <= (a as int) <= 3328,
                0 <= (b as int) <= 3328,
        ;
    }
    barrett_reduce(a * b)
}

// ---------------------------------------------------------------------------
// Compress / Decompress
// ---------------------------------------------------------------------------

/// `(2n + 1) / (2q) == n / q`, hence `Compress` can use the odd-modulus form
/// `(mp * x + 1664) / q`.
proof fn lemma_half_round_div(n: int)
    requires
        n >= 0,
    ensures
        (2 * n + 1) / 6658 == n / 3329,
{
    let a = n / 3329;
    let b = n % 3329;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, 3329);
    assert(n == 3329 * a + b);
    assert(0 <= b < 3329);
    assert(2 * n + 1 == a * 6658 + (2 * b + 1)) by (nonlinear_arith)
        requires
            n == 3329 * a + b,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(2 * n + 1, 6658, a, 2 * b + 1);
}

/// Shared core of the `Compress_d` proofs.
proof fn lemma_compress_core(x: int, mp: int)
    requires
        0 <= x < 3329,
        1 <= mp <= 1024,
    ensures
        0 <= mp * x + 1664 <= 40_000_000,
        ((mp * x + 1664) * 20642679) / 0x10_0000_0000 == (mp * x + 1664) / 3329,
        (2 * mp * x + 3329) / 6658 == (mp * x + 1664) / 3329,
{
    assert(mp * x <= 1024 * 3328) by (nonlinear_arith)
        requires
            0 <= x <= 3328,
            1 <= mp <= 1024,
    ;
    assert(mp * x >= 0) by (nonlinear_arith)
        requires
            0 <= x,
            1 <= mp,
    ;
    lemma_half_round_div(mp * x + 1664);
    assert(2 * (mp * x + 1664) + 1 == 2 * mp * x + 3329) by (nonlinear_arith);
    lemma_barrett_quot(mp * x + 1664);
}

/// `Compress_1` (`mp = 2`).
#[inline(always)]
pub fn compress_1(x: u32) -> (r: u32)
    requires
        x < 3329,
    ensures
        r < 2,
        r as int == spec_compress(2, x as int),
{
    let v: u32 = x * 2 + 1664;
    let prod: u64 = (v as u64) * 20_642_679u64;
    let t: u64 = prod >> 36;
    proof {
        lemma_compress_core(x as int, 2);
        assert(t == prod / 0x10_0000_0000u64) by (bit_vector)
            requires
                t == (prod >> 36u64),
        ;
        assert(t <= 12015);
        assert(((t as u32) & 1u32) == (t as u32) % 2u32) by (bit_vector);
    }
    (t as u32) & 1
}

/// `Compress_4` (`mp = 16`).
#[inline(always)]
pub fn compress_4(x: u32) -> (r: u32)
    requires
        x < 3329,
    ensures
        r < 16,
        r as int == spec_compress(16, x as int),
{
    let v: u32 = x * 16 + 1664;
    let prod: u64 = (v as u64) * 20_642_679u64;
    let t: u64 = prod >> 36;
    proof {
        lemma_compress_core(x as int, 16);
        assert(t == prod / 0x10_0000_0000u64) by (bit_vector)
            requires
                t == (prod >> 36u64),
        ;
        assert(t <= 40_000_000);
        assert(((t as u32) & 15u32) == (t as u32) % 16u32) by (bit_vector);
    }
    (t as u32) & 15
}

/// `Compress_10` (`mp = 1024`).
#[inline(always)]
pub fn compress_10(x: u32) -> (r: u32)
    requires
        x < 3329,
    ensures
        r < 1024,
        r as int == spec_compress(1024, x as int),
{
    let v: u32 = x * 1024 + 1664;
    let prod: u64 = (v as u64) * 20_642_679u64;
    let t: u64 = prod >> 36;
    proof {
        lemma_compress_core(x as int, 1024);
        assert(t == prod / 0x10_0000_0000u64) by (bit_vector)
            requires
                t == (prod >> 36u64),
        ;
        assert(t <= 40_000_000);
        assert(((t as u32) & 1023u32) == (t as u32) % 1024u32) by (bit_vector);
    }
    (t as u32) & 1023
}

/// `(2a) / (2b) == a / b`.
proof fn lemma_double_div(a: int, b: int)
    requires
        a >= 0,
        b > 0,
    ensures
        (2 * a) / (2 * b) == a / b,
{
    let k = a / b;
    let r = a % b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
    assert(a == b * k + r);
    assert(0 <= r < b);
    assert(2 * a == (2 * b) * k + 2 * r) by (nonlinear_arith)
        requires
            a == b * k + r,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(2 * a, 2 * b, k, 2 * r);
}

/// `Decompress_1` (`mp = 2`).
#[inline(always)]
pub fn decompress_1(y: u32) -> (r: u32)
    requires
        y < 2,
    ensures
        r < 3329,
        r as int == spec_decompress(2, y as int),
{
    let v: u32 = y * 3329 + 1;
    proof {
        lemma_double_div(3329 * (y as int) + 1, 2);
        assert(2 * 3329 * (y as int) + 2 == 2 * (3329 * (y as int) + 1)) by (nonlinear_arith);
        assert(2 * 2 == 4);
        assert(spec_decompress(2, y as int) == (3329 * (y as int) + 1) / 2);
        assert((v >> 1u32) == v / 2u32) by (bit_vector);
    }
    v >> 1
}

/// `Decompress_4` (`mp = 16`).
#[inline(always)]
pub fn decompress_4(y: u32) -> (r: u32)
    requires
        y < 16,
    ensures
        r < 3329,
        r as int == spec_decompress(16, y as int),
{
    let v: u32 = y * 3329 + 8;
    proof {
        lemma_double_div(3329 * (y as int) + 8, 16);
        assert(2 * 3329 * (y as int) + 16 == 2 * (3329 * (y as int) + 8)) by (nonlinear_arith);
        assert(2 * 16 == 32);
        assert(spec_decompress(16, y as int) == (3329 * (y as int) + 8) / 16);
        assert((v >> 4u32) == v / 16u32) by (bit_vector);
    }
    v >> 4
}

/// `Decompress_10` (`mp = 1024`).
#[inline(always)]
pub fn decompress_10(y: u32) -> (r: u32)
    requires
        y < 1024,
    ensures
        r < 3329,
        r as int == spec_decompress(1024, y as int),
{
    let v: u32 = y * 3329 + 512;
    proof {
        lemma_double_div(3329 * (y as int) + 512, 1024);
        assert(2 * 3329 * (y as int) + 1024 == 2 * (3329 * (y as int) + 512)) by (nonlinear_arith);
        assert(2 * 1024 == 2048);
        assert(spec_decompress(1024, y as int) == (3329 * (y as int) + 512) / 1024);
        assert((v >> 10u32) == v / 1024u32) by (bit_vector);
    }
    v >> 10
}

// ---------------------------------------------------------------------------
// Polynomial helpers
// ---------------------------------------------------------------------------

/// `a <- a + b` coefficient-wise.
#[inline(never)]
pub fn poly_add(a: &mut Poly, b: &Poly)
    requires
        spec_poly_canon(old(a)@),
        spec_poly_canon(b@),
    ensures
        final(a)@ == spec_poly_add(old(a)@, b@),
        spec_poly_canon(final(a)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_canon(b@),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == spec_add_q(old(a)@[k] as int, b@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] a@[k] == old(a)@[k],
            spec_poly_canon(old(a)@),
        decreases 256 - i,
    {
        let r = add_mod_q(a[i] as u32, b[i] as u32);
        a[i] = r as u16;
        i += 1;
    }
    proof {
        assert(a@ =~= spec_poly_add(old(a)@, b@));
        assert forall|k: int| 0 <= k < 256 implies a@[k] < 3329 by {
            assert(spec_add_q(old(a)@[k] as int, b@[k] as int) < 3329);
        }
    }
}

/// `a <- a - b` coefficient-wise.
#[inline(never)]
pub fn poly_sub(a: &mut Poly, b: &Poly)
    requires
        spec_poly_canon(old(a)@),
        spec_poly_canon(b@),
    ensures
        final(a)@ == spec_poly_sub(old(a)@, b@),
        spec_poly_canon(final(a)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_canon(b@),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == spec_sub_q(old(a)@[k] as int, b@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] a@[k] == old(a)@[k],
            spec_poly_canon(old(a)@),
        decreases 256 - i,
    {
        let r = sub_mod_q(a[i] as u32, b[i] as u32);
        a[i] = r as u16;
        i += 1;
    }
    proof {
        assert(a@ =~= spec_poly_sub(old(a)@, b@));
        assert forall|k: int| 0 <= k < 256 implies a@[k] < 3329 by {
            assert(spec_sub_q(old(a)@[k] as int, b@[k] as int) < 3329);
        }
    }
}

/// In-place `Compress_1` of every coefficient.
#[inline(never)]
pub fn poly_compress_1(p: &mut Poly)
    requires
        spec_poly_canon(old(p)@),
    ensures
        final(p)@ == spec_poly_compress(2, old(p)@),
        spec_poly_lt(final(p)@, 2),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_canon(old(p)@),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_compress(2, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = compress_1(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_compress(2, old(p)@));
    }
}

/// In-place `Compress_4` of every coefficient.
#[inline(never)]
pub fn poly_compress_4(p: &mut Poly)
    requires
        spec_poly_canon(old(p)@),
    ensures
        final(p)@ == spec_poly_compress(16, old(p)@),
        spec_poly_lt(final(p)@, 16),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_canon(old(p)@),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_compress(16, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = compress_4(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_compress(16, old(p)@));
    }
}

/// In-place `Compress_10` of every coefficient.
#[inline(never)]
pub fn poly_compress_10(p: &mut Poly)
    requires
        spec_poly_canon(old(p)@),
    ensures
        final(p)@ == spec_poly_compress(1024, old(p)@),
        spec_poly_lt(final(p)@, 1024),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_canon(old(p)@),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_compress(1024, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = compress_10(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_compress(1024, old(p)@));
    }
}

/// In-place `Decompress_1` of every coefficient.
#[inline(never)]
pub fn poly_decompress_1(p: &mut Poly)
    requires
        spec_poly_lt(old(p)@, 2),
    ensures
        final(p)@ == spec_poly_decompress(2, old(p)@),
        spec_poly_canon(final(p)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_lt(old(p)@, 2),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_decompress(2, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = decompress_1(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_decompress(2, old(p)@));
        assert forall|k: int| 0 <= k < 256 implies p@[k] < 3329 by {
            assert(spec_decompress(2, old(p)@[k] as int) < 3329);
        }
    }
}

/// In-place `Decompress_4` of every coefficient.
#[inline(never)]
pub fn poly_decompress_4(p: &mut Poly)
    requires
        spec_poly_lt(old(p)@, 16),
    ensures
        final(p)@ == spec_poly_decompress(16, old(p)@),
        spec_poly_canon(final(p)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_lt(old(p)@, 16),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_decompress(16, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = decompress_4(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_decompress(16, old(p)@));
        assert forall|k: int| 0 <= k < 256 implies p@[k] < 3329 by {
            assert(spec_decompress(16, old(p)@[k] as int) < 3329);
        }
    }
}

/// In-place `Decompress_10` of every coefficient.
#[inline(never)]
pub fn poly_decompress_10(p: &mut Poly)
    requires
        spec_poly_lt(old(p)@, 1024),
    ensures
        final(p)@ == spec_poly_decompress(1024, old(p)@),
        spec_poly_canon(final(p)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            spec_poly_lt(old(p)@, 1024),
            forall|k: int| 0 <= k < i ==> #[trigger] p@[k] == spec_decompress(1024, old(p)@[k] as int) as u16,
            forall|k: int| i <= k < 256 ==> #[trigger] p@[k] == old(p)@[k],
        decreases 256 - i,
    {
        let r = decompress_10(p[i] as u32);
        p[i] = r as u16;
        i += 1;
    }
    proof {
        assert(p@ =~= spec_poly_decompress(1024, old(p)@));
        assert forall|k: int| 0 <= k < 256 implies p@[k] < 3329 by {
            assert(spec_decompress(1024, old(p)@[k] as int) < 3329);
        }
    }
}

} // verus!
