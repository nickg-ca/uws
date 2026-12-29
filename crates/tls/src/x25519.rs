//! Verus-verified RFC 7748 X25519 Diffie-Hellman key exchange over GF(2^255 - 19).
//!
//! Uses an unsigned 5-limb radix-2^51 representation (`Fe51 = [u64; 5]`) with 128-bit
//! wide products, dedicated 15-multiply `fe_sq` and 5-multiply `fe_mul121665`,
//! bias-added unsigned `fe_sub`, a 254-squaring / 11-multiply `2^255 - 21` addition-chain
//! `fe_invert`, canonical `fe_to_bytes` freeze proofs, constant-time Montgomery ladder
//! with opaque compiler value barriers on `fe_cswap`, and DCE-resistant secret zeroization.

use vstd::prelude::*;

use crate::aead::{ct_barrier_u64, zeroize_32};

verus! {

/// Unsigned 5-limb radix-`2^51` field element (`40` bytes).
pub type Fe51 = [u64; 5];

/// Compatibility alias for `Fe51`.
pub type Fe16 = Fe51;

/// 51-bit limb mask `2^51 - 1`.
pub const MASK51: u64 = 0x0007_ffff_ffff_ffffu64;

/// Tight limb upper bound after carry reduction (`2^51 + 8192`).
pub const FE_RED_MAX: u64 = 0x0008_0000_0000_2000u64;

/// Maximum limb upper bound accepted by `fe_mul`, `fe_sq`, `fe_mul121665`, and `fe_to_bytes` (`2^53`).
pub const FE_LIMB_MAX: u64 = 0x0020_0000_0000_0000u64;

/// `2^51`.
pub open spec fn pow51_1() -> int {
    0x0008_0000_0000_0000
}

/// `2^102`.
pub open spec fn pow51_2() -> int {
    0x0040_0000_0000_0000_0000_0000_0000
}

/// `2^153`.
pub open spec fn pow51_3() -> int {
    0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// `2^204`.
pub open spec fn pow51_4() -> int {
    0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// `2^255`.
pub open spec fn pow51_5() -> int {
    0x8000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// Field prime `p = 2^255 - 19`.
pub open spec fn prime_25519() -> int {
    0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffedint
}

pub open spec fn pow64_1() -> int {
    0x1_0000_0000_0000_0000int
}

pub open spec fn pow64_2() -> int {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000int
}

pub open spec fn pow64_3() -> int {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// `2^(8 * i)` for little-endian byte evaluation.
pub open spec fn spec_pow8(i: nat) -> nat
    decreases i,
{
    if i == 0 {
        1
    } else {
        256 * spec_pow8((i - 1) as nat)
    }
}

/// Mathematical integer value `f[0] + 2^51*f[1] + 2^102*f[2] + 2^153*f[3] + 2^204*f[4]`.
pub open spec fn spec_fe_val(f: &Fe51) -> int {
    (f@[0] as int)
        + (f@[1] as int) * pow51_1()
        + (f@[2] as int) * pow51_2()
        + (f@[3] as int) * pow51_3()
        + (f@[4] as int) * pow51_4()
}

/// Little-endian byte prefix value `\sum_{k=0}^{n-1} b[k] * 2^(8 * k)`.
pub open spec fn spec_le_bytes_prefix(b: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        spec_le_bytes_prefix(b, (n - 1) as nat)
            + (b[(n - 1) as int] as nat) * spec_pow8((n - 1) as nat)
    }
}

/// Mathematical natural-number value of a 32-byte little-endian integer.
pub open spec fn spec_le32_val(b: &[u8; 32]) -> nat {
    spec_le_bytes_prefix(b@, 32)
}

/// RFC 7748 §5 `decodeUCoordinate` value (little-endian 32 bytes with bit 255 cleared).
pub open spec fn spec_decode_u_coord(b: &[u8; 32]) -> nat {
    spec_le_bytes_prefix(b@.update(31, b@[31] & 0x7fu8), 32)
}

/// Spec predicate stating every limb of `a` lies in `[0, bound]`.
pub open spec fn fe_bounded(a: &Fe51, bound: u64) -> bool {
    a@[0] <= bound && a@[1] <= bound && a@[2] <= bound && a@[3] <= bound && a@[4] <= bound
}

proof fn lemma_prime_25519_pos()
    ensures
        prime_25519() > 0,
        prime_25519() == pow51_5() - 19,
        pow51_1() == 0x0008_0000_0000_0000,
        pow51_2() == pow51_1() * pow51_1(),
        pow51_3() == pow51_2() * pow51_1(),
        pow51_4() == pow51_3() * pow51_1(),
        pow51_5() == pow51_4() * pow51_1(),
        pow64_2() == pow64_1() * pow64_1(),
        pow64_3() == pow64_2() * pow64_1(),
{
    assert(prime_25519() == pow51_5() - 19) by (compute_only);
    assert(pow51_2() == pow51_1() * pow51_1()) by (compute_only);
    assert(pow51_3() == pow51_2() * pow51_1()) by (compute_only);
    assert(pow51_4() == pow51_3() * pow51_1()) by (compute_only);
    assert(pow51_5() == pow51_4() * pow51_1()) by (compute_only);
    assert(pow64_2() == pow64_1() * pow64_1()) by (compute_only);
    assert(pow64_3() == pow64_2() * pow64_1()) by (compute_only);
}

proof fn lemma_mod_p_congruent(u: int, v: int, k: int)
    requires
        v - u == k * prime_25519(),
    ensures
        u % prime_25519() == v % prime_25519(),
{
}

proof fn lemma_mod_p_small(x: int)
    requires
        0 <= x < prime_25519(),
    ensures
        x % prime_25519() == x,
{
}

proof fn lemma_mul_bound(ix: int, iy: int, bx: int, by_: int)
    requires
        0 <= ix <= bx,
        0 <= iy <= by_,
    ensures
        0 <= ix * iy <= bx * by_,
{
    assert(0 <= ix * iy && ix * iy <= bx * by_) by (nonlinear_arith)
        requires
            0 <= ix <= bx,
            0 <= iy <= by_,
    ;
}

proof fn lemma_add_mul5(a0: int, a1: int, a2: int, a3: int, a4: int, s: int)
    ensures
        (a0 + a1 * pow51_1() + a2 * pow51_2() + a3 * pow51_3() + a4 * pow51_4()) * s
            == (a0 * s)
                + (a1 * s) * pow51_1()
                + (a2 * s) * pow51_2()
                + (a3 * s) * pow51_3()
                + (a4 * s) * pow51_4(),
{
    assert(
        (a0 + a1 * pow51_1() + a2 * pow51_2() + a3 * pow51_3() + a4 * pow51_4()) * s
            == (a0 * s)
                + (a1 * s) * pow51_1()
                + (a2 * s) * pow51_2()
                + (a3 * s) * pow51_3()
                + (a4 * s) * pow51_4()
    ) by (nonlinear_arith);
}

proof fn lemma_mul_fe_scalar(c: int, b0: int, b1: int, b2: int, b3: int, b4: int)
    ensures
        c * (b0 + b1 * pow51_1() + b2 * pow51_2() + b3 * pow51_3() + b4 * pow51_4())
            == (c * b0)
                + (c * b1) * pow51_1()
                + (c * b2) * pow51_2()
                + (c * b3) * pow51_3()
                + (c * b4) * pow51_4(),
{
    assert(
        c * (b0 + b1 * pow51_1() + b2 * pow51_2() + b3 * pow51_3() + b4 * pow51_4())
            == (c * b0)
                + (c * b1) * pow51_1()
                + (c * b2) * pow51_2()
                + (c * b3) * pow51_3()
                + (c * b4) * pow51_4()
    ) by (nonlinear_arith);
}

proof fn lemma_le_bytes_frame(a: Seq<u8>, b: Seq<u8>, n: nat)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_le_bytes_prefix(a, n) == spec_le_bytes_prefix(b, n),
    decreases n,
{
    if n > 0 {
        lemma_le_bytes_frame(a, b, (n - 1) as nat);
    }
}

pub open spec fn spec_u64_word_at(b: Seq<u8>, off: int) -> nat {
    (b[off] as nat)
        + (b[off + 1] as nat) * 0x100
        + (b[off + 2] as nat) * 0x1_0000
        + (b[off + 3] as nat) * 0x100_0000
        + (b[off + 4] as nat) * 0x1_0000_0000
        + (b[off + 5] as nat) * 0x100_0000_0000
        + (b[off + 6] as nat) * 0x1_0000_0000_0000
        + (b[off + 7] as nat) * 0x100_0000_0000_0000
}

proof fn lemma_le_bytes_step_0(b: Seq<u8>)
    requires
        b.len() >= 8,
    ensures
        spec_le_bytes_prefix(b, 8) == spec_u64_word_at(b, 0),
{
    reveal_with_fuel(spec_le_bytes_prefix, 9);
    assert(spec_pow8(0) == 0x1nat) by (compute_only);
    assert(spec_pow8(1) == 0x100nat) by (compute_only);
    assert(spec_pow8(2) == 0x1_0000nat) by (compute_only);
    assert(spec_pow8(3) == 0x100_0000nat) by (compute_only);
    assert(spec_pow8(4) == 0x1_0000_0000nat) by (compute_only);
    assert(spec_pow8(5) == 0x100_0000_0000nat) by (compute_only);
    assert(spec_pow8(6) == 0x1_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(7) == 0x100_0000_0000_0000nat) by (compute_only);

    assert(((1nat - 1) as nat) == 0nat);
    assert(((2nat - 1) as nat) == 1nat);
    assert(((3nat - 1) as nat) == 2nat);
    assert(((4nat - 1) as nat) == 3nat);
    assert(((5nat - 1) as nat) == 4nat);
    assert(((6nat - 1) as nat) == 5nat);
    assert(((7nat - 1) as nat) == 6nat);
    assert(((8nat - 1) as nat) == 7nat);

    assert(spec_le_bytes_prefix(b, 0) == 0);
    assert(spec_le_bytes_prefix(b, 1) == (b[0] as nat) * 0x1nat);
    assert(spec_le_bytes_prefix(b, 2) == spec_le_bytes_prefix(b, 1) + (b[1] as nat) * 0x100nat);
    assert(spec_le_bytes_prefix(b, 3) == spec_le_bytes_prefix(b, 2) + (b[2] as nat) * 0x1_0000nat);
    assert(spec_le_bytes_prefix(b, 4) == spec_le_bytes_prefix(b, 3) + (b[3] as nat) * 0x100_0000nat);
    assert(spec_le_bytes_prefix(b, 5) == spec_le_bytes_prefix(b, 4) + (b[4] as nat) * 0x1_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 6) == spec_le_bytes_prefix(b, 5) + (b[5] as nat) * 0x100_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 7) == spec_le_bytes_prefix(b, 6) + (b[6] as nat) * 0x1_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 8) == spec_le_bytes_prefix(b, 7) + (b[7] as nat) * 0x100_0000_0000_0000nat);
}

proof fn lemma_le_bytes_step_8(b: Seq<u8>)
    requires
        b.len() >= 16,
    ensures
        (spec_le_bytes_prefix(b, 16) as int)
            == (spec_le_bytes_prefix(b, 8) as int) + (spec_u64_word_at(b, 8) as int) * pow64_1(),
{
    reveal_with_fuel(spec_le_bytes_prefix, 9);
    assert(spec_pow8(8) == 0x1_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(9) == 0x100_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(10) == 0x1_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(11) == 0x100_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(12) == 0x1_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(13) == 0x100_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(14) == 0x1_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(15) == 0x100_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);

    assert(((9nat - 1) as nat) == 8nat);
    assert(((10nat - 1) as nat) == 9nat);
    assert(((11nat - 1) as nat) == 10nat);
    assert(((12nat - 1) as nat) == 11nat);
    assert(((13nat - 1) as nat) == 12nat);
    assert(((14nat - 1) as nat) == 13nat);
    assert(((15nat - 1) as nat) == 14nat);
    assert(((16nat - 1) as nat) == 15nat);

    let p8 = spec_le_bytes_prefix(b, 8);
    assert(spec_le_bytes_prefix(b, 9) == p8 + (b[8] as nat) * 0x1_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 10) == spec_le_bytes_prefix(b, 9) + (b[9] as nat) * 0x100_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 11) == spec_le_bytes_prefix(b, 10) + (b[10] as nat) * 0x1_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 12) == spec_le_bytes_prefix(b, 11) + (b[11] as nat) * 0x100_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 13) == spec_le_bytes_prefix(b, 12) + (b[12] as nat) * 0x1_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 14) == spec_le_bytes_prefix(b, 13) + (b[13] as nat) * 0x100_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 15) == spec_le_bytes_prefix(b, 14) + (b[14] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 16) == spec_le_bytes_prefix(b, 15) + (b[15] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000nat);
}

proof fn lemma_le_bytes_step_16(b: Seq<u8>)
    requires
        b.len() >= 24,
    ensures
        (spec_le_bytes_prefix(b, 24) as int)
            == (spec_le_bytes_prefix(b, 16) as int) + (spec_u64_word_at(b, 16) as int) * pow64_2(),
{
    reveal_with_fuel(spec_le_bytes_prefix, 9);
    assert(spec_pow8(16) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(17) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(18) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(19) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(20) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(21) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(22) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(23) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);

    assert(((17nat - 1) as nat) == 16nat);
    assert(((18nat - 1) as nat) == 17nat);
    assert(((19nat - 1) as nat) == 18nat);
    assert(((20nat - 1) as nat) == 19nat);
    assert(((21nat - 1) as nat) == 20nat);
    assert(((22nat - 1) as nat) == 21nat);
    assert(((23nat - 1) as nat) == 22nat);
    assert(((24nat - 1) as nat) == 23nat);

    let p16 = spec_le_bytes_prefix(b, 16);
    assert(spec_le_bytes_prefix(b, 17) == p16 + (b[16] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 18) == spec_le_bytes_prefix(b, 17) + (b[17] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 19) == spec_le_bytes_prefix(b, 18) + (b[18] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 20) == spec_le_bytes_prefix(b, 19) + (b[19] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 21) == spec_le_bytes_prefix(b, 20) + (b[20] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 22) == spec_le_bytes_prefix(b, 21) + (b[21] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 23) == spec_le_bytes_prefix(b, 22) + (b[22] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 24) == spec_le_bytes_prefix(b, 23) + (b[23] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
}

proof fn lemma_le_bytes_step_24(b: Seq<u8>)
    requires
        b.len() >= 32,
    ensures
        (spec_le_bytes_prefix(b, 32) as int)
            == (spec_le_bytes_prefix(b, 24) as int) + (spec_u64_word_at(b, 24) as int) * pow64_3(),
{
    reveal_with_fuel(spec_le_bytes_prefix, 9);
    assert(spec_pow8(24) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(25) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(26) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(27) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(28) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(29) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(30) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(spec_pow8(31) == 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);

    assert(((25nat - 1) as nat) == 24nat);
    assert(((26nat - 1) as nat) == 25nat);
    assert(((27nat - 1) as nat) == 26nat);
    assert(((28nat - 1) as nat) == 27nat);
    assert(((29nat - 1) as nat) == 28nat);
    assert(((30nat - 1) as nat) == 29nat);
    assert(((31nat - 1) as nat) == 30nat);
    assert(((32nat - 1) as nat) == 31nat);

    let p24 = spec_le_bytes_prefix(b, 24);
    assert(spec_le_bytes_prefix(b, 25) == p24 + (b[24] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 26) == spec_le_bytes_prefix(b, 25) + (b[25] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 27) == spec_le_bytes_prefix(b, 26) + (b[26] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 28) == spec_le_bytes_prefix(b, 27) + (b[27] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 29) == spec_le_bytes_prefix(b, 28) + (b[28] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 30) == spec_le_bytes_prefix(b, 29) + (b[29] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 31) == spec_le_bytes_prefix(b, 30) + (b[30] as nat) * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
    assert(spec_le_bytes_prefix(b, 32) == spec_le_bytes_prefix(b, 31) + (b[31] as nat) * 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat);
}

proof fn lemma_le32_eq_u64x4(b: Seq<u8>)
    requires
        b.len() >= 32,
    ensures
        (spec_le_bytes_prefix(b, 32) as int)
            == (spec_u64_word_at(b, 0) as int)
                + (spec_u64_word_at(b, 8) as int) * pow64_1()
                + (spec_u64_word_at(b, 16) as int) * pow64_2()
                + (spec_u64_word_at(b, 24) as int) * pow64_3(),
{
    lemma_le_bytes_step_0(b);
    lemma_le_bytes_step_8(b);
    lemma_le_bytes_step_16(b);
    lemma_le_bytes_step_24(b);
}

#[inline(always)]
fn read_u64_le_32(b: &[u8; 32], off: usize) -> (v: u64)
    requires
        off + 8 <= 32,
    ensures
        (v as nat) == spec_u64_word_at(b@, off as int),
        (v >> 56u64) == (b@[(off + 7) as int] as u64),
{
    let b0 = b[off];
    let b1 = b[off + 1];
    let b2 = b[off + 2];
    let b3 = b[off + 3];
    let b4 = b[off + 4];
    let b5 = b[off + 5];
    let b6 = b[off + 6];
    let b7 = b[off + 7];
    let v: u64 = (b0 as u64)
        | ((b1 as u64) << 8)
        | ((b2 as u64) << 16)
        | ((b3 as u64) << 24)
        | ((b4 as u64) << 32)
        | ((b5 as u64) << 40)
        | ((b6 as u64) << 48)
        | ((b7 as u64) << 56);
    assert(
        (v >> 56u64) == (b7 as u64)
        && (v as u128)
            == add(
                add(
                    add(b0 as u128, mul(b1 as u128, 0x100u128)),
                    add(mul(b2 as u128, 0x1_0000u128), mul(b3 as u128, 0x100_0000u128)),
                ),
                add(
                    add(mul(b4 as u128, 0x1_0000_0000u128), mul(b5 as u128, 0x100_0000_0000u128)),
                    add(mul(b6 as u128, 0x1_0000_0000_0000u128), mul(b7 as u128, 0x100_0000_0000_0000u128)),
                ),
            )
    ) by (bit_vector)
        requires
            v == ((b0 as u64)
                | ((b1 as u64) << 8u64)
                | ((b2 as u64) << 16u64)
                | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64)
                | ((b6 as u64) << 48u64)
                | ((b7 as u64) << 56u64)),
    ;
    v
}

#[inline(always)]
fn write_u64_le_32(b: &mut [u8; 32], off: usize, v: u64)
    requires
        off + 8 <= 32,
    ensures
        spec_u64_word_at(final(b)@, off as int) == (v as nat),
        forall|k: int|
            0 <= k < 32 && (k < off || k >= off + 8) ==> final(b)@[k] == old(b)@[k],
{
    let b0: u8 = (v & 0xff) as u8;
    let b1: u8 = ((v >> 8) & 0xff) as u8;
    let b2: u8 = ((v >> 16) & 0xff) as u8;
    let b3: u8 = ((v >> 24) & 0xff) as u8;
    let b4: u8 = ((v >> 32) & 0xff) as u8;
    let b5: u8 = ((v >> 40) & 0xff) as u8;
    let b6: u8 = ((v >> 48) & 0xff) as u8;
    let b7: u8 = ((v >> 56) & 0xff) as u8;
    assert(
        add(
            add(
                add(b0 as u128, mul(b1 as u128, 0x100u128)),
                add(mul(b2 as u128, 0x1_0000u128), mul(b3 as u128, 0x100_0000u128)),
            ),
            add(
                add(mul(b4 as u128, 0x1_0000_0000u128), mul(b5 as u128, 0x100_0000_0000u128)),
                add(mul(b6 as u128, 0x1_0000_0000_0000u128), mul(b7 as u128, 0x100_0000_0000_0000u128)),
            ),
        ) == (v as u128)
    ) by (bit_vector)
        requires
            b0 == ((v & 0xffu64) as u8),
            b1 == (((v >> 8u64) & 0xffu64) as u8),
            b2 == (((v >> 16u64) & 0xffu64) as u8),
            b3 == (((v >> 24u64) & 0xffu64) as u8),
            b4 == (((v >> 32u64) & 0xffu64) as u8),
            b5 == (((v >> 40u64) & 0xffu64) as u8),
            b6 == (((v >> 48u64) & 0xffu64) as u8),
            b7 == (((v >> 56u64) & 0xffu64) as u8),
    ;
    b[off] = b0;
    b[off + 1] = b1;
    b[off + 2] = b2;
    b[off + 3] = b3;
    b[off + 4] = b4;
    b[off + 5] = b5;
    b[off + 6] = b6;
    b[off + 7] = b7;
}

pub use crate::primitives::observe_zeroized_fe51;

/// DCE-resistant constant-time zeroization of a 5-limb field element.
#[inline]
pub fn zeroize_fe51(buf: &mut Fe51)
    ensures
        spec_fe_val(final(buf)) == 0,
        forall|k: int| 0 <= k < 5 ==> final(buf)@[k] == 0u64,
{
    observe_zeroized_fe51(buf);
}

/// Compatibility wrapper for `zeroize_fe51`.
#[inline]
pub fn zeroize_fe16(buf: &mut Fe51)
    ensures
        spec_fe_val(final(buf)) == 0,
        forall|k: int| 0 <= k < 5 ==> final(buf)@[k] == 0u64,
{
    zeroize_fe51(buf);
}

#[inline(always)]
pub fn fe_zero() -> (r: Fe51)
    ensures
        fe_bounded(&r, FE_RED_MAX),
        spec_fe_val(&r) == 0,
{
    [0u64; 5]
}

#[inline(always)]
pub fn fe_one() -> (r: Fe51)
    ensures
        fe_bounded(&r, FE_RED_MAX),
        spec_fe_val(&r) == 1,
{
    [1u64, 0u64, 0u64, 0u64, 0u64]
}

proof fn lemma_unpack_s0(w0: u64)
    ensures
        (w0 & MASK51) <= MASK51,
        (w0 >> 51u64) <= 0x1fffu64,
        (w0 as int) == ((w0 & MASK51) as int) + ((w0 >> 51u64) as int) * pow51_1(),
{
    let f0: u64 = w0 & 0x0007_ffff_ffff_ffffu64;
    let w0_hi: u64 = w0 >> 51u64;
    assert(
        f0 <= 0x0007_ffff_ffff_ffffu64
        && w0_hi <= 0x1fffu64
        && w0 == add(f0, mul(w0_hi, 0x0008_0000_0000_0000u64))
    ) by (bit_vector)
        requires
            f0 == (w0 & 0x0007_ffff_ffff_ffffu64),
            w0_hi == (w0 >> 51u64),
    ;
}

proof fn lemma_unpack_s1(w0: u64, w1: u64)
    ensures
        (((w0 >> 51u64) | (w1 << 13u64)) & MASK51) <= MASK51,
        (w1 >> 38u64) <= 0x03ff_ffffu64,
        (((w0 >> 51u64) | (w1 << 13u64)) & MASK51) as int
            == ((w0 >> 51u64) as int) + ((w1 & 0x0000_003f_ffff_ffffu64) as int) * 0x2000,
        (w1 as int)
            == ((w1 & 0x0000_003f_ffff_ffffu64) as int)
                + ((w1 >> 38u64) as int) * 0x0000_0040_0000_0000,
{
    let w0_hi: u64 = w0 >> 51u64;
    let f1: u64 = ((w0 >> 51u64) | (w1 << 13u64)) & 0x0007_ffff_ffff_ffffu64;
    let w1_lo: u64 = w1 & 0x0000_003f_ffff_ffffu64;
    let w1_hi: u64 = w1 >> 38u64;
    assert(
        f1 <= 0x0007_ffff_ffff_ffffu64
        && w0_hi <= 0x1fffu64
        && w1_lo <= 0x0000_003f_ffff_ffffu64
        && w1_hi <= 0x03ff_ffffu64
        && f1 == add(w0_hi, mul(w1_lo, 0x2000u64))
        && w1 == add(w1_lo, mul(w1_hi, 0x0000_0040_0000_0000u64))
    ) by (bit_vector)
        requires
            w0_hi == (w0 >> 51u64),
            f1 == (((w0 >> 51u64) | (w1 << 13u64)) & 0x0007_ffff_ffff_ffffu64),
            w1_lo == (w1 & 0x0000_003f_ffff_ffffu64),
            w1_hi == (w1 >> 38u64),
    ;
}

proof fn lemma_unpack_s2(w1: u64, w2: u64)
    ensures
        (((w1 >> 38u64) | (w2 << 26u64)) & MASK51) <= MASK51,
        (w2 >> 25u64) <= 0x007f_ffff_ffffu64,
        (((w1 >> 38u64) | (w2 << 26u64)) & MASK51) as int
            == ((w1 >> 38u64) as int) + ((w2 & 0x0000_0000_01ff_ffffu64) as int) * 0x0400_0000,
        (w2 as int)
            == ((w2 & 0x0000_0000_01ff_ffffu64) as int)
                + ((w2 >> 25u64) as int) * 0x0200_0000,
{
    let w1_hi: u64 = w1 >> 38u64;
    let f2: u64 = ((w1 >> 38u64) | (w2 << 26u64)) & 0x0007_ffff_ffff_ffffu64;
    let w2_lo: u64 = w2 & 0x0000_0000_01ff_ffffu64;
    let w2_hi: u64 = w2 >> 25u64;
    assert(
        f2 <= 0x0007_ffff_ffff_ffffu64
        && w1_hi <= 0x03ff_ffffu64
        && w2_lo <= 0x01ff_ffffu64
        && w2_hi <= 0x007f_ffff_ffffu64
        && f2 == add(w1_hi, mul(w2_lo, 0x0400_0000u64))
        && w2 == add(w2_lo, mul(w2_hi, 0x0200_0000u64))
    ) by (bit_vector)
        requires
            w1_hi == (w1 >> 38u64),
            f2 == (((w1 >> 38u64) | (w2 << 26u64)) & 0x0007_ffff_ffff_ffffu64),
            w2_lo == (w2 & 0x0000_0000_01ff_ffffu64),
            w2_hi == (w2 >> 25u64),
    ;
}

proof fn lemma_unpack_s3(w2: u64, w3: u64)
    requires
        w3 <= 0x7fff_ffff_ffff_ffffu64,
    ensures
        (((w2 >> 25u64) | (w3 << 39u64)) & MASK51) <= MASK51,
        (w3 >> 12u64) <= MASK51,
        (((w2 >> 25u64) | (w3 << 39u64)) & MASK51) as int
            == ((w2 >> 25u64) as int) + ((w3 & 0x0000_0000_0000_0fffu64) as int) * 0x0000_0080_0000_0000,
        (w3 as int)
            == ((w3 & 0x0000_0000_0000_0fffu64) as int) + ((w3 >> 12u64) as int) * 0x1000,
{
    let w2_hi: u64 = w2 >> 25u64;
    let f3: u64 = ((w2 >> 25u64) | (w3 << 39u64)) & 0x0007_ffff_ffff_ffffu64;
    let f4: u64 = w3 >> 12u64;
    let w3_lo: u64 = w3 & 0x0000_0000_0000_0fffu64;
    assert(
        f3 <= 0x0007_ffff_ffff_ffffu64
        && f4 <= 0x0007_ffff_ffff_ffffu64
        && w2_hi <= 0x007f_ffff_ffffu64
        && w3_lo <= 0x0fffu64
        && f3 == add(w2_hi, mul(w3_lo, 0x0000_0080_0000_0000u64))
        && w3 == add(w3_lo, mul(f4, 0x1000u64))
    ) by (bit_vector)
        requires
            w3 <= 0x7fff_ffff_ffff_ffffu64,
            w2_hi == (w2 >> 25u64),
            f3 == (((w2 >> 25u64) | (w3 << 39u64)) & 0x0007_ffff_ffff_ffffu64),
            f4 == (w3 >> 12u64),
            w3_lo == (w3 & 0x0000_0000_0000_0fffu64),
    ;
}

proof fn lemma_mask_u255_word3(w3_raw: u64, b31: u8)
    requires
        (w3_raw >> 56u64) == (b31 as u64),
    ensures
        (w3_raw & 0x7fff_ffff_ffff_ffffu64) <= 0x7fff_ffff_ffff_ffffu64,
        (b31 as int) == ((b31 & 0x7fu8) as int) + ((b31 & 0x80u8) as int),
        (w3_raw as int)
            == ((w3_raw & 0x7fff_ffff_ffff_ffffu64) as int)
                + ((b31 & 0x80u8) as int) * 0x0100_0000_0000_0000,
        b31 < 128u8 ==> (b31 & 0x7fu8) == b31 && (b31 & 0x80u8) == 0u8,
{
    let w3: u64 = w3_raw & 0x7fff_ffff_ffff_ffffu64;
    let b31c: u8 = b31 & 0x7fu8;
    let hi_bit: u8 = b31 & 0x80u8;
    assert(
        b31c <= 0x7fu8
        && hi_bit <= 0x80u8
        && w3 <= 0x7fff_ffff_ffff_ffffu64
        && add(b31c, hi_bit) == b31
        && (b31 < 128u8 ==> b31c == b31 && hi_bit == 0u8)
        && add(w3, mul(hi_bit as u64, 0x0100_0000_0000_0000u64)) == w3_raw
    ) by (bit_vector)
        requires
            b31c == (b31 & 0x7fu8),
            hi_bit == (b31 & 0x80u8),
            w3 == (w3_raw & 0x7fff_ffff_ffff_ffffu64),
            (w3_raw >> 56u64) == (b31 as u64),
    ;
}

#[inline(always)]
fn unpack_u255_words(w0: u64, w1: u64, w2: u64, w3: u64) -> (out: Fe51)
    requires
        w3 <= 0x7fff_ffff_ffff_ffffu64,
    ensures
        fe_bounded(&out, MASK51),
        spec_fe_val(&out)
            == (w0 as int)
                + (w1 as int) * pow64_1()
                + (w2 as int) * pow64_2()
                + (w3 as int) * pow64_3(),
{
    let f0: u64 = w0 & MASK51;
    let f1: u64 = ((w0 >> 51) | (w1 << 13)) & MASK51;
    let f2: u64 = ((w1 >> 38) | (w2 << 26)) & MASK51;
    let f3: u64 = ((w2 >> 25) | (w3 << 39)) & MASK51;
    let f4: u64 = w3 >> 12;
    let out = [f0, f1, f2, f3, f4];
    proof {
        lemma_unpack_s0(w0);
        lemma_unpack_s1(w0, w1);
        lemma_unpack_s2(w1, w2);
        lemma_unpack_s3(w2, w3);
    }
    out
}

/// Decode a 32-byte little-endian Curve25519 u-coordinate (clearing bit 255) into 5 x 51-bit limbs.
#[inline]
pub fn fe_from_bytes(b: &[u8; 32]) -> (out: Fe51)
    ensures
        fe_bounded(&out, MASK51),
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) == (spec_decode_u_coord(b) as int),
        b@[31] < 128u8 ==> spec_fe_val(&out) == (spec_le32_val(b) as int),
{
    let w0: u64 = read_u64_le_32(b, 0);
    let w1: u64 = read_u64_le_32(b, 8);
    let w2: u64 = read_u64_le_32(b, 16);
    let w3_raw: u64 = read_u64_le_32(b, 24);
    let w3: u64 = w3_raw & 0x7fff_ffff_ffff_ffffu64;
    proof {
        lemma_mask_u255_word3(w3_raw, b@[31]);
    }
    let out = unpack_u255_words(w0, w1, w2, w3);
    proof {
        let bc = b@.update(31, b@[31] & 0x7fu8);
        lemma_le32_eq_u64x4(bc);
        assert(spec_u64_word_at(bc, 0) == w0 as nat);
        assert(spec_u64_word_at(bc, 8) == w1 as nat);
        assert(spec_u64_word_at(bc, 16) == w2 as nat);

        let w24_orig = spec_u64_word_at(b@, 24);
        let w24_bc = spec_u64_word_at(bc, 24);
        assert(w24_orig == (w3_raw as nat));
        assert((w24_orig as int) == (w24_bc as int) + ((b@[31] & 0x80u8) as int) * 0x0100_0000_0000_0000);
        assert(w24_bc == w3 as nat);

        if b@[31] < 128u8 {
            assert(bc =~= b@);
        }
    }
    out
}

/// Split a `u128` `< 2^114` into `(lo_51, hi)` with zero divisions (`shr 51` + `and MASK51`).
#[inline(always)]
fn split51_u128(t: u128) -> (res: (u64, u64))
    requires
        t < 0x0008_0000_0000_0000_0000_0000_0000_0000u128, // < 2^115
    ensures
        res.0 <= MASK51,
        (t < 0x0000_4000_0000_0000_0000_0000_0000_0000u128) ==> res.1 < 0x0800_0000_0000_0000u64,
        (t as int) == (res.0 as int) + (res.1 as int) * pow51_1(),
{
    let lo: u64 = (t as u64) & MASK51;
    let hi: u64 = (t >> 51) as u64;
    assert(
        lo <= 0x0007_ffff_ffff_ffffu64
        && (t < 0x0000_4000_0000_0000_0000_0000_0000_0000u128 ==> hi < 0x0800_0000_0000_0000u64)
        && t == add(lo as u128, (hi as u128) << 51u128)
        && ((hi as u128) << 51u128) == mul(hi as u128, 0x0008_0000_0000_0000u128)
    ) by (bit_vector)
        requires
            t < 0x0008_0000_0000_0000_0000_0000_0000_0000u128,
            lo == ((t as u64) & 0x0007_ffff_ffff_ffffu64),
            hi == ((t >> 51u128) as u64),
    ;
    (lo, hi)
}

/// Split a `u64` into `(lo_51, hi)` (`shr 51` + `and MASK51`).
#[inline(always)]
fn split51_u64(v: u64) -> (res: (u64, u64))
    ensures
        res.0 <= MASK51,
        res.1 <= 0x1fffu64,
        (v <= 0x0020_0000_0000_2000u64) ==> res.1 <= 4u64,
        (v <= 0x0008_0000_0000_00ffu64) ==> res.1 <= 1u64,
        (v as int) == (res.0 as int) + (res.1 as int) * pow51_1(),
{
    let lo: u64 = v & MASK51;
    let hi: u64 = v >> 51;
    assert(
        lo <= 0x0007_ffff_ffff_ffffu64
        && hi <= 0x1fffu64
        && (v <= 0x0020_0000_0000_2000u64 ==> hi <= 4u64)
        && (v <= 0x0008_0000_0000_00ffu64 ==> hi <= 1u64)
        && v == add(lo, hi << 51u64)
        && (hi << 51u64) == mul(hi, 0x0008_0000_0000_0000u64)
    ) by (bit_vector)
        requires
            lo == (v & 0x0007_ffff_ffff_ffffu64),
            hi == (v >> 51u64),
    ;
    (lo, hi)
}

/// Shared single-pass radix-`2^51` carry propagation for `fe_mul`, `fe_sq`, and `fe_mul121665`.
#[inline(always)]
fn reduce51_u128(t0: u128, t1: u128, t2: u128, t3: u128, t4: u128) -> (out: Fe51)
    requires
        t0 < 0x0004_0000_0000_0000_0000_0000_0000_0000u128, // < 2^114
        t1 < 0x0004_0000_0000_0000_0000_0000_0000_0000u128,
        t2 < 0x0004_0000_0000_0000_0000_0000_0000_0000u128,
        t3 < 0x0004_0000_0000_0000_0000_0000_0000_0000u128,
        t4 < 0x0000_2000_0000_0000_0000_0000_0000_0000u128, // < 2^109
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519()
            == ((t0 as int)
                + (t1 as int) * pow51_1()
                + (t2 as int) * pow51_2()
                + (t3 as int) * pow51_3()
                + (t4 as int) * pow51_4()) % prime_25519(),
{
    let (r0, c0) = split51_u128(t0);
    let t1c: u128 = t1 + (c0 as u128);
    let (r1, c1) = split51_u128(t1c);
    let t2c: u128 = t2 + (c1 as u128);
    let (r2, c2) = split51_u128(t2c);
    let t3c: u128 = t3 + (c2 as u128);
    let (r3, c3) = split51_u128(t3c);
    let t4c: u128 = t4 + (c3 as u128);
    let (r4, c4) = split51_u128(t4c);

    let r0_2: u64 = r0 + c4 * 19;
    let (out0, c0b) = split51_u64(r0_2);
    let out1: u64 = r1 + c0b;
    let out = [out0, out1, r2, r3, r4];

    proof {
        let raw = (t0 as int)
            + (t1 as int) * pow51_1()
            + (t2 as int) * pow51_2()
            + (t3 as int) * pow51_3()
            + (t4 as int) * pow51_4();
        let v_out = spec_fe_val(&out);
        assert(v_out - raw == (-(c4 as int)) * prime_25519());
        lemma_mod_p_congruent(raw, v_out, -(c4 as int));
    }
    out
}

#[inline(always)]
fn mul64_wide(x: u64, y: u64) -> (p: u128)
    requires
        x <= 0x0040_0000_0000_0000u64, // <= 2^54
        y <= 0x0800_0000_0000_0000u64, // <= 2^59
    ensures
        (p as int) == (x as int) * (y as int),
        p <= 0x0020_0000_0000_0000_0000_0000_0000_0000u128, // <= 2^113
        (x <= FE_LIMB_MAX && y <= FE_LIMB_MAX)
            ==> p <= 0x0000_0400_0000_0000_0000_0000_0000_0000u128, // <= 2^106
        (x <= 0x0040_0000_0000_0000u64 && y <= FE_LIMB_MAX)
            ==> p <= 0x0000_0800_0000_0000_0000_0000_0000_0000u128, // <= 2^107
{
    proof {
        lemma_mul_bound(x as int, y as int, 0x0040_0000_0000_0000, 0x0800_0000_0000_0000);
        if x <= FE_LIMB_MAX && y <= FE_LIMB_MAX {
            lemma_mul_bound(x as int, y as int, 0x0020_0000_0000_0000, 0x0020_0000_0000_0000);
        }
        if x <= 0x0040_0000_0000_0000u64 && y <= FE_LIMB_MAX {
            lemma_mul_bound(x as int, y as int, 0x0040_0000_0000_0000, 0x0020_0000_0000_0000);
        }
    }
    (x as u128) * (y as u128)
}

#[inline(always)]
fn mul64_19(x: u64, y19: u64, Ghost(orig_y): Ghost<u64>) -> (p: u128)
    requires
        x <= FE_LIMB_MAX,
        orig_y <= FE_LIMB_MAX,
        y19 == orig_y * 19,
    ensures
        (p as int) == 19 * ((x as int) * (orig_y as int)),
        p <= 0x0000_5000_0000_0000_0000_0000_0000_0000u128, // < 20 * 2^106 < 2^111
{
    proof {
        lemma_mul_bound(x as int, orig_y as int, 0x0020_0000_0000_0000, 0x0020_0000_0000_0000);
        assert((y19 as int) == 19 * (orig_y as int));
        assert((x as int) * (y19 as int) == 19 * ((x as int) * (orig_y as int)))
            by (nonlinear_arith)
            requires
                (y19 as int) == 19 * (orig_y as int),
        ;
    }
    (x as u128) * (y19 as u128)
}

/// Unrolled 5-limb addition (no carry propagation needed).
#[inline(always)]
pub fn fe_add(a: &Fe51, b: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, 0x0010_0000_0000_0000u64),
        fe_bounded(b, 0x0010_0000_0000_0000u64),
    ensures
        fe_bounded(&out, FE_LIMB_MAX),
        spec_fe_val(&out) == spec_fe_val(a) + spec_fe_val(b),
{
    [
        a[0] + b[0],
        a[1] + b[1],
        a[2] + b[2],
        a[3] + b[3],
        a[4] + b[4],
    ]
}

/// Unsigned bias-added 5-limb subtraction: adds `2 * p` so every limb stays positive `u64`.
#[inline(always)]
pub fn fe_sub(a: &Fe51, b: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, 0x000f_0000_0000_0000u64),
        fe_bounded(b, 0x000f_0000_0000_0000u64),
    ensures
        fe_bounded(&out, FE_LIMB_MAX),
        spec_fe_val(&out) - (spec_fe_val(a) - spec_fe_val(b)) == 2 * prime_25519(),
        (spec_fe_val(&out) - (spec_fe_val(a) - spec_fe_val(b))) % prime_25519() == 0,
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) - spec_fe_val(b)) % prime_25519(),
{
    let out = [
        (a[0] + 0x000f_ffff_ffff_ffdau64) - b[0],
        (a[1] + 0x000f_ffff_ffff_fffeu64) - b[1],
        (a[2] + 0x000f_ffff_ffff_fffeu64) - b[2],
        (a[3] + 0x000f_ffff_ffff_fffeu64) - b[3],
        (a[4] + 0x000f_ffff_ffff_fffeu64) - b[4],
    ];
    proof {
        let v_out = spec_fe_val(&out);
        let v_a = spec_fe_val(a);
        let v_b = spec_fe_val(b);
        assert(v_out - (v_a - v_b) == 2 * prime_25519());
        lemma_mod_p_congruent(v_a - v_b, v_out, 2);
    }
    out
}

#[verifier::rlimit(30)]
proof fn lemma_fe_mul_poly(
    ia0: int,
    ia1: int,
    ia2: int,
    ia3: int,
    ia4: int,
    ib0: int,
    ib1: int,
    ib2: int,
    ib3: int,
    ib4: int,
)
    ensures
        ({
            let va = ia0
                + ia1 * pow51_1()
                + ia2 * pow51_2()
                + ia3 * pow51_3()
                + ia4 * pow51_4();
            let vb = ib0
                + ib1 * pow51_1()
                + ib2 * pow51_2()
                + ib3 * pow51_3()
                + ib4 * pow51_4();
            let t0 = ia0 * ib0
                + 19 * (ia1 * ib4)
                + 19 * (ia2 * ib3)
                + 19 * (ia3 * ib2)
                + 19 * (ia4 * ib1);
            let t1 = ia0 * ib1
                + ia1 * ib0
                + 19 * (ia2 * ib4)
                + 19 * (ia3 * ib3)
                + 19 * (ia4 * ib2);
            let t2 = ia0 * ib2
                + ia1 * ib1
                + ia2 * ib0
                + 19 * (ia3 * ib4)
                + 19 * (ia4 * ib3);
            let t3 = ia0 * ib3
                + ia1 * ib2
                + ia2 * ib1
                + ia3 * ib0
                + 19 * (ia4 * ib4);
            let t4 = ia0 * ib4
                + ia1 * ib3
                + ia2 * ib2
                + ia3 * ib1
                + ia4 * ib0;
            let raw = t0
                + t1 * pow51_1()
                + t2 * pow51_2()
                + t3 * pow51_3()
                + t4 * pow51_4();
            raw % prime_25519() == (va * vb) % prime_25519()
        }),
{
    let va = ia0
        + ia1 * pow51_1()
        + ia2 * pow51_2()
        + ia3 * pow51_3()
        + ia4 * pow51_4();
    let vb = ib0
        + ib1 * pow51_1()
        + ib2 * pow51_2()
        + ib3 * pow51_3()
        + ib4 * pow51_4();
    lemma_add_mul5(ia0, ia1, ia2, ia3, ia4, vb);
    lemma_mul_fe_scalar(ia0, ib0, ib1, ib2, ib3, ib4);
    lemma_mul_fe_scalar(ia1, ib0, ib1, ib2, ib3, ib4);
    lemma_mul_fe_scalar(ia2, ib0, ib1, ib2, ib3, ib4);
    lemma_mul_fe_scalar(ia3, ib0, ib1, ib2, ib3, ib4);
    lemma_mul_fe_scalar(ia4, ib0, ib1, ib2, ib3, ib4);

    let t0 = ia0 * ib0
        + 19 * (ia1 * ib4)
        + 19 * (ia2 * ib3)
        + 19 * (ia3 * ib2)
        + 19 * (ia4 * ib1);
    let t1 = ia0 * ib1
        + ia1 * ib0
        + 19 * (ia2 * ib4)
        + 19 * (ia3 * ib3)
        + 19 * (ia4 * ib2);
    let t2 = ia0 * ib2
        + ia1 * ib1
        + ia2 * ib0
        + 19 * (ia3 * ib4)
        + 19 * (ia4 * ib3);
    let t3 = ia0 * ib3
        + ia1 * ib2
        + ia2 * ib1
        + ia3 * ib0
        + 19 * (ia4 * ib4);
    let t4 = ia0 * ib4
        + ia1 * ib3
        + ia2 * ib2
        + ia3 * ib1
        + ia4 * ib0;
    let raw = t0
        + t1 * pow51_1()
        + t2 * pow51_2()
        + t3 * pow51_3()
        + t4 * pow51_4();
    let h = (ia1 * ib4 + ia2 * ib3 + ia3 * ib2 + ia4 * ib1)
        + (ia2 * ib4 + ia3 * ib3 + ia4 * ib2) * pow51_1()
        + (ia3 * ib4 + ia4 * ib3) * pow51_2()
        + (ia4 * ib4) * pow51_3();

    assert(raw - va * vb == (-h) * prime_25519());
    lemma_mod_p_congruent(va * vb, raw, -h);
}

/// Unrolled 25-multiply 5-limb radix-`2^51` field multiplication modulo `2^255 - 19`.
#[verifier::rlimit(30)]
#[inline(never)]
pub(crate) fn fe_mul_scalar(a: &Fe51, b: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, FE_LIMB_MAX),
        fe_bounded(b, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(b)) % prime_25519(),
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

    let b1_19: u64 = b1 * 19;
    let b2_19: u64 = b2 * 19;
    let b3_19: u64 = b3 * 19;
    let b4_19: u64 = b4 * 19;

    let t0: u128 = mul64_wide(a0, b0)
        + mul64_19(a1, b4_19, Ghost(b4))
        + mul64_19(a2, b3_19, Ghost(b3))
        + mul64_19(a3, b2_19, Ghost(b2))
        + mul64_19(a4, b1_19, Ghost(b1));

    let t1: u128 = mul64_wide(a0, b1)
        + mul64_wide(a1, b0)
        + mul64_19(a2, b4_19, Ghost(b4))
        + mul64_19(a3, b3_19, Ghost(b3))
        + mul64_19(a4, b2_19, Ghost(b2));

    let t2: u128 = mul64_wide(a0, b2)
        + mul64_wide(a1, b1)
        + mul64_wide(a2, b0)
        + mul64_19(a3, b4_19, Ghost(b4))
        + mul64_19(a4, b3_19, Ghost(b3));

    let t3: u128 = mul64_wide(a0, b3)
        + mul64_wide(a1, b2)
        + mul64_wide(a2, b1)
        + mul64_wide(a3, b0)
        + mul64_19(a4, b4_19, Ghost(b4));

    let t4: u128 = mul64_wide(a0, b4)
        + mul64_wide(a1, b3)
        + mul64_wide(a2, b2)
        + mul64_wide(a3, b1)
        + mul64_wide(a4, b0);

    let out = reduce51_u128(t0, t1, t2, t3, t4);
    proof {
        let ia0 = a0 as int;
        let ia1 = a1 as int;
        let ia2 = a2 as int;
        let ia3 = a3 as int;
        let ia4 = a4 as int;
        let ib0 = b0 as int;
        let ib1 = b1 as int;
        let ib2 = b2 as int;
        let ib3 = b3 as int;
        let ib4 = b4 as int;
        lemma_fe_mul_poly(ia0, ia1, ia2, ia3, ia4, ib0, ib1, ib2, ib3, ib4);
    }
    out
}

/// 5-limb radix-`2^51` field multiplication modulo `2^255 - 19` (`BMI2`/`ADX` accelerated when enabled).
#[inline(never)]
pub fn fe_mul(a: &Fe51, b: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, FE_LIMB_MAX),
        fe_bounded(b, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(b)) % prime_25519(),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_BMI2_ADX) != 0 {
        crate::simd_hs::x25519_fe_mul_bmi2_adx(a, b)
    } else {
        fe_mul_scalar(a, b)
    }
}

#[inline(always)]
fn mul64_38(x: u64, y38: u64, Ghost(orig_y): Ghost<u64>) -> (p: u128)
    requires
        x <= FE_LIMB_MAX,
        orig_y <= FE_LIMB_MAX,
        y38 == orig_y * 38,
    ensures
        (p as int) == 38 * ((x as int) * (orig_y as int)),
        p <= 0x0000_a000_0000_0000_0000_0000_0000_0000u128, // < 40 * 2^106 < 2^112
{
    proof {
        lemma_mul_bound(x as int, orig_y as int, 0x0020_0000_0000_0000, 0x0020_0000_0000_0000);
        assert((y38 as int) == 38 * (orig_y as int));
        assert((x as int) * (y38 as int) == 38 * ((x as int) * (orig_y as int)))
            by (nonlinear_arith)
            requires
                (y38 as int) == 38 * (orig_y as int),
        ;
    }
    (x as u128) * (y38 as u128)
}

proof fn lemma_fe_sq_poly(ia0: int, ia1: int, ia2: int, ia3: int, ia4: int)
    ensures
        ({
            let va = ia0
                + ia1 * pow51_1()
                + ia2 * pow51_2()
                + ia3 * pow51_3()
                + ia4 * pow51_4();
            let t0 = ia0 * ia0 + ia1 * (38 * ia4) + ia2 * (38 * ia3);
            let t1 = (2 * ia0) * ia1 + ia2 * (38 * ia4) + ia3 * (19 * ia3);
            let t2 = (2 * ia0) * ia2 + ia1 * ia1 + ia3 * (38 * ia4);
            let t3 = (2 * ia0) * ia3 + (2 * ia1) * ia2 + ia4 * (19 * ia4);
            let t4 = (2 * ia0) * ia4 + (2 * ia1) * ia3 + ia2 * ia2;
            let raw = t0
                + t1 * pow51_1()
                + t2 * pow51_2()
                + t3 * pow51_3()
                + t4 * pow51_4();
            raw % prime_25519() == (va * va) % prime_25519()
        }),
{
    let va = ia0
        + ia1 * pow51_1()
        + ia2 * pow51_2()
        + ia3 * pow51_3()
        + ia4 * pow51_4();
    lemma_add_mul5(ia0, ia1, ia2, ia3, ia4, va);
    lemma_mul_fe_scalar(ia0, ia0, ia1, ia2, ia3, ia4);
    lemma_mul_fe_scalar(ia1, ia0, ia1, ia2, ia3, ia4);
    lemma_mul_fe_scalar(ia2, ia0, ia1, ia2, ia3, ia4);
    lemma_mul_fe_scalar(ia3, ia0, ia1, ia2, ia3, ia4);
    lemma_mul_fe_scalar(ia4, ia0, ia1, ia2, ia3, ia4);

    assert(ia1 * (38 * ia4) == 38 * (ia1 * ia4) && ia4 * ia1 == ia1 * ia4) by (nonlinear_arith);
    assert(ia2 * (38 * ia3) == 38 * (ia2 * ia3) && ia3 * ia2 == ia2 * ia3) by (nonlinear_arith);
    assert(ia2 * (38 * ia4) == 38 * (ia2 * ia4) && ia4 * ia2 == ia2 * ia4) by (nonlinear_arith);
    assert(ia3 * (19 * ia3) == 19 * (ia3 * ia3)) by (nonlinear_arith);
    assert(ia3 * (38 * ia4) == 38 * (ia3 * ia4) && ia4 * ia3 == ia3 * ia4) by (nonlinear_arith);
    assert(ia4 * (19 * ia4) == 19 * (ia4 * ia4)) by (nonlinear_arith);
    assert((2 * ia0) * ia1 == ia0 * ia1 + ia1 * ia0) by (nonlinear_arith);
    assert((2 * ia0) * ia2 == ia0 * ia2 + ia2 * ia0) by (nonlinear_arith);
    assert((2 * ia0) * ia3 == ia0 * ia3 + ia3 * ia0) by (nonlinear_arith);
    assert((2 * ia0) * ia4 == ia0 * ia4 + ia4 * ia0) by (nonlinear_arith);
    assert((2 * ia1) * ia2 == ia1 * ia2 + ia2 * ia1) by (nonlinear_arith);
    assert((2 * ia1) * ia3 == ia1 * ia3 + ia3 * ia1) by (nonlinear_arith);

    let t0 = ia0 * ia0 + ia1 * (38 * ia4) + ia2 * (38 * ia3);
    let t1 = (2 * ia0) * ia1 + ia2 * (38 * ia4) + ia3 * (19 * ia3);
    let t2 = (2 * ia0) * ia2 + ia1 * ia1 + ia3 * (38 * ia4);
    let t3 = (2 * ia0) * ia3 + (2 * ia1) * ia2 + ia4 * (19 * ia4);
    let t4 = (2 * ia0) * ia4 + (2 * ia1) * ia3 + ia2 * ia2;
    let raw = t0
        + t1 * pow51_1()
        + t2 * pow51_2()
        + t3 * pow51_3()
        + t4 * pow51_4();
    let h = (2 * (ia1 * ia4) + 2 * (ia2 * ia3))
        + (2 * (ia2 * ia4) + ia3 * ia3) * pow51_1()
        + (2 * (ia3 * ia4)) * pow51_2()
        + (ia4 * ia4) * pow51_3();

    assert(raw - va * va == (-h) * prime_25519());
    lemma_mod_p_congruent(va * va, raw, -h);
}

#[inline(always)]
fn mul64_2(x2: u64, y: u64, Ghost(orig_x): Ghost<u64>) -> (p: u128)
    requires
        orig_x <= FE_LIMB_MAX,
        y <= FE_LIMB_MAX,
        x2 == orig_x * 2,
    ensures
        (p as int) == (2 * (orig_x as int)) * (y as int),
        p <= 0x0000_0800_0000_0000_0000_0000_0000_0000u128, // <= 2 * 2^106 = 2^107
{
    proof {
        lemma_mul_bound(x2 as int, y as int, 0x0040_0000_0000_0000, 0x0020_0000_0000_0000);
        assert((x2 as int) == 2 * (orig_x as int));
        assert((x2 as int) * (y as int) == (2 * (orig_x as int)) * (y as int))
            by (nonlinear_arith)
            requires
                (x2 as int) == 2 * (orig_x as int),
        ;
    }
    (x2 as u128) * (y as u128)
}

/// Dedicated 15-multiply 5-limb radix-`2^51` field squaring modulo `2^255 - 19`.
#[inline(never)]
pub(crate) fn fe_sq_scalar(a: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(a)) % prime_25519(),
{
    let a0 = a[0];
    let a1 = a[1];
    let a2 = a[2];
    let a3 = a[3];
    let a4 = a[4];

    let a0_2: u64 = a0 * 2;
    let a1_2: u64 = a1 * 2;
    let a3_19: u64 = a3 * 19;
    let a3_38: u64 = a3 * 38;
    let a4_19: u64 = a4 * 19;
    let a4_38: u64 = a4 * 38;

    let t0: u128 = mul64_wide(a0, a0)
        + mul64_38(a1, a4_38, Ghost(a4))
        + mul64_38(a2, a3_38, Ghost(a3));
    let t1: u128 = mul64_2(a0_2, a1, Ghost(a0))
        + mul64_38(a2, a4_38, Ghost(a4))
        + mul64_19(a3, a3_19, Ghost(a3));
    let t2: u128 = mul64_2(a0_2, a2, Ghost(a0))
        + mul64_wide(a1, a1)
        + mul64_38(a3, a4_38, Ghost(a4));
    let t3: u128 = mul64_2(a0_2, a3, Ghost(a0))
        + mul64_2(a1_2, a2, Ghost(a1))
        + mul64_19(a4, a4_19, Ghost(a4));
    let t4: u128 = mul64_2(a0_2, a4, Ghost(a0))
        + mul64_2(a1_2, a3, Ghost(a1))
        + mul64_wide(a2, a2);

    let out = reduce51_u128(t0, t1, t2, t3, t4);
    proof {
        let ia0 = a0 as int;
        let ia1 = a1 as int;
        let ia2 = a2 as int;
        let ia3 = a3 as int;
        let ia4 = a4 as int;
        let it0 = ia0 * ia0 + 38 * (ia1 * ia4) + 38 * (ia2 * ia3);
        let it1 = (2 * ia0) * ia1 + 38 * (ia2 * ia4) + 19 * (ia3 * ia3);
        let it2 = (2 * ia0) * ia2 + ia1 * ia1 + 38 * (ia3 * ia4);
        let it3 = (2 * ia0) * ia3 + (2 * ia1) * ia2 + 19 * (ia4 * ia4);
        let it4 = (2 * ia0) * ia4 + (2 * ia1) * ia3 + ia2 * ia2;
        assert((t0 as int) == it0 && (t1 as int) == it1 && (t2 as int) == it2 && (t3 as int) == it3 && (t4 as int) == it4);
        assert(ia1 * (38 * ia4) == 38 * (ia1 * ia4)) by (nonlinear_arith);
        assert(ia2 * (38 * ia3) == 38 * (ia2 * ia3)) by (nonlinear_arith);
        assert(ia2 * (38 * ia4) == 38 * (ia2 * ia4)) by (nonlinear_arith);
        assert(ia3 * (19 * ia3) == 19 * (ia3 * ia3)) by (nonlinear_arith);
        assert(ia3 * (38 * ia4) == 38 * (ia3 * ia4)) by (nonlinear_arith);
        assert(ia4 * (19 * ia4) == 19 * (ia4 * ia4)) by (nonlinear_arith);
        lemma_fe_sq_poly(ia0, ia1, ia2, ia3, ia4);
    }
    out
}

/// 5-limb radix-`2^51` field squaring modulo `2^255 - 19` (`BMI2`/`ADX` accelerated when enabled).
#[inline(never)]
pub fn fe_sq(a: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(a)) % prime_25519(),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_BMI2_ADX) != 0 {
        crate::simd_hs::x25519_fe_sq_bmi2_adx(a)
    } else {
        fe_sq_scalar(a)
    }
}

/// Dedicated 5-multiply scalar multiplication by `a24 = 121665 = (486662 - 2) / 4`.
#[inline(never)]
pub fn fe_mul121665(a: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(a, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519() == (spec_fe_val(a) * 121665) % prime_25519(),
{
    let t0: u128 = mul64_wide(a[0], 121665u64);
    let t1: u128 = mul64_wide(a[1], 121665u64);
    let t2: u128 = mul64_wide(a[2], 121665u64);
    let t3: u128 = mul64_wide(a[3], 121665u64);
    let t4: u128 = mul64_wide(a[4], 121665u64);

    reduce51_u128(t0, t1, t2, t3, t4)
}

/// Canonical field value modulo `2^255 - 19` in `[0, prime_25519())`.
pub open spec fn spec_fe_mod_p(f: &Fe51) -> nat {
    (spec_fe_val(f) % prime_25519()) as nat
}

/// Exact power of two `2^n`.
#[verifier::opaque]
pub open spec fn spec_pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * spec_pow2((n - 1) as nat)
    }
}

/// Binary modular exponentiation `base^exp mod (2^255 - 19)`.
#[verifier::opaque]
pub open spec fn spec_pow_mod_25519(base: nat, exp: nat) -> nat
    decreases exp,
{
    let p = prime_25519() as nat;
    if exp == 0 {
        1
    } else {
        let half = spec_pow_mod_25519(base, exp / 2);
        let sq = (half * half) % p;
        if exp % 2 == 1 {
            (sq * (base % p)) % p
        } else {
            sq
        }
    }
}

proof fn lemma_pow_mod_25519_bound(base: nat, exp: nat)
    ensures
        spec_pow_mod_25519(base, exp) < (prime_25519() as nat),
{
    reveal(spec_pow_mod_25519);
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    assert(prime_25519() > 1);
    if exp > 0 {
        let half = spec_pow_mod_25519(base, exp / 2);
        let sq = (half * half) % p;
        vstd::arithmetic::div_mod::lemma_mod_bound((half * half) as int, prime_25519());
        if exp % 2 == 1 {
            vstd::arithmetic::div_mod::lemma_mod_bound((sq * (base % p)) as int, prime_25519());
        }
    }
}

proof fn lemma_pow_mod_25519_congr(a: nat, b: nat, exp: nat)
    requires
        a % (prime_25519() as nat) == b % (prime_25519() as nat),
    ensures
        spec_pow_mod_25519(a, exp) == spec_pow_mod_25519(b, exp),
    decreases exp,
{
    reveal(spec_pow_mod_25519);
    if exp > 0 {
        lemma_pow_mod_25519_congr(a, b, exp / 2);
    }
}

proof fn lemma_pow_mod_25519_one(base: nat)
    ensures
        spec_pow_mod_25519(base, 1) == base % (prime_25519() as nat),
{
    reveal_with_fuel(spec_pow_mod_25519, 2);
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    assert(prime_25519() > 1);
    assert(1nat / 2 == 0nat && 1nat % 2 == 1nat);
    assert(spec_pow_mod_25519(base, 0) == 1nat);
    lemma_mod_p_small(1);
    assert((1nat * 1nat) % p == 1nat);
    vstd::arithmetic::div_mod::lemma_mod_bound(base as int, prime_25519());
    let bm = base % p;
    assert(1nat * bm == bm);
    lemma_mod_p_small(bm as int);
}

proof fn lemma_pow_mod_25519_double(base: nat, e: nat)
    ensures
        spec_pow_mod_25519(base, 2 * e)
            == (spec_pow_mod_25519(base, e) * spec_pow_mod_25519(base, e)) % (prime_25519() as nat),
{
    reveal(spec_pow_mod_25519);
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    if e == 0 {
        assert(2 * e == 0nat);
        assert(spec_pow_mod_25519(base, 0) == 1nat);
        lemma_mod_p_small(1);
        assert((1nat * 1nat) % p == 1nat);
    } else {
        assert((2 * e) > 0);
        assert((2 * e) / 2 == e);
        assert((2 * e) % 2 == 0);
    }
}

proof fn lemma_pow_mod_25519_succ(base: nat, e: nat)
    ensures
        spec_pow_mod_25519(base, e + 1)
            == (spec_pow_mod_25519(base, e) * (base % (prime_25519() as nat)))
                % (prime_25519() as nat),
    decreases e,
{
    reveal(spec_pow_mod_25519);
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    let pi = prime_25519();
    let bm = base % p;
    vstd::arithmetic::div_mod::lemma_mod_bound(base as int, pi);
    if e == 0 {
        lemma_pow_mod_25519_one(base);
        assert(spec_pow_mod_25519(base, 0) == 1nat);
        assert(1nat * bm == bm);
        lemma_mod_p_small(bm as int);
    } else if e % 2 == 0 {
        assert((e + 1) / 2 == e / 2);
        assert((e + 1) % 2 == 1);
    } else {
        let k = e / 2;
        assert(e == 2 * k + 1);
        assert((e + 1) / 2 == k + 1);
        assert((e + 1) % 2 == 0);
        lemma_pow_mod_25519_succ(base, k);
        let h0 = spec_pow_mod_25519(base, k);
        let h1 = spec_pow_mod_25519(base, k + 1);
        let sq = (h0 * h0) % p;
        let pe = (sq * bm) % p;
        assert(spec_pow_mod_25519(base, e) == pe);
        assert(spec_pow_mod_25519(base, e + 1) == (h1 * h1) % p);
        assert(h1 == (h0 * bm) % p);

        vstd::arithmetic::div_mod::lemma_mul_mod_noop((h0 * bm) as int, (h0 * bm) as int, pi);
        assert(((h1 * h1) % p) as int == (((h0 * bm) * (h0 * bm)) as int) % pi);
        assert((h0 * bm) * (h0 * bm) == ((h0 * h0) * bm) * bm) by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop((h0 * h0) as int, bm as int, pi);
        lemma_mod_p_small(bm as int);
        assert((sq * bm) % p == ((h0 * h0) * bm) % p);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(((h0 * h0) * bm) as int, bm as int, pi);
        assert((pe * bm) % p == (((h0 * h0) * bm) * bm) % p);
    }
}

/// Modular exponentiation addition law: `base^e1 * base^e2 == base^(e1 + e2) (mod p)`.
pub proof fn lemma_pow_mod_25519_add(base: nat, e1: nat, e2: nat)
    ensures
        (spec_pow_mod_25519(base, e1) * spec_pow_mod_25519(base, e2)) % (prime_25519() as nat)
            == spec_pow_mod_25519(base, e1 + e2),
    decreases e2,
{
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    let pi = prime_25519();
    if e2 == 0 {
        reveal(spec_pow_mod_25519);
        lemma_pow_mod_25519_bound(base, e1);
        let p1 = spec_pow_mod_25519(base, e1);
        assert(spec_pow_mod_25519(base, 0) == 1nat);
        assert(p1 * 1nat == p1);
        lemma_mod_p_small(p1 as int);
    } else {
        let e2_prev = (e2 - 1) as nat;
        let p1 = spec_pow_mod_25519(base, e1);
        let p2_prev = spec_pow_mod_25519(base, e2_prev);
        let bm = base % p;
        vstd::arithmetic::div_mod::lemma_mod_bound(base as int, pi);
        lemma_mod_p_small(bm as int);
        lemma_pow_mod_25519_bound(base, e1);
        lemma_mod_p_small(p1 as int);
        lemma_pow_mod_25519_succ(base, e2_prev);
        lemma_pow_mod_25519_add(base, e1, e2_prev);
        lemma_pow_mod_25519_succ(base, e1 + e2_prev);

        vstd::arithmetic::div_mod::lemma_mul_mod_noop(p1 as int, (p2_prev * bm) as int, pi);
        assert((p1 * ((p2_prev * bm) % p)) % p == (p1 * (p2_prev * bm)) % p);
        assert(p1 * (p2_prev * bm) == (p1 * p2_prev) * bm) by (nonlinear_arith);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop((p1 * p2_prev) as int, bm as int, pi);
        assert(((p1 * p2_prev) * bm) % p == (((p1 * p2_prev) % p) * bm) % p);
        assert(e1 + e2_prev + 1 == e1 + e2);
    }
}

/// Repeated squaring exponentiation law: `(base^e)^(2^k) == base^(e * 2^k) (mod p)`.
pub proof fn lemma_pow_mod_25519_mul_pow2(base: nat, e: nat, k: nat)
    ensures
        spec_pow_mod_25519(spec_pow_mod_25519(base, e), spec_pow2(k))
            == spec_pow_mod_25519(base, e * spec_pow2(k)),
    decreases k,
{
    reveal(spec_pow2);
    lemma_prime_25519_pos();
    let p = prime_25519() as nat;
    let be = spec_pow_mod_25519(base, e);
    if k == 0 {
        assert(spec_pow2(0) == 1nat);
        lemma_pow_mod_25519_one(be);
        lemma_pow_mod_25519_bound(base, e);
        lemma_mod_p_small(be as int);
        assert(e * 1nat == e);
    } else {
        let km1 = (k - 1) as nat;
        let pk1 = spec_pow2(km1);
        assert(spec_pow2(k) == 2 * pk1);
        lemma_pow_mod_25519_double(be, pk1);
        lemma_pow_mod_25519_mul_pow2(base, e, km1);
        lemma_pow_mod_25519_double(base, e * pk1);
        assert(2 * (e * pk1) == e * (2 * pk1)) by (nonlinear_arith);
    }
}

proof fn lemma_fe_add_mod_p(a: &Fe51, b: &Fe51, out: &Fe51)
    requires
        spec_fe_val(out) == spec_fe_val(a) + spec_fe_val(b),
    ensures
        spec_fe_mod_p(out) == (spec_fe_mod_p(a) + spec_fe_mod_p(b)) % (prime_25519() as nat),
{
    lemma_prime_25519_pos();
    let pi = prime_25519();
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(a), pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(b), pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), pi);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(spec_fe_val(a), spec_fe_val(b), pi);
}

proof fn lemma_fe_sub_mod_p(a: &Fe51, b: &Fe51, out: &Fe51)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) - spec_fe_val(b)) % prime_25519(),
    ensures
        spec_fe_mod_p(out)
            == ((spec_fe_mod_p(a) + (prime_25519() as nat) - spec_fe_mod_p(b)) as nat)
                % (prime_25519() as nat),
{
    lemma_prime_25519_pos();
    let pi = prime_25519();
    let va = spec_fe_val(a);
    let vb = spec_fe_val(b);
    let xa = va % pi;
    let xb = vb % pi;
    vstd::arithmetic::div_mod::lemma_mod_bound(va, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(vb, pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), pi);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(va, vb, pi);
    lemma_mod_p_congruent(xa - xb, xa + pi - xb, 1);
    assert(xa + pi - xb >= 0);
    vstd::arithmetic::div_mod::lemma_mod_bound(xa + pi - xb, pi);
}

proof fn lemma_fe_mul_mod_p(a: &Fe51, b: &Fe51, out: &Fe51)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(b)) % prime_25519(),
    ensures
        spec_fe_mod_p(out) == (spec_fe_mod_p(a) * spec_fe_mod_p(b)) % (prime_25519() as nat),
{
    lemma_prime_25519_pos();
    let pi = prime_25519();
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(a), pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(b), pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(spec_fe_val(a), spec_fe_val(b), pi);
}

proof fn lemma_fe_sq_mod_p(a: &Fe51, out: &Fe51)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(a)) % prime_25519(),
    ensures
        spec_fe_mod_p(out) == (spec_fe_mod_p(a) * spec_fe_mod_p(a)) % (prime_25519() as nat),
{
    lemma_fe_mul_mod_p(a, a, out);
}

proof fn lemma_fe_mul121665_mod_p(a: &Fe51, out: &Fe51)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) * 121665) % prime_25519(),
    ensures
        spec_fe_mod_p(out) == (121665nat * spec_fe_mod_p(a)) % (prime_25519() as nat),
{
    lemma_prime_25519_pos();
    let pi = prime_25519();
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(a), pi);
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), pi);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(spec_fe_val(a), 121665, pi);
    lemma_mod_p_small(121665);
    assert(spec_fe_mod_p(a) * 121665nat == 121665nat * spec_fe_mod_p(a));
}

proof fn lemma_fe_sq_exp(a: &Fe51, out: &Fe51, zb: nat, e: nat)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(a)) % prime_25519(),
        spec_fe_mod_p(a) == spec_pow_mod_25519(zb, e),
    ensures
        spec_fe_mod_p(out) == spec_pow_mod_25519(zb, 2 * e),
{
    lemma_fe_sq_mod_p(a, out);
    lemma_pow_mod_25519_double(zb, e);
}

proof fn lemma_fe_mul_exp(a: &Fe51, b: &Fe51, out: &Fe51, zb: nat, e1: nat, e2: nat)
    requires
        spec_fe_val(out) % prime_25519() == (spec_fe_val(a) * spec_fe_val(b)) % prime_25519(),
        spec_fe_mod_p(a) == spec_pow_mod_25519(zb, e1),
        spec_fe_mod_p(b) == spec_pow_mod_25519(zb, e2),
    ensures
        spec_fe_mod_p(out) == spec_pow_mod_25519(zb, e1 + e2),
{
    lemma_fe_mul_mod_p(a, b, out);
    lemma_pow_mod_25519_add(zb, e1, e2);
}

proof fn lemma_fe_sq_n_exp(a: &Fe51, out: &Fe51, zb: nat, e: nat, n: nat)
    requires
        spec_fe_mod_p(a) == spec_pow_mod_25519(zb, e),
        spec_fe_val(out) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(a), spec_pow2(n)) as int,
    ensures
        spec_fe_mod_p(out) == spec_pow_mod_25519(zb, e * spec_pow2(n)),
{
    lemma_prime_25519_pos();
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), prime_25519());
    lemma_pow_mod_25519_mul_pow2(zb, e, n);
}

proof fn lemma_invert_chain_exp_eq()
    ensures
        ({
            let e5: nat = 31;
            let e10: nat = e5 * spec_pow2(5) + e5;
            let e20: nat = e10 * spec_pow2(10) + e10;
            let e40: nat = e20 * spec_pow2(20) + e20;
            let e50: nat = e40 * spec_pow2(10) + e10;
            let e100: nat = e50 * spec_pow2(50) + e50;
            let e200: nat = e100 * spec_pow2(100) + e100;
            let e250: nat = e200 * spec_pow2(50) + e50;
            let e_final: nat = e250 * spec_pow2(5) + 11;
            e_final == (prime_25519() - 2) as nat
        }),
{
    reveal(spec_pow2);
    assert({
        let e5: nat = 31;
        let e10: nat = e5 * spec_pow2(5) + e5;
        let e20: nat = e10 * spec_pow2(10) + e10;
        let e40: nat = e20 * spec_pow2(20) + e20;
        let e50: nat = e40 * spec_pow2(10) + e10;
        let e100: nat = e50 * spec_pow2(50) + e50;
        let e200: nat = e100 * spec_pow2(100) + e100;
        let e250: nat = e200 * spec_pow2(50) + e50;
        let e_final: nat = e250 * spec_pow2(5) + 11;
        e_final == (prime_25519() - 2) as nat
    }) by (compute_only);
}

#[inline(always)]
fn fe_sq_n(x: &Fe51, n: usize) -> (out: Fe51)
    requires
        n >= 1,
        fe_bounded(x, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519()
            == spec_pow_mod_25519((spec_fe_val(x) % prime_25519()) as nat, spec_pow2(n as nat))
                as int,
{
    let ghost xb: nat = spec_fe_mod_p(x);
    let mut r = fe_sq(x);
    proof {
        reveal_with_fuel(spec_pow2, 2);
        lemma_prime_25519_pos();
        vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(x), prime_25519());
        lemma_pow_mod_25519_one(xb);
        lemma_mod_p_small(xb as int);
        lemma_fe_sq_exp(x, &r, xb, 1);
        assert(spec_pow2(1) == 2nat);
    }
    let mut i: usize = 1;
    while i < n
        invariant
            1 <= i <= n,
            fe_bounded(&r, FE_RED_MAX),
            spec_fe_mod_p(&r) == spec_pow_mod_25519(xb, spec_pow2(i as nat)),
        decreases n - i,
    {
        let ghost r_prev = r;
        r = fe_sq(&r);
        proof {
            reveal(spec_pow2);
            lemma_fe_sq_exp(&r_prev, &r, xb, spec_pow2(i as nat));
            assert(spec_pow2((i + 1) as nat) == 2 * spec_pow2(i as nat));
        }
        i += 1;
    }
    proof {
        lemma_prime_25519_pos();
        vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&r), prime_25519());
    }
    r
}

proof fn lemma_fe_invert_chain(
    z: &Fe51,
    z2: &Fe51,
    t0_0: &Fe51,
    t1_0: &Fe51,
    z9: &Fe51,
    z11: &Fe51,
    t0_1: &Fe51,
    z_5_0: &Fe51,
    t0_2: &Fe51,
    z_10_0: &Fe51,
    t0_3: &Fe51,
    z_20_0: &Fe51,
    t0_4: &Fe51,
    t1_1: &Fe51,
    t0_5: &Fe51,
    z_50_0: &Fe51,
    t0_6: &Fe51,
    z_100_0: &Fe51,
    t0_7: &Fe51,
    t1_2: &Fe51,
    t0_8: &Fe51,
    t1_3: &Fe51,
    t0_9: &Fe51,
    out: &Fe51,
)
    requires
        spec_fe_val(z2) % prime_25519() == (spec_fe_val(z) * spec_fe_val(z)) % prime_25519(),
        spec_fe_val(t0_0) % prime_25519() == (spec_fe_val(z2) * spec_fe_val(z2)) % prime_25519(),
        spec_fe_val(t1_0) % prime_25519() == (spec_fe_val(t0_0) * spec_fe_val(t0_0)) % prime_25519(),
        spec_fe_val(z9) % prime_25519() == (spec_fe_val(t1_0) * spec_fe_val(z)) % prime_25519(),
        spec_fe_val(z11) % prime_25519() == (spec_fe_val(z9) * spec_fe_val(z2)) % prime_25519(),
        spec_fe_val(t0_1) % prime_25519() == (spec_fe_val(z11) * spec_fe_val(z11)) % prime_25519(),
        spec_fe_val(z_5_0) % prime_25519() == (spec_fe_val(t0_1) * spec_fe_val(z9)) % prime_25519(),
        spec_fe_val(t0_2) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z_5_0), spec_pow2(5)) as int,
        spec_fe_val(z_10_0) % prime_25519()
            == (spec_fe_val(t0_2) * spec_fe_val(z_5_0)) % prime_25519(),
        spec_fe_val(t0_3) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z_10_0), spec_pow2(10)) as int,
        spec_fe_val(z_20_0) % prime_25519()
            == (spec_fe_val(t0_3) * spec_fe_val(z_10_0)) % prime_25519(),
        spec_fe_val(t0_4) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z_20_0), spec_pow2(20)) as int,
        spec_fe_val(t1_1) % prime_25519()
            == (spec_fe_val(t0_4) * spec_fe_val(z_20_0)) % prime_25519(),
        spec_fe_val(t0_5) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(t1_1), spec_pow2(10)) as int,
        spec_fe_val(z_50_0) % prime_25519()
            == (spec_fe_val(t0_5) * spec_fe_val(z_10_0)) % prime_25519(),
        spec_fe_val(t0_6) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z_50_0), spec_pow2(50)) as int,
        spec_fe_val(z_100_0) % prime_25519()
            == (spec_fe_val(t0_6) * spec_fe_val(z_50_0)) % prime_25519(),
        spec_fe_val(t0_7) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z_100_0), spec_pow2(100)) as int,
        spec_fe_val(t1_2) % prime_25519()
            == (spec_fe_val(t0_7) * spec_fe_val(z_100_0)) % prime_25519(),
        spec_fe_val(t0_8) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(t1_2), spec_pow2(50)) as int,
        spec_fe_val(t1_3) % prime_25519()
            == (spec_fe_val(t0_8) * spec_fe_val(z_50_0)) % prime_25519(),
        spec_fe_val(t0_9) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(t1_3), spec_pow2(5)) as int,
        spec_fe_val(out) % prime_25519()
            == (spec_fe_val(t0_9) * spec_fe_val(z11)) % prime_25519(),
    ensures
        spec_fe_val(out) % prime_25519()
            == spec_pow_mod_25519(spec_fe_mod_p(z), (prime_25519() - 2) as nat) as int,
{
    let zb: nat = spec_fe_mod_p(z);
    lemma_prime_25519_pos();
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(z), prime_25519());
    vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(out), prime_25519());
    lemma_pow_mod_25519_one(zb);
    lemma_mod_p_small(zb as int);
    lemma_fe_sq_exp(z, z2, zb, 1);
    lemma_fe_sq_exp(z2, t0_0, zb, 2);
    lemma_fe_sq_exp(t0_0, t1_0, zb, 4);
    lemma_fe_mul_exp(t1_0, z, z9, zb, 8, 1);
    lemma_fe_mul_exp(z9, z2, z11, zb, 9, 2);
    lemma_fe_sq_exp(z11, t0_1, zb, 11);
    lemma_fe_mul_exp(t0_1, z9, z_5_0, zb, 22, 9);

    let e5: nat = 31;
    let e10: nat = e5 * spec_pow2(5) + e5;
    lemma_fe_sq_n_exp(z_5_0, t0_2, zb, e5, 5);
    lemma_fe_mul_exp(t0_2, z_5_0, z_10_0, zb, e5 * spec_pow2(5), e5);

    let e20: nat = e10 * spec_pow2(10) + e10;
    lemma_fe_sq_n_exp(z_10_0, t0_3, zb, e10, 10);
    lemma_fe_mul_exp(t0_3, z_10_0, z_20_0, zb, e10 * spec_pow2(10), e10);

    let e40: nat = e20 * spec_pow2(20) + e20;
    lemma_fe_sq_n_exp(z_20_0, t0_4, zb, e20, 20);
    lemma_fe_mul_exp(t0_4, z_20_0, t1_1, zb, e20 * spec_pow2(20), e20);

    let e50: nat = e40 * spec_pow2(10) + e10;
    lemma_fe_sq_n_exp(t1_1, t0_5, zb, e40, 10);
    lemma_fe_mul_exp(t0_5, z_10_0, z_50_0, zb, e40 * spec_pow2(10), e10);

    let e100: nat = e50 * spec_pow2(50) + e50;
    lemma_fe_sq_n_exp(z_50_0, t0_6, zb, e50, 50);
    lemma_fe_mul_exp(t0_6, z_50_0, z_100_0, zb, e50 * spec_pow2(50), e50);

    let e200: nat = e100 * spec_pow2(100) + e100;
    lemma_fe_sq_n_exp(z_100_0, t0_7, zb, e100, 100);
    lemma_fe_mul_exp(t0_7, z_100_0, t1_2, zb, e100 * spec_pow2(100), e100);

    let e250: nat = e200 * spec_pow2(50) + e50;
    lemma_fe_sq_n_exp(t1_2, t0_8, zb, e200, 50);
    lemma_fe_mul_exp(t0_8, z_50_0, t1_3, zb, e200 * spec_pow2(50), e50);

    lemma_fe_sq_n_exp(t1_3, t0_9, zb, e250, 5);
    lemma_fe_mul_exp(t0_9, z11, out, zb, e250 * spec_pow2(5), 11);
    lemma_invert_chain_exp_eq();
}

/// Constant-time field inversion via the Curve25519 `2^255 - 21` addition chain
/// (`254` `fe_sq` + `11` `fe_mul`).
#[inline(never)]
pub fn fe_invert(z: &Fe51) -> (out: Fe51)
    requires
        fe_bounded(z, FE_LIMB_MAX),
    ensures
        fe_bounded(&out, FE_RED_MAX),
        spec_fe_val(&out) % prime_25519()
            == spec_pow_mod_25519(
                (spec_fe_val(z) % prime_25519()) as nat,
                (prime_25519() - 2) as nat,
            ) as int,
{
    let z2 = fe_sq(z);
    let t0 = fe_sq(&z2);
    let ghost g_t0_0 = t0;
    let t1 = fe_sq(&t0);
    let ghost g_t1_0 = t1;
    let z9 = fe_mul(&t1, z);
    let z11 = fe_mul(&z9, &z2);
    let t0 = fe_sq(&z11);
    let ghost g_t0_1 = t0;
    let z_5_0 = fe_mul(&t0, &z9);

    let t0 = fe_sq_n(&z_5_0, 5);
    let ghost g_t0_2 = t0;
    let z_10_0 = fe_mul(&t0, &z_5_0);

    let t0 = fe_sq_n(&z_10_0, 10);
    let ghost g_t0_3 = t0;
    let z_20_0 = fe_mul(&t0, &z_10_0);

    let t0 = fe_sq_n(&z_20_0, 20);
    let ghost g_t0_4 = t0;
    let t1 = fe_mul(&t0, &z_20_0);
    let ghost g_t1_1 = t1;

    let t0 = fe_sq_n(&t1, 10);
    let ghost g_t0_5 = t0;
    let z_50_0 = fe_mul(&t0, &z_10_0);

    let t0 = fe_sq_n(&z_50_0, 50);
    let ghost g_t0_6 = t0;
    let z_100_0 = fe_mul(&t0, &z_50_0);

    let t0 = fe_sq_n(&z_100_0, 100);
    let ghost g_t0_7 = t0;
    let t1 = fe_mul(&t0, &z_100_0);
    let ghost g_t1_2 = t1;

    let t0 = fe_sq_n(&t1, 50);
    let ghost g_t0_8 = t0;
    let t1 = fe_mul(&t0, &z_50_0);
    let ghost g_t1_3 = t1;

    let t0 = fe_sq_n(&t1, 5);
    let ghost g_t0_9 = t0;
    let out = fe_mul(&t0, &z11);
    proof {
        lemma_fe_invert_chain(
            z,
            &z2,
            &g_t0_0,
            &g_t1_0,
            &z9,
            &z11,
            &g_t0_1,
            &z_5_0,
            &g_t0_2,
            &z_10_0,
            &g_t0_3,
            &z_20_0,
            &g_t0_4,
            &g_t1_1,
            &g_t0_5,
            &z_50_0,
            &g_t0_6,
            &z_100_0,
            &g_t0_7,
            &g_t1_2,
            &g_t0_8,
            &g_t1_3,
            &g_t0_9,
            &out,
        );
    }
    out
}

#[inline(always)]
fn ct_mask_bit_u64(bit: u64) -> (mask: u64)
    requires
        bit <= 1,
    ensures
        bit == 0 ==> mask == 0u64,
        bit == 1 ==> mask == 0xffff_ffff_ffff_ffffu64,
{
    let raw: u64 = 0u64.wrapping_sub(bit);
    proof {
        if bit == 0u64 {
            assert(raw == 0u64);
        } else {
            assert(bit == 1u64);
            assert(raw == 0xffff_ffff_ffff_ffffu64);
        }
    }
    // CT: prevent secret-dependent branch or compiler folding.
    ct_barrier_u64(raw)
}

#[inline(always)]
fn cswap_limb(a: u64, b: u64, mask: u64, Ghost(swap): Ghost<u64>) -> (res: (u64, u64))
    requires
        swap <= 1,
        swap == 0 ==> mask == 0u64,
        swap == 1 ==> mask == 0xffff_ffff_ffff_ffffu64,
    ensures
        swap == 0 ==> res.0 == a && res.1 == b,
        swap == 1 ==> res.0 == b && res.1 == a,
{
    let t: u64 = mask & (a ^ b);
    let na: u64 = a ^ t;
    let nb: u64 = b ^ t;
    assert((swap == 0u64 ==> na == a && nb == b) && (swap == 1u64 ==> na == b && nb == a))
        by (bit_vector)
        requires
            swap <= 1u64,
            swap == 0u64 ==> mask == 0u64,
            swap == 1u64 ==> mask == 0xffff_ffff_ffff_ffffu64,
            t == (mask & (a ^ b)),
            na == (a ^ t),
            nb == (b ^ t),
    ;
    (na, nb)
}

#[inline(always)]
fn fe_cswap_inline(f: &mut Fe51, g: &mut Fe51, swap: u64)
    requires
        swap <= 1,
    ensures
        swap == 0 ==> final(f)@ == old(f)@ && final(g)@ == old(g)@,
        swap == 1 ==> final(f)@ == old(g)@ && final(g)@ == old(f)@,
{
    let mask: u64 = ct_mask_bit_u64(swap);
    let (nf0, ng0) = cswap_limb(f[0], g[0], mask, Ghost(swap));
    let (nf1, ng1) = cswap_limb(f[1], g[1], mask, Ghost(swap));
    let (nf2, ng2) = cswap_limb(f[2], g[2], mask, Ghost(swap));
    let (nf3, ng3) = cswap_limb(f[3], g[3], mask, Ghost(swap));
    let (nf4, ng4) = cswap_limb(f[4], g[4], mask, Ghost(swap));
    f[0] = nf0;
    g[0] = ng0;
    f[1] = nf1;
    g[1] = ng1;
    f[2] = nf2;
    g[2] = ng2;
    f[3] = nf3;
    g[3] = ng3;
    f[4] = nf4;
    g[4] = ng4;
    proof {
        assert(swap == 0 ==> f@ =~= old(f)@ && g@ =~= old(g)@);
        assert(swap == 1 ==> f@ =~= old(g)@ && g@ =~= old(f)@);
    }
}

/// Branchless constant-time conditional swap of two 5-limb field elements (`swap in {0, 1}`).
#[inline(never)]
pub fn fe_cswap(f: &mut Fe51, g: &mut Fe51, swap: u64)
    requires
        swap <= 1,
    ensures
        swap == 0 ==> final(f)@ == old(f)@ && final(g)@ == old(g)@,
        swap == 1 ==> final(f)@ == old(g)@ && final(g)@ == old(f)@,
{
    fe_cswap_inline(f, g, swap);
}

#[inline(always)]
fn ct_select_limb(a: u64, b: u64, mask: u64, Ghost(choice): Ghost<u64>) -> (out: u64)
    requires
        choice <= 1,
        choice == 0 ==> mask == 0u64,
        choice == 1 ==> mask == 0xffff_ffff_ffff_ffffu64,
    ensures
        choice == 0 ==> out == a,
        choice == 1 ==> out == b,
{
    let out: u64 = a ^ (mask & (a ^ b));
    assert((choice == 0u64 ==> out == a) && (choice == 1u64 ==> out == b)) by (bit_vector)
        requires
            choice <= 1u64,
            choice == 0u64 ==> mask == 0u64,
            choice == 1u64 ==> mask == 0xffff_ffff_ffff_ffffu64,
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

proof fn lemma_pack_s0(f0: u64, f1: u64)
    requires
        f0 <= MASK51,
        f1 <= MASK51,
    ensures
        (f1 as int) == ((f1 & 0x1fffu64) as int) + ((f1 >> 13u64) as int) * 0x2000,
        ((f0 | (f1 << 51u64)) as int) == (f0 as int) + ((f1 & 0x1fffu64) as int) * pow51_1(),
{
    let w0: u64 = f0 | (f1 << 51u64);
    let f1_lo: u64 = f1 & 0x1fffu64;
    let f1_hi: u64 = f1 >> 13u64;
    assert(
        f1_lo <= 0x1fffu64
        && f1_hi <= 0x0000_003f_ffff_ffffu64
        && f1 == add(f1_lo, mul(f1_hi, 0x2000u64))
        && w0 == add(f0, mul(f1_lo, 0x0008_0000_0000_0000u64))
    ) by (bit_vector)
        requires
            f0 <= 0x0007_ffff_ffff_ffffu64,
            f1 <= 0x0007_ffff_ffff_ffffu64,
            w0 == (f0 | (f1 << 51u64)),
            f1_lo == (f1 & 0x1fffu64),
            f1_hi == (f1 >> 13u64),
    ;
}

proof fn lemma_pack_s1(f1: u64, f2: u64)
    requires
        f1 <= MASK51,
        f2 <= MASK51,
    ensures
        (f2 as int) == ((f2 & 0x03ff_ffffu64) as int) + ((f2 >> 26u64) as int) * 0x0400_0000,
        (((f1 >> 13u64) | (f2 << 38u64)) as int)
            == ((f1 >> 13u64) as int) + ((f2 & 0x03ff_ffffu64) as int) * 0x0000_0040_0000_0000,
{
    let w1: u64 = (f1 >> 13u64) | (f2 << 38u64);
    let f1_hi: u64 = f1 >> 13u64;
    let f2_lo: u64 = f2 & 0x03ff_ffffu64;
    let f2_hi: u64 = f2 >> 26u64;
    assert(
        f1_hi <= 0x0000_003f_ffff_ffffu64
        && f2_lo <= 0x03ff_ffffu64
        && f2_hi <= 0x01ff_ffffu64
        && f2 == add(f2_lo, mul(f2_hi, 0x0400_0000u64))
        && w1 == add(f1_hi, mul(f2_lo, 0x0000_0040_0000_0000u64))
    ) by (bit_vector)
        requires
            f1 <= 0x0007_ffff_ffff_ffffu64,
            f2 <= 0x0007_ffff_ffff_ffffu64,
            w1 == ((f1 >> 13u64) | (f2 << 38u64)),
            f1_hi == (f1 >> 13u64),
            f2_lo == (f2 & 0x03ff_ffffu64),
            f2_hi == (f2 >> 26u64),
    ;
}

proof fn lemma_pack_s2(f2: u64, f3: u64, f4: u64)
    requires
        f2 <= MASK51,
        f3 <= MASK51,
        f4 <= MASK51,
    ensures
        (f3 as int)
            == ((f3 & 0x007f_ffff_ffffu64) as int)
                + ((f3 >> 39u64) as int) * 0x0000_0080_0000_0000,
        (((f2 >> 26u64) | (f3 << 25u64)) as int)
            == ((f2 >> 26u64) as int) + ((f3 & 0x007f_ffff_ffffu64) as int) * 0x0200_0000,
        (((f3 >> 39u64) | (f4 << 12u64)) as int)
            == ((f3 >> 39u64) as int) + (f4 as int) * 0x1000,
{
    let w2: u64 = (f2 >> 26u64) | (f3 << 25u64);
    let w3: u64 = (f3 >> 39u64) | (f4 << 12u64);
    let f2_hi: u64 = f2 >> 26u64;
    let f3_lo: u64 = f3 & 0x007f_ffff_ffffu64;
    let f3_hi: u64 = f3 >> 39u64;
    assert(
        f2_hi <= 0x01ff_ffffu64
        && f3_lo <= 0x007f_ffff_ffffu64
        && f3_hi <= 0x0fffu64
        && f3 == add(f3_lo, mul(f3_hi, 0x0000_0080_0000_0000u64))
        && w2 == add(f2_hi, mul(f3_lo, 0x0200_0000u64))
        && w3 == add(f3_hi, mul(f4, 0x1000u64))
    ) by (bit_vector)
        requires
            f2 <= 0x0007_ffff_ffff_ffffu64,
            f3 <= 0x0007_ffff_ffff_ffffu64,
            f4 <= 0x0007_ffff_ffff_ffffu64,
            w2 == ((f2 >> 26u64) | (f3 << 25u64)),
            w3 == ((f3 >> 39u64) | (f4 << 12u64)),
            f2_hi == (f2 >> 26u64),
            f3_lo == (f3 & 0x007f_ffff_ffffu64),
            f3_hi == (f3 >> 39u64),
    ;
}

#[inline(always)]
fn pack_fe51_words(fe: &Fe51) -> (words: (u64, u64, u64, u64))
    requires
        fe_bounded(fe, MASK51),
    ensures
        (words.0 as int)
            + (words.1 as int) * pow64_1()
            + (words.2 as int) * pow64_2()
            + (words.3 as int) * pow64_3()
            == spec_fe_val(fe),
{
    let f0: u64 = fe[0];
    let f1: u64 = fe[1];
    let f2: u64 = fe[2];
    let f3: u64 = fe[3];
    let f4: u64 = fe[4];
    let w0: u64 = f0 | (f1 << 51);
    let w1: u64 = (f1 >> 13) | (f2 << 38);
    let w2: u64 = (f2 >> 26) | (f3 << 25);
    let w3: u64 = (f3 >> 39) | (f4 << 12);
    proof {
        lemma_pack_s0(f0, f1);
        lemma_pack_s1(f1, f2);
        lemma_pack_s2(f2, f3, f4);
    }
    (w0, w1, w2, w3)
}

#[verifier::rlimit(30)]
#[inline(always)]
fn fe_carry_strict51(fe: &Fe51) -> (t: Fe51)
    requires
        fe_bounded(fe, FE_LIMB_MAX),
    ensures
        fe_bounded(&t, MASK51),
        0 <= spec_fe_val(&t) <= pow51_5() - 1,
        spec_fe_val(&t) % prime_25519() == spec_fe_val(fe) % prime_25519(),
{
    let (a0, c0) = split51_u64(fe[0]);
    let (a1, c1) = split51_u64(fe[1] + c0);
    let (a2, c2) = split51_u64(fe[2] + c1);
    let (a3, c3) = split51_u64(fe[3] + c2);
    let (a4, c4) = split51_u64(fe[4] + c3);

    let (u0, d0) = split51_u64(a0 + c4 * 19);
    let (t1, d1) = split51_u64(a1 + d0);
    let (t2, d2) = split51_u64(a2 + d1);
    let (t3, d3) = split51_u64(a3 + d2);
    let (t4, d4) = split51_u64(a4 + d3);
    let t0: u64 = u0 + d4 * 19;

    let t: Fe51 = [t0, t1, t2, t3, t4];
    proof {
        if d0 == 0u64 {
            assert(d1 == 0u64 && d2 == 0u64 && d3 == 0u64 && d4 == 0u64);
            assert(t0 <= MASK51);
        } else {
            assert(d0 == 1u64);
            assert((u0 as int) == (a0 as int) + (c4 as int) * 19 - pow51_1());
            assert(u0 <= 75u64);
            assert(t0 <= 94u64);
            assert(t0 <= MASK51);
        }
        let v_in = spec_fe_val(fe);
        let vt = spec_fe_val(&t);
        assert(vt - v_in == (-((c4 as int) + (d4 as int))) * prime_25519());
        lemma_mod_p_congruent(v_in, vt, -((c4 as int) + (d4 as int)));
    }
    t
}

#[inline(always)]
fn fe_freeze_limbs(fe: &Fe51) -> (canonical_fe: Fe51)
    requires
        fe_bounded(fe, FE_LIMB_MAX),
    ensures
        fe_bounded(&canonical_fe, MASK51),
        0 <= spec_fe_val(&canonical_fe) < prime_25519(),
        spec_fe_val(&canonical_fe) == spec_fe_val(fe) % prime_25519(),
{
    let t = fe_carry_strict51(fe);
    let t0 = t[0];
    let t1 = t[1];
    let t2 = t[2];
    let t3 = t[3];
    let t4 = t[4];

    // Compute `m = t + 19`; carry out `q4 == 1` iff `t + 19 >= 2^255`, i.e., `t >= p`.
    let (m0, q0) = split51_u64(t0 + 19);
    let (m1, q1) = split51_u64(t1 + q0);
    let (m2, q2) = split51_u64(t2 + q1);
    let (m3, q3) = split51_u64(t3 + q2);
    let (m4, q4) = split51_u64(t4 + q3);

    let mask: u64 = ct_mask_bit_u64(q4);
    let f0: u64 = ct_select_limb(t0, m0, mask, Ghost(q4));
    let f1: u64 = ct_select_limb(t1, m1, mask, Ghost(q4));
    let f2: u64 = ct_select_limb(t2, m2, mask, Ghost(q4));
    let f3: u64 = ct_select_limb(t3, m3, mask, Ghost(q4));
    let f4: u64 = ct_select_limb(t4, m4, mask, Ghost(q4));

    let canonical_fe: Fe51 = [f0, f1, f2, f3, f4];
    proof {
        let vt = spec_fe_val(&t);
        let vm = (m0 as int)
            + (m1 as int) * pow51_1()
            + (m2 as int) * pow51_2()
            + (m3 as int) * pow51_3()
            + (m4 as int) * pow51_4();
        let vf = spec_fe_val(&canonical_fe);

        assert(0 <= vt <= pow51_5() - 1);
        assert(0 <= vm <= pow51_5() - 1);
        assert(vt + 19 == vm + (q4 as int) * pow51_5());

        if q4 == 0u64 {
            assert(vf == vt);
            assert(vt + 19 == vm);
            assert(0 <= vf < prime_25519());
            lemma_mod_p_small(vf);
        } else {
            assert(q4 == 1u64);
            assert(vf == vm);
            assert(vm - vt == (-1) * prime_25519());
            assert(0 <= vf < prime_25519());
            lemma_mod_p_congruent(vt, vf, -1);
            lemma_mod_p_small(vf);
        }
    }
    canonical_fe
}

/// Freeze a 5-limb field element into its unique canonical 32-byte little-endian encoding mod `(2^255 - 19)`.
#[inline(never)]
pub fn fe_to_bytes(fe: &Fe51) -> (out: [u8; 32])
    requires
        fe_bounded(fe, FE_LIMB_MAX),
    ensures
        spec_le32_val(&out) < (prime_25519() as nat),
        spec_le_bytes_prefix(out@, 32) == (spec_fe_val(fe) % prime_25519()) as nat,
        (spec_le32_val(&out) as int) == spec_fe_val(fe) % prime_25519(),
{
    let canonical_fe = fe_freeze_limbs(fe);
    let (w0, w1, w2, w3) = pack_fe51_words(&canonical_fe);

    let mut out = [0u8; 32];
    write_u64_le_32(&mut out, 0, w0);
    let ghost out_after_0 = out@;
    write_u64_le_32(&mut out, 8, w1);
    let ghost out_after_1 = out@;
    write_u64_le_32(&mut out, 16, w2);
    let ghost out_after_2 = out@;
    write_u64_le_32(&mut out, 24, w3);

    proof {
        assert(spec_u64_word_at(out_after_0, 0) == w0 as nat);
        assert(spec_u64_word_at(out_after_1, 0) == spec_u64_word_at(out_after_0, 0));
        assert(spec_u64_word_at(out_after_2, 0) == spec_u64_word_at(out_after_1, 0));
        assert(spec_u64_word_at(out@, 0) == spec_u64_word_at(out_after_2, 0));

        assert(spec_u64_word_at(out_after_1, 8) == w1 as nat);
        assert(spec_u64_word_at(out_after_2, 8) == spec_u64_word_at(out_after_1, 8));
        assert(spec_u64_word_at(out@, 8) == spec_u64_word_at(out_after_2, 8));

        assert(spec_u64_word_at(out_after_2, 16) == w2 as nat);
        assert(spec_u64_word_at(out@, 16) == spec_u64_word_at(out_after_2, 16));
        assert(spec_u64_word_at(out@, 24) == w3 as nat);

        lemma_le32_eq_u64x4(out@);
        assert((spec_le_bytes_prefix(out@, 32) as int) == spec_fe_val(&canonical_fe));
    }
    out
}

/// RFC 7748 §5 `decodeScalar25519` byte-level clamping (`s[0] &= 248`, `s[31] = (s[31] & 127) | 64`).
pub open spec fn spec_clamp_scalar_25519(s: Seq<u8>) -> Seq<u8> {
    s.update(0, s[0] & 248u8).update(31, (s[31] & 127u8) | 64u8)
}

/// Extract bit `bit_pos` (`0 <= bit_pos < 256`) from a 32-byte little-endian clamped scalar.
pub open spec fn spec_scalar_bit_25519(clamped: Seq<u8>, bit_pos: nat) -> nat {
    ((clamped[(bit_pos / 8) as int] >> ((bit_pos % 8) as u8)) & 1u8) as nat
}

/// RFC 7748 §5 `cswap` over canonical field values (`sw == 0` keeps `(x2, x3)`, else swaps).
pub open spec fn spec_x25519_cswap(x2: nat, x3: nat, sw: nat) -> (nat, nat) {
    if sw == 0 {
        (x2, x3)
    } else {
        (x3, x2)
    }
}

/// RFC 7748 §5 Montgomery differential addition-and-doubling ladder step modulo `2^255 - 19` (`a24 = 121665`).
#[verifier::opaque]
pub open spec fn spec_x25519_ladder_step(
    u: nat,
    x2: nat,
    z2: nat,
    x3: nat,
    z3: nat,
) -> (nat, nat, nat, nat) {
    let p = prime_25519() as nat;
    let a = (x2 + z2) % p;
    let aa = (a * a) % p;
    let b = (((x2 % p) + p - (z2 % p)) as nat) % p;
    let bb = (b * b) % p;
    let e = ((aa + p - bb) as nat) % p;
    let c = (x3 + z3) % p;
    let d = (((x3 % p) + p - (z3 % p)) as nat) % p;
    let da = (d * a) % p;
    let cb = (c * b) % p;
    let da_plus_cb = (da + cb) % p;
    let da_minus_cb = ((da + p - cb) as nat) % p;
    let nx3 = (da_plus_cb * da_plus_cb) % p;
    let nz3 = ((u % p) * ((da_minus_cb * da_minus_cb) % p)) % p;
    let nx2 = (aa * bb) % p;
    let nz2 = (e * ((aa + ((121665nat * e) % p)) % p)) % p;
    (nx2, nz2, nx3, nz3)
}

/// RFC 7748 §5 Montgomery ladder prefix after `steps_done` iterations (`bits 254` down to `255 - steps_done`),
/// returning `(x_2, z_2, x_3, z_3, swap)`.
#[verifier::opaque]
pub open spec fn spec_x25519_ladder(
    clamped: Seq<u8>,
    u: nat,
    steps_done: nat,
) -> (nat, nat, nat, nat, nat)
    decreases steps_done,
{
    let p = prime_25519() as nat;
    if steps_done == 0 || steps_done > 255 {
        (1, 0, u % p, 1, 0)
    } else {
        let prev_steps = (steps_done - 1) as nat;
        let (x2_0, z2_0, x3_0, z3_0, swap_0) = spec_x25519_ladder(clamped, u, prev_steps);
        let bit_pos = (254 - prev_steps) as nat;
        let kt = spec_scalar_bit_25519(clamped, bit_pos);
        let sw = if swap_0 == kt { 0nat } else { 1nat };
        let (x2_1, x3_1) = spec_x25519_cswap(x2_0, x3_0, sw);
        let (z2_1, z3_1) = spec_x25519_cswap(z2_0, z3_0, sw);
        let (nx2, nz2, nx3, nz3) = spec_x25519_ladder_step(u, x2_1, z2_1, x3_1, z3_1);
        (nx2, nz2, nx3, nz3, kt)
    }
}

/// Complete RFC 7748 §5 `X25519(k, u)` mathematical specification.
pub open spec fn spec_rfc7748_x25519(scalar: Seq<u8>, u_bytes: Seq<u8>) -> nat {
    let p = prime_25519() as nat;
    let clamped = spec_clamp_scalar_25519(scalar);
    let u = (spec_le_bytes_prefix(u_bytes.update(31, u_bytes[31] & 0x7fu8), 32)) % p;
    let (x2_raw, z2_raw, x3_raw, z3_raw, swap) = spec_x25519_ladder(clamped, u, 255);
    let (x2, _) = spec_x25519_cswap(x2_raw, x3_raw, swap);
    let (z2, _) = spec_x25519_cswap(z2_raw, z3_raw, swap);
    (x2 * spec_pow_mod_25519(z2, (p - 2) as nat)) % p
}

/// RFC 7748 §5 `X25519(k, u)` scalar multiplication.
#[verifier::rlimit(30)]
#[inline(never)]
/// @ct_contract(id = X25519, secret(scalar, u_coord))
pub fn x25519(scalar: &[u8; 32], u_coord: &[u8; 32]) -> (out: [u8; 32])
    ensures
        spec_le32_val(&out) < (prime_25519() as nat),
        spec_le32_val(&out) == spec_rfc7748_x25519(scalar@, u_coord@),
{
    let mut z = *scalar;
    z[0] = z[0] & 248;
    z[31] = (z[31] & 127) | 64;

    let x_1 = fe_from_bytes(u_coord);
    let mut a = fe_one();
    let mut b = x_1;
    let mut c = fe_zero();
    let mut d = fe_one();

    let ghost p_nat: nat = prime_25519() as nat;
    let ghost u_spec: nat = spec_fe_mod_p(&x_1);
    proof {
        reveal(spec_x25519_ladder);
        lemma_prime_25519_pos();
        assert(z@ =~= spec_clamp_scalar_25519(scalar@));
        vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&x_1), prime_25519());
        assert(u_spec == (spec_decode_u_coord(u_coord)) % p_nat);
        lemma_mod_p_small(0);
        lemma_mod_p_small(1);
        lemma_mod_p_small(u_spec as int);
        assert(spec_fe_mod_p(&a) == 1nat);
        assert(spec_fe_mod_p(&c) == 0nat);
        assert(spec_fe_mod_p(&b) == u_spec);
        assert(spec_fe_mod_p(&d) == 1nat);
        assert(u_spec % p_nat == u_spec);
    }

    let mut swap: u64 = 0;
    let mut step: usize = 0;
    while step < 255
        invariant
            0 <= step <= 255,
            swap <= 1,
            z@ == spec_clamp_scalar_25519(scalar@),
            p_nat == (prime_25519() as nat),
            u_spec == spec_fe_mod_p(&x_1),
            u_spec < p_nat,
            fe_bounded(&x_1, FE_RED_MAX),
            fe_bounded(&a, FE_RED_MAX),
            fe_bounded(&b, FE_RED_MAX),
            fe_bounded(&c, FE_RED_MAX),
            fe_bounded(&d, FE_RED_MAX),
            ({
                let (x2, z2, x3, z3, sw) = spec_x25519_ladder(z@, u_spec, step as nat);
                spec_fe_mod_p(&a) == x2
                    && spec_fe_mod_p(&c) == z2
                    && spec_fe_mod_p(&b) == x3
                    && spec_fe_mod_p(&d) == z3
                    && (swap as nat) == sw
            }),
        decreases 255 - step,
    {
        let ghost (x2_0, z2_0, x3_0, z3_0, sw_0) = spec_x25519_ladder(z@, u_spec, step as nat);
        let bit_pos = 254 - step;
        let byte_idx = bit_pos >> 3;
        let bit_shift = (bit_pos & 7) as u8;
        assert(
            byte_idx < 32
            && bit_shift < 8u8
            && byte_idx == bit_pos / 8usize
            && (bit_shift as usize) == bit_pos % 8usize
        ) by (bit_vector)
            requires
                bit_pos <= 254usize,
                byte_idx == (bit_pos >> 3usize),
                bit_shift == ((bit_pos & 7usize) as u8),
        ;
        let zb = z[byte_idx];
        let r_u8: u8 = (zb >> bit_shift) & 1;
        let r_bit: u64 = r_u8 as u64;
        let sw_arg: u64 = swap ^ r_bit;
        assert(
            r_bit <= 1u64
            && sw_arg <= 1u64
            && (swap == r_bit ==> sw_arg == 0u64)
            && (swap != r_bit ==> sw_arg == 1u64)
        ) by (bit_vector)
            requires
                swap <= 1u64,
                r_u8 == ((zb >> bit_shift) & 1u8),
                r_bit == (r_u8 as u64),
                sw_arg == (swap ^ r_bit),
        ;
        fe_cswap_inline(&mut a, &mut b, sw_arg);
        fe_cswap_inline(&mut c, &mut d, sw_arg);
        swap = r_bit;

        let ghost a_sw = a;
        let ghost b_sw = b;
        let ghost c_sw = c;
        let ghost d_sw = d;

        let e = fe_add(&a, &c);
        let a_minus_c = fe_sub(&a, &c);
        let cb = fe_add(&b, &d);
        let b_minus_d = fe_sub(&b, &d);

        let e_sq = fe_sq(&e);
        let a_minus_c_sq = fe_sq(&a_minus_c);
        let da = fe_mul(&b_minus_d, &e);
        let cb_mul = fe_mul(&cb, &a_minus_c);

        let da_plus_cb = fe_add(&da, &cb_mul);
        let da_minus_cb = fe_sub(&da, &cb_mul);

        b = fe_sq(&da_plus_cb);
        let da_minus_cb_sq = fe_sq(&da_minus_cb);
        d = fe_mul(&x_1, &da_minus_cb_sq);

        a = fe_mul(&e_sq, &a_minus_c_sq);
        let f = fe_sub(&e_sq, &a_minus_c_sq);
        let a24_f = fe_mul121665(&f);
        let inner = fe_add(&e_sq, &a24_f);
        c = fe_mul(&f, &inner);

        proof {
            reveal(spec_x25519_ladder_step);
            reveal(spec_x25519_ladder);
            lemma_prime_25519_pos();
            assert((byte_idx as int) == ((bit_pos as nat) / 8) as int);
            assert(bit_shift == ((bit_pos as nat) % 8) as u8);
            assert((r_bit as nat) == spec_scalar_bit_25519(z@, bit_pos as nat));
            let sw_nat: nat = if sw_0 == (r_bit as nat) { 0nat } else { 1nat };
            assert((sw_arg as nat) == sw_nat);
            let (x2_1, x3_1) = spec_x25519_cswap(x2_0, x3_0, sw_nat);
            let (z2_1, z3_1) = spec_x25519_cswap(z2_0, z3_0, sw_nat);
            assert(spec_fe_mod_p(&a_sw) == x2_1 && spec_fe_mod_p(&b_sw) == x3_1);
            assert(spec_fe_mod_p(&c_sw) == z2_1 && spec_fe_mod_p(&d_sw) == z3_1);
            vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&a_sw), prime_25519());
            vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&b_sw), prime_25519());
            vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&c_sw), prime_25519());
            vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&d_sw), prime_25519());
            lemma_mod_p_small(x2_1 as int);
            lemma_mod_p_small(z2_1 as int);
            lemma_mod_p_small(x3_1 as int);
            lemma_mod_p_small(z3_1 as int);
            lemma_mod_p_small(u_spec as int);

            lemma_fe_add_mod_p(&a_sw, &c_sw, &e);
            lemma_fe_sub_mod_p(&a_sw, &c_sw, &a_minus_c);
            lemma_fe_add_mod_p(&b_sw, &d_sw, &cb);
            lemma_fe_sub_mod_p(&b_sw, &d_sw, &b_minus_d);
            lemma_fe_sq_mod_p(&e, &e_sq);
            lemma_fe_sq_mod_p(&a_minus_c, &a_minus_c_sq);
            lemma_fe_mul_mod_p(&b_minus_d, &e, &da);
            lemma_fe_mul_mod_p(&cb, &a_minus_c, &cb_mul);
            lemma_fe_add_mod_p(&da, &cb_mul, &da_plus_cb);
            lemma_fe_sub_mod_p(&da, &cb_mul, &da_minus_cb);
            lemma_fe_sq_mod_p(&da_plus_cb, &b);
            lemma_fe_sq_mod_p(&da_minus_cb, &da_minus_cb_sq);
            lemma_fe_mul_mod_p(&x_1, &da_minus_cb_sq, &d);
            lemma_fe_mul_mod_p(&e_sq, &a_minus_c_sq, &a);
            lemma_fe_sub_mod_p(&e_sq, &a_minus_c_sq, &f);
            lemma_fe_mul121665_mod_p(&f, &a24_f);
            lemma_fe_add_mod_p(&e_sq, &a24_f, &inner);
            lemma_fe_mul_mod_p(&f, &inner, &c);

            let next_steps = (step + 1) as nat;
            assert(((next_steps - 1) as nat) == (step as nat));
            assert(((254 - (step as nat)) as nat) == (bit_pos as nat));
            assert(spec_x25519_ladder(z@, u_spec, next_steps)
                == (
                    spec_fe_mod_p(&a),
                    spec_fe_mod_p(&c),
                    spec_fe_mod_p(&b),
                    spec_fe_mod_p(&d),
                    swap as nat,
                ));
        }

        step += 1;
    }

    fe_cswap(&mut a, &mut b, swap);
    fe_cswap(&mut c, &mut d, swap);

    let ghost a_final = a;
    let ghost c_final = c;

    let mut c_inv = fe_invert(&c);
    let ghost c_inv_val = c_inv;
    let mut res = fe_mul(&a, &c_inv);
    let ghost res_val = res;
    let out = fe_to_bytes(&res);

    proof {
        lemma_prime_25519_pos();
        let (x2_raw, z2_raw, x3_raw, z3_raw, sw_raw) = spec_x25519_ladder(z@, u_spec, 255);
        let (x2, _) = spec_x25519_cswap(x2_raw, x3_raw, sw_raw);
        let (z2, _) = spec_x25519_cswap(z2_raw, z3_raw, sw_raw);
        assert(spec_fe_mod_p(&a_final) == x2);
        assert(spec_fe_mod_p(&c_final) == z2);
        vstd::arithmetic::div_mod::lemma_mod_bound(spec_fe_val(&c_inv_val), prime_25519());
        assert(((prime_25519() - 2) as nat) == ((p_nat - 2) as nat));
        assert(spec_fe_mod_p(&c_inv_val) == spec_pow_mod_25519(z2, (p_nat - 2) as nat));
        lemma_fe_mul_mod_p(&a_final, &c_inv_val, &res_val);
        assert(spec_fe_mod_p(&res_val) == spec_rfc7748_x25519(scalar@, u_coord@));
        assert(spec_le32_val(&out) == spec_fe_mod_p(&res_val));
    }

    zeroize_32(&mut z);
    zeroize_fe51(&mut a);
    zeroize_fe51(&mut b);
    zeroize_fe51(&mut c);
    zeroize_fe51(&mut d);
    zeroize_fe51(&mut c_inv);
    zeroize_fe51(&mut res);
    out
}

/// Compute the X25519 public key for `secret_scalar` (`X25519(secret_scalar, 9)`).
#[inline(never)]
/// @ct_contract(id = X25519Basepoint, secret(secret_scalar))
pub fn x25519_basepoint(secret_scalar: &[u8; 32]) -> (pub_key: [u8; 32])
    ensures
        spec_le32_val(&pub_key) < (prime_25519() as nat),
        spec_le32_val(&pub_key)
            == spec_rfc7748_x25519(
                secret_scalar@,
                seq![
                    9u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
                ],
            ),
{
    let mut base = [0u8; 32];
    base[0] = 9;
    proof {
        assert(base@
            =~= seq![
                9u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
            ]);
    }
    x25519(secret_scalar, &base)
}

} // verus!
