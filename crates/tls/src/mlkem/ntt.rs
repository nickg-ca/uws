//! ML-KEM-768 (FIPS 203) number-theoretic transform: `NTT` (Algorithm 9), `NTT^-1`
//! (Algorithm 10), `BaseCaseMultiply` (Algorithm 12) and `MultiplyNTTs` (Algorithm 11).
//!
//! The spec functions are line-by-line recursive transcriptions of the FIPS 203 pseudocode
//! (with `zeta^BitRev7(i)` and `zeta^(2 BitRev7(i) + 1)` computed from the definition), and
//! the exec loops are proven equal to them. Loop bounds and table indices are public; no
//! division, no branches on coefficients.

use vstd::prelude::*;

use crate::mlkem::field::*;

verus! {

// ---------------------------------------------------------------------------
// Spec: twiddle factors from the definition (zeta = 17)
// ---------------------------------------------------------------------------

/// `BitRev7(i)`: the 7-bit reversal of `i` (FIPS 203 Appendix A).
pub open spec fn spec_bitrev7(i: int) -> int {
    ((i / 1) % 2) * 64 + ((i / 2) % 2) * 32 + ((i / 4) % 2) * 16 + ((i / 8) % 2) * 8
        + ((i / 16) % 2) * 4 + ((i / 32) % 2) * 2 + ((i / 64) % 2)
}

/// `b^e mod q`.
pub open spec fn spec_pow_mod(b: int, e: nat) -> int
    decreases e,
{
    if e == 0 {
        1
    } else {
        (b * spec_pow_mod(b, (e - 1) as nat)) % 3329
    }
}

/// `zeta^BitRev7(i) mod q` with `zeta = 17`.
pub open spec fn spec_zeta(i: int) -> int {
    spec_pow_mod(17, spec_bitrev7(i) as nat)
}

/// `zeta^(2 BitRev7(i) + 1) mod q`.
pub open spec fn spec_gamma(i: int) -> int {
    spec_pow_mod(17, (2 * spec_bitrev7(i) + 1) as nat)
}

// ---------------------------------------------------------------------------
// Spec: Algorithm 9 (NTT)
// ---------------------------------------------------------------------------

/// Innermost loop of Algorithm 9 for `j in [j, end)`.
pub open spec fn spec_ntt_bfly(f: Seq<u16>, len: int, z: int, j: int, end: int) -> Seq<u16>
    decreases end - j,
{
    if j >= end {
        f
    } else {
        let t = spec_mul_q(z, f[j + len] as int);
        let a = f[j] as int;
        let f2 = f.update(j + len, spec_sub_q(a, t) as u16).update(j, spec_add_q(a, t) as u16);
        spec_ntt_bfly(f2, len, z, j + 1, end)
    }
}

/// Middle loop of Algorithm 9: `start` runs over `0, 2len, 4len, ...`; returns the updated `f`
/// and the final zeta index `i`.
pub open spec fn spec_ntt_blocks(f: Seq<u16>, len: int, i: int, start: int) -> (Seq<u16>, int)
    decreases (if start < 256 { 256 - start } else { 0int }),
{
    if start >= 256 || len <= 0 {
        (f, i)
    } else {
        let f2 = spec_ntt_bfly(f, len, spec_zeta(i), start, start + len);
        spec_ntt_blocks(f2, len, i + 1, start + 2 * len)
    }
}

/// Outer loop of Algorithm 9: `len = 128, 64, ..., 2`.
pub open spec fn spec_ntt_layers(f: Seq<u16>, len: int, i: int) -> Seq<u16>
    decreases len,
{
    if len < 2 {
        f
    } else {
        let r = spec_ntt_blocks(f, len, i, 0);
        spec_ntt_layers(r.0, len / 2, r.1)
    }
}

/// FIPS 203 Algorithm 9 `NTT(f)`.
pub open spec fn spec_ntt(f: Seq<u16>) -> Seq<u16> {
    spec_ntt_layers(f, 128, 1)
}

// ---------------------------------------------------------------------------
// Spec: Algorithm 10 (inverse NTT)
// ---------------------------------------------------------------------------

pub open spec fn spec_inv_bfly(f: Seq<u16>, len: int, z: int, j: int, end: int) -> Seq<u16>
    decreases end - j,
{
    if j >= end {
        f
    } else {
        let t = f[j] as int;
        let u = f[j + len] as int;
        let f2 = f.update(j, spec_add_q(t, u) as u16).update(
            j + len,
            spec_mul_q(z, spec_sub_q(u, t)) as u16,
        );
        spec_inv_bfly(f2, len, z, j + 1, end)
    }
}

/// Middle loop of Algorithm 10; the zeta index `i` counts down.
pub open spec fn spec_inv_blocks(f: Seq<u16>, len: int, i: int, start: int) -> (Seq<u16>, int)
    decreases (if start < 256 { 256 - start } else { 0int }),
{
    if start >= 256 || len <= 0 {
        (f, i)
    } else {
        let f2 = spec_inv_bfly(f, len, spec_zeta(i), start, start + len);
        spec_inv_blocks(f2, len, i - 1, start + 2 * len)
    }
}

/// Outer loop of Algorithm 10: `len = 2, 4, ..., 128`.
pub open spec fn spec_inv_layers(f: Seq<u16>, len: int, i: int) -> Seq<u16>
    decreases 256 - len,
{
    if len > 128 || len < 2 {
        f
    } else {
        let r = spec_inv_blocks(f, len, i, 0);
        spec_inv_layers(r.0, 2 * len, r.1)
    }
}

/// FIPS 203 Algorithm 10 `NTT^-1(f)` (final scaling by `128^-1 = 3303 mod q`).
pub open spec fn spec_inv_ntt(f: Seq<u16>) -> Seq<u16> {
    let g = spec_inv_layers(f, 2, 127);
    Seq::new(256, |k: int| spec_mul_q(g[k] as int, 3303) as u16)
}

// ---------------------------------------------------------------------------
// Spec: Algorithms 11 and 12 (multiplication in T_q)
// ---------------------------------------------------------------------------

/// `c0` of Algorithm 12: `a0 b0 + a1 b1 gamma mod q`.
pub open spec fn spec_bcm_c0(a0: int, a1: int, b0: int, b1: int, g: int) -> int {
    (a0 * b0 + a1 * b1 * g) % 3329
}

/// `c1` of Algorithm 12: `a0 b1 + a1 b0 mod q`.
pub open spec fn spec_bcm_c1(a0: int, a1: int, b0: int, b1: int) -> int {
    (a0 * b1 + a1 * b0) % 3329
}

/// FIPS 203 Algorithm 11 `MultiplyNTTs(f, g)`.
pub open spec fn spec_multiply_ntts(f: Seq<u16>, g: Seq<u16>) -> Seq<u16> {
    Seq::new(
        256,
        |k: int|
            if k % 2 == 0 {
                spec_bcm_c0(f[k] as int, f[k + 1] as int, g[k] as int, g[k + 1] as int, spec_gamma(k / 2))
                    as u16
            } else {
                spec_bcm_c1(f[k - 1] as int, f[k] as int, g[k - 1] as int, g[k] as int) as u16
            },
    )
}

// ---------------------------------------------------------------------------
// Twiddle tables and their proofs against the definition
// ---------------------------------------------------------------------------

/// `ZETAS[i] = 17^BitRev7(i) mod q` (FIPS 203 Appendix A).
pub const ZETAS: [u16; 128] = [
    1, 1729, 2580, 3289, 2642, 630, 1897, 848,
    1062, 1919, 193, 797, 2786, 3260, 569, 1746,
    296, 2447, 1339, 1476, 3046, 56, 2240, 1333,
    1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
    289, 331, 3253, 1756, 1197, 2304, 2277, 2055,
    650, 1977, 2513, 632, 2865, 33, 1320, 1915,
    2319, 1435, 807, 452, 1438, 2868, 1534, 2402,
    2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
    17, 2761, 583, 2649, 1637, 723, 2288, 1100,
    1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
    1703, 1651, 2789, 1789, 1847, 952, 1461, 2687,
    939, 2308, 2437, 2388, 733, 2337, 268, 641,
    1584, 2298, 2037, 3220, 375, 2549, 2090, 1645,
    1063, 319, 2773, 757, 2099, 561, 2466, 2594,
    2804, 1092, 403, 1026, 1143, 2150, 2775, 886,
    1722, 1212, 1874, 1029, 2110, 2935, 885, 2154,
];

/// Low byte (`ZETAS[i] & 0xff`) for `scale: 1` constant-time loads in x86-64.
pub const ZETAS_LO: [u8; 128] = [
    1, 193, 20, 217, 82, 118, 105, 80,
    38, 127, 193, 29, 226, 188, 57, 210,
    40, 143, 59, 196, 230, 56, 192, 53,
    146, 46, 23, 66, 89, 63, 182, 53,
    33, 75, 181, 220, 173, 0, 229, 7,
    138, 185, 209, 120, 49, 33, 40, 123,
    15, 155, 39, 196, 158, 52, 254, 98,
    87, 57, 201, 136, 170, 38, 203, 142,
    17, 201, 71, 89, 101, 211, 240, 76,
    129, 102, 209, 233, 244, 108, 199, 234,
    167, 115, 229, 253, 55, 184, 181, 127,
    171, 4, 133, 84, 221, 33, 12, 129,
    48, 250, 245, 148, 119, 245, 42, 109,
    39, 63, 213, 245, 51, 49, 162, 34,
    244, 68, 147, 2, 119, 102, 215, 118,
    186, 188, 82, 5, 62, 119, 117, 106,
];

/// High byte (`ZETAS[i] >> 8`) for `scale: 1` constant-time loads in x86-64.
pub const ZETAS_HI: [u8; 128] = [
    0, 6, 10, 12, 10, 2, 7, 3,
    4, 7, 0, 3, 10, 12, 2, 6,
    1, 9, 5, 5, 11, 0, 8, 5,
    5, 8, 2, 11, 9, 11, 7, 3,
    1, 1, 12, 6, 4, 9, 8, 8,
    2, 7, 9, 2, 11, 0, 5, 7,
    9, 5, 3, 1, 5, 11, 5, 9,
    10, 10, 5, 2, 9, 12, 4, 3,
    0, 10, 2, 10, 6, 2, 8, 4,
    5, 10, 12, 0, 2, 8, 11, 11,
    6, 6, 10, 6, 7, 3, 5, 10,
    3, 9, 9, 9, 2, 9, 1, 2,
    6, 8, 7, 12, 1, 9, 8, 6,
    4, 1, 10, 2, 8, 2, 9, 10,
    10, 4, 1, 4, 4, 8, 10, 3,
    6, 4, 7, 4, 8, 11, 3, 8,
];

spec fn spec_check_zeta_bytes(n: int) -> bool
    decreases n,
{
    if n <= 0 {
        true
    } else {
        let k = n - 1;
        (ZETAS_LO@[k] as int) + (ZETAS_HI@[k] as int) * 256 == (ZETAS@[k] as int)
            && spec_check_zeta_bytes(k)
    }
}

proof fn lemma_zeta_bytes_extract(n: int, k: int)
    requires
        0 <= k < n <= 128,
        spec_check_zeta_bytes(n),
    ensures
        (ZETAS_LO@[k] as int) + (ZETAS_HI@[k] as int) * 256 == (ZETAS@[k] as int),
    decreases n,
{
    if k < n - 1 {
        lemma_zeta_bytes_extract(n - 1, k);
    }
}

proof fn lemma_zeta_bytes(k: int)
    requires
        0 <= k < 128,
    ensures
        (ZETAS_LO@[k] as int) + (ZETAS_HI@[k] as int) * 256 == (ZETAS@[k] as int),
{
    assert(spec_check_zeta_bytes(128)) by (compute_only);
    lemma_zeta_bytes_extract(128, k);
}

/// `GAMMAS[i] = 17^(2 BitRev7(i) + 1) mod q` (FIPS 203 Appendix A).
pub const GAMMAS: [u16; 128] = [
    17, 3312, 2761, 568, 583, 2746, 2649, 680,
    1637, 1692, 723, 2606, 2288, 1041, 1100, 2229,
    1409, 1920, 2662, 667, 3281, 48, 233, 3096,
    756, 2573, 2156, 1173, 3015, 314, 3050, 279,
    1703, 1626, 1651, 1678, 2789, 540, 1789, 1540,
    1847, 1482, 952, 2377, 1461, 1868, 2687, 642,
    939, 2390, 2308, 1021, 2437, 892, 2388, 941,
    733, 2596, 2337, 992, 268, 3061, 641, 2688,
    1584, 1745, 2298, 1031, 2037, 1292, 3220, 109,
    375, 2954, 2549, 780, 2090, 1239, 1645, 1684,
    1063, 2266, 319, 3010, 2773, 556, 757, 2572,
    2099, 1230, 561, 2768, 2466, 863, 2594, 735,
    2804, 525, 1092, 2237, 403, 2926, 1026, 2303,
    1143, 2186, 2150, 1179, 2775, 554, 886, 2443,
    1722, 1607, 1212, 2117, 1874, 1455, 1029, 2300,
    2110, 1219, 2935, 394, 885, 2444, 2154, 1175,
];

proof fn lemma_zeta_tab(k: int)
    requires
        0 <= k < 128,
    ensures
        ZETAS@[k] as int == spec_zeta(k),
        ZETAS@[k] < 3329,
{
    if k == 0 {
        assert(ZETAS@[0] as int == spec_zeta(0)) by (compute_only);
        assert(ZETAS@[0] < 3329) by (compute_only);
    }
    else if k == 1 {
        assert(ZETAS@[1] as int == spec_zeta(1)) by (compute_only);
        assert(ZETAS@[1] < 3329) by (compute_only);
    }
    else if k == 2 {
        assert(ZETAS@[2] as int == spec_zeta(2)) by (compute_only);
        assert(ZETAS@[2] < 3329) by (compute_only);
    }
    else if k == 3 {
        assert(ZETAS@[3] as int == spec_zeta(3)) by (compute_only);
        assert(ZETAS@[3] < 3329) by (compute_only);
    }
    else if k == 4 {
        assert(ZETAS@[4] as int == spec_zeta(4)) by (compute_only);
        assert(ZETAS@[4] < 3329) by (compute_only);
    }
    else if k == 5 {
        assert(ZETAS@[5] as int == spec_zeta(5)) by (compute_only);
        assert(ZETAS@[5] < 3329) by (compute_only);
    }
    else if k == 6 {
        assert(ZETAS@[6] as int == spec_zeta(6)) by (compute_only);
        assert(ZETAS@[6] < 3329) by (compute_only);
    }
    else if k == 7 {
        assert(ZETAS@[7] as int == spec_zeta(7)) by (compute_only);
        assert(ZETAS@[7] < 3329) by (compute_only);
    }
    else if k == 8 {
        assert(ZETAS@[8] as int == spec_zeta(8)) by (compute_only);
        assert(ZETAS@[8] < 3329) by (compute_only);
    }
    else if k == 9 {
        assert(ZETAS@[9] as int == spec_zeta(9)) by (compute_only);
        assert(ZETAS@[9] < 3329) by (compute_only);
    }
    else if k == 10 {
        assert(ZETAS@[10] as int == spec_zeta(10)) by (compute_only);
        assert(ZETAS@[10] < 3329) by (compute_only);
    }
    else if k == 11 {
        assert(ZETAS@[11] as int == spec_zeta(11)) by (compute_only);
        assert(ZETAS@[11] < 3329) by (compute_only);
    }
    else if k == 12 {
        assert(ZETAS@[12] as int == spec_zeta(12)) by (compute_only);
        assert(ZETAS@[12] < 3329) by (compute_only);
    }
    else if k == 13 {
        assert(ZETAS@[13] as int == spec_zeta(13)) by (compute_only);
        assert(ZETAS@[13] < 3329) by (compute_only);
    }
    else if k == 14 {
        assert(ZETAS@[14] as int == spec_zeta(14)) by (compute_only);
        assert(ZETAS@[14] < 3329) by (compute_only);
    }
    else if k == 15 {
        assert(ZETAS@[15] as int == spec_zeta(15)) by (compute_only);
        assert(ZETAS@[15] < 3329) by (compute_only);
    }
    else if k == 16 {
        assert(ZETAS@[16] as int == spec_zeta(16)) by (compute_only);
        assert(ZETAS@[16] < 3329) by (compute_only);
    }
    else if k == 17 {
        assert(ZETAS@[17] as int == spec_zeta(17)) by (compute_only);
        assert(ZETAS@[17] < 3329) by (compute_only);
    }
    else if k == 18 {
        assert(ZETAS@[18] as int == spec_zeta(18)) by (compute_only);
        assert(ZETAS@[18] < 3329) by (compute_only);
    }
    else if k == 19 {
        assert(ZETAS@[19] as int == spec_zeta(19)) by (compute_only);
        assert(ZETAS@[19] < 3329) by (compute_only);
    }
    else if k == 20 {
        assert(ZETAS@[20] as int == spec_zeta(20)) by (compute_only);
        assert(ZETAS@[20] < 3329) by (compute_only);
    }
    else if k == 21 {
        assert(ZETAS@[21] as int == spec_zeta(21)) by (compute_only);
        assert(ZETAS@[21] < 3329) by (compute_only);
    }
    else if k == 22 {
        assert(ZETAS@[22] as int == spec_zeta(22)) by (compute_only);
        assert(ZETAS@[22] < 3329) by (compute_only);
    }
    else if k == 23 {
        assert(ZETAS@[23] as int == spec_zeta(23)) by (compute_only);
        assert(ZETAS@[23] < 3329) by (compute_only);
    }
    else if k == 24 {
        assert(ZETAS@[24] as int == spec_zeta(24)) by (compute_only);
        assert(ZETAS@[24] < 3329) by (compute_only);
    }
    else if k == 25 {
        assert(ZETAS@[25] as int == spec_zeta(25)) by (compute_only);
        assert(ZETAS@[25] < 3329) by (compute_only);
    }
    else if k == 26 {
        assert(ZETAS@[26] as int == spec_zeta(26)) by (compute_only);
        assert(ZETAS@[26] < 3329) by (compute_only);
    }
    else if k == 27 {
        assert(ZETAS@[27] as int == spec_zeta(27)) by (compute_only);
        assert(ZETAS@[27] < 3329) by (compute_only);
    }
    else if k == 28 {
        assert(ZETAS@[28] as int == spec_zeta(28)) by (compute_only);
        assert(ZETAS@[28] < 3329) by (compute_only);
    }
    else if k == 29 {
        assert(ZETAS@[29] as int == spec_zeta(29)) by (compute_only);
        assert(ZETAS@[29] < 3329) by (compute_only);
    }
    else if k == 30 {
        assert(ZETAS@[30] as int == spec_zeta(30)) by (compute_only);
        assert(ZETAS@[30] < 3329) by (compute_only);
    }
    else if k == 31 {
        assert(ZETAS@[31] as int == spec_zeta(31)) by (compute_only);
        assert(ZETAS@[31] < 3329) by (compute_only);
    }
    else if k == 32 {
        assert(ZETAS@[32] as int == spec_zeta(32)) by (compute_only);
        assert(ZETAS@[32] < 3329) by (compute_only);
    }
    else if k == 33 {
        assert(ZETAS@[33] as int == spec_zeta(33)) by (compute_only);
        assert(ZETAS@[33] < 3329) by (compute_only);
    }
    else if k == 34 {
        assert(ZETAS@[34] as int == spec_zeta(34)) by (compute_only);
        assert(ZETAS@[34] < 3329) by (compute_only);
    }
    else if k == 35 {
        assert(ZETAS@[35] as int == spec_zeta(35)) by (compute_only);
        assert(ZETAS@[35] < 3329) by (compute_only);
    }
    else if k == 36 {
        assert(ZETAS@[36] as int == spec_zeta(36)) by (compute_only);
        assert(ZETAS@[36] < 3329) by (compute_only);
    }
    else if k == 37 {
        assert(ZETAS@[37] as int == spec_zeta(37)) by (compute_only);
        assert(ZETAS@[37] < 3329) by (compute_only);
    }
    else if k == 38 {
        assert(ZETAS@[38] as int == spec_zeta(38)) by (compute_only);
        assert(ZETAS@[38] < 3329) by (compute_only);
    }
    else if k == 39 {
        assert(ZETAS@[39] as int == spec_zeta(39)) by (compute_only);
        assert(ZETAS@[39] < 3329) by (compute_only);
    }
    else if k == 40 {
        assert(ZETAS@[40] as int == spec_zeta(40)) by (compute_only);
        assert(ZETAS@[40] < 3329) by (compute_only);
    }
    else if k == 41 {
        assert(ZETAS@[41] as int == spec_zeta(41)) by (compute_only);
        assert(ZETAS@[41] < 3329) by (compute_only);
    }
    else if k == 42 {
        assert(ZETAS@[42] as int == spec_zeta(42)) by (compute_only);
        assert(ZETAS@[42] < 3329) by (compute_only);
    }
    else if k == 43 {
        assert(ZETAS@[43] as int == spec_zeta(43)) by (compute_only);
        assert(ZETAS@[43] < 3329) by (compute_only);
    }
    else if k == 44 {
        assert(ZETAS@[44] as int == spec_zeta(44)) by (compute_only);
        assert(ZETAS@[44] < 3329) by (compute_only);
    }
    else if k == 45 {
        assert(ZETAS@[45] as int == spec_zeta(45)) by (compute_only);
        assert(ZETAS@[45] < 3329) by (compute_only);
    }
    else if k == 46 {
        assert(ZETAS@[46] as int == spec_zeta(46)) by (compute_only);
        assert(ZETAS@[46] < 3329) by (compute_only);
    }
    else if k == 47 {
        assert(ZETAS@[47] as int == spec_zeta(47)) by (compute_only);
        assert(ZETAS@[47] < 3329) by (compute_only);
    }
    else if k == 48 {
        assert(ZETAS@[48] as int == spec_zeta(48)) by (compute_only);
        assert(ZETAS@[48] < 3329) by (compute_only);
    }
    else if k == 49 {
        assert(ZETAS@[49] as int == spec_zeta(49)) by (compute_only);
        assert(ZETAS@[49] < 3329) by (compute_only);
    }
    else if k == 50 {
        assert(ZETAS@[50] as int == spec_zeta(50)) by (compute_only);
        assert(ZETAS@[50] < 3329) by (compute_only);
    }
    else if k == 51 {
        assert(ZETAS@[51] as int == spec_zeta(51)) by (compute_only);
        assert(ZETAS@[51] < 3329) by (compute_only);
    }
    else if k == 52 {
        assert(ZETAS@[52] as int == spec_zeta(52)) by (compute_only);
        assert(ZETAS@[52] < 3329) by (compute_only);
    }
    else if k == 53 {
        assert(ZETAS@[53] as int == spec_zeta(53)) by (compute_only);
        assert(ZETAS@[53] < 3329) by (compute_only);
    }
    else if k == 54 {
        assert(ZETAS@[54] as int == spec_zeta(54)) by (compute_only);
        assert(ZETAS@[54] < 3329) by (compute_only);
    }
    else if k == 55 {
        assert(ZETAS@[55] as int == spec_zeta(55)) by (compute_only);
        assert(ZETAS@[55] < 3329) by (compute_only);
    }
    else if k == 56 {
        assert(ZETAS@[56] as int == spec_zeta(56)) by (compute_only);
        assert(ZETAS@[56] < 3329) by (compute_only);
    }
    else if k == 57 {
        assert(ZETAS@[57] as int == spec_zeta(57)) by (compute_only);
        assert(ZETAS@[57] < 3329) by (compute_only);
    }
    else if k == 58 {
        assert(ZETAS@[58] as int == spec_zeta(58)) by (compute_only);
        assert(ZETAS@[58] < 3329) by (compute_only);
    }
    else if k == 59 {
        assert(ZETAS@[59] as int == spec_zeta(59)) by (compute_only);
        assert(ZETAS@[59] < 3329) by (compute_only);
    }
    else if k == 60 {
        assert(ZETAS@[60] as int == spec_zeta(60)) by (compute_only);
        assert(ZETAS@[60] < 3329) by (compute_only);
    }
    else if k == 61 {
        assert(ZETAS@[61] as int == spec_zeta(61)) by (compute_only);
        assert(ZETAS@[61] < 3329) by (compute_only);
    }
    else if k == 62 {
        assert(ZETAS@[62] as int == spec_zeta(62)) by (compute_only);
        assert(ZETAS@[62] < 3329) by (compute_only);
    }
    else if k == 63 {
        assert(ZETAS@[63] as int == spec_zeta(63)) by (compute_only);
        assert(ZETAS@[63] < 3329) by (compute_only);
    }
    else if k == 64 {
        assert(ZETAS@[64] as int == spec_zeta(64)) by (compute_only);
        assert(ZETAS@[64] < 3329) by (compute_only);
    }
    else if k == 65 {
        assert(ZETAS@[65] as int == spec_zeta(65)) by (compute_only);
        assert(ZETAS@[65] < 3329) by (compute_only);
    }
    else if k == 66 {
        assert(ZETAS@[66] as int == spec_zeta(66)) by (compute_only);
        assert(ZETAS@[66] < 3329) by (compute_only);
    }
    else if k == 67 {
        assert(ZETAS@[67] as int == spec_zeta(67)) by (compute_only);
        assert(ZETAS@[67] < 3329) by (compute_only);
    }
    else if k == 68 {
        assert(ZETAS@[68] as int == spec_zeta(68)) by (compute_only);
        assert(ZETAS@[68] < 3329) by (compute_only);
    }
    else if k == 69 {
        assert(ZETAS@[69] as int == spec_zeta(69)) by (compute_only);
        assert(ZETAS@[69] < 3329) by (compute_only);
    }
    else if k == 70 {
        assert(ZETAS@[70] as int == spec_zeta(70)) by (compute_only);
        assert(ZETAS@[70] < 3329) by (compute_only);
    }
    else if k == 71 {
        assert(ZETAS@[71] as int == spec_zeta(71)) by (compute_only);
        assert(ZETAS@[71] < 3329) by (compute_only);
    }
    else if k == 72 {
        assert(ZETAS@[72] as int == spec_zeta(72)) by (compute_only);
        assert(ZETAS@[72] < 3329) by (compute_only);
    }
    else if k == 73 {
        assert(ZETAS@[73] as int == spec_zeta(73)) by (compute_only);
        assert(ZETAS@[73] < 3329) by (compute_only);
    }
    else if k == 74 {
        assert(ZETAS@[74] as int == spec_zeta(74)) by (compute_only);
        assert(ZETAS@[74] < 3329) by (compute_only);
    }
    else if k == 75 {
        assert(ZETAS@[75] as int == spec_zeta(75)) by (compute_only);
        assert(ZETAS@[75] < 3329) by (compute_only);
    }
    else if k == 76 {
        assert(ZETAS@[76] as int == spec_zeta(76)) by (compute_only);
        assert(ZETAS@[76] < 3329) by (compute_only);
    }
    else if k == 77 {
        assert(ZETAS@[77] as int == spec_zeta(77)) by (compute_only);
        assert(ZETAS@[77] < 3329) by (compute_only);
    }
    else if k == 78 {
        assert(ZETAS@[78] as int == spec_zeta(78)) by (compute_only);
        assert(ZETAS@[78] < 3329) by (compute_only);
    }
    else if k == 79 {
        assert(ZETAS@[79] as int == spec_zeta(79)) by (compute_only);
        assert(ZETAS@[79] < 3329) by (compute_only);
    }
    else if k == 80 {
        assert(ZETAS@[80] as int == spec_zeta(80)) by (compute_only);
        assert(ZETAS@[80] < 3329) by (compute_only);
    }
    else if k == 81 {
        assert(ZETAS@[81] as int == spec_zeta(81)) by (compute_only);
        assert(ZETAS@[81] < 3329) by (compute_only);
    }
    else if k == 82 {
        assert(ZETAS@[82] as int == spec_zeta(82)) by (compute_only);
        assert(ZETAS@[82] < 3329) by (compute_only);
    }
    else if k == 83 {
        assert(ZETAS@[83] as int == spec_zeta(83)) by (compute_only);
        assert(ZETAS@[83] < 3329) by (compute_only);
    }
    else if k == 84 {
        assert(ZETAS@[84] as int == spec_zeta(84)) by (compute_only);
        assert(ZETAS@[84] < 3329) by (compute_only);
    }
    else if k == 85 {
        assert(ZETAS@[85] as int == spec_zeta(85)) by (compute_only);
        assert(ZETAS@[85] < 3329) by (compute_only);
    }
    else if k == 86 {
        assert(ZETAS@[86] as int == spec_zeta(86)) by (compute_only);
        assert(ZETAS@[86] < 3329) by (compute_only);
    }
    else if k == 87 {
        assert(ZETAS@[87] as int == spec_zeta(87)) by (compute_only);
        assert(ZETAS@[87] < 3329) by (compute_only);
    }
    else if k == 88 {
        assert(ZETAS@[88] as int == spec_zeta(88)) by (compute_only);
        assert(ZETAS@[88] < 3329) by (compute_only);
    }
    else if k == 89 {
        assert(ZETAS@[89] as int == spec_zeta(89)) by (compute_only);
        assert(ZETAS@[89] < 3329) by (compute_only);
    }
    else if k == 90 {
        assert(ZETAS@[90] as int == spec_zeta(90)) by (compute_only);
        assert(ZETAS@[90] < 3329) by (compute_only);
    }
    else if k == 91 {
        assert(ZETAS@[91] as int == spec_zeta(91)) by (compute_only);
        assert(ZETAS@[91] < 3329) by (compute_only);
    }
    else if k == 92 {
        assert(ZETAS@[92] as int == spec_zeta(92)) by (compute_only);
        assert(ZETAS@[92] < 3329) by (compute_only);
    }
    else if k == 93 {
        assert(ZETAS@[93] as int == spec_zeta(93)) by (compute_only);
        assert(ZETAS@[93] < 3329) by (compute_only);
    }
    else if k == 94 {
        assert(ZETAS@[94] as int == spec_zeta(94)) by (compute_only);
        assert(ZETAS@[94] < 3329) by (compute_only);
    }
    else if k == 95 {
        assert(ZETAS@[95] as int == spec_zeta(95)) by (compute_only);
        assert(ZETAS@[95] < 3329) by (compute_only);
    }
    else if k == 96 {
        assert(ZETAS@[96] as int == spec_zeta(96)) by (compute_only);
        assert(ZETAS@[96] < 3329) by (compute_only);
    }
    else if k == 97 {
        assert(ZETAS@[97] as int == spec_zeta(97)) by (compute_only);
        assert(ZETAS@[97] < 3329) by (compute_only);
    }
    else if k == 98 {
        assert(ZETAS@[98] as int == spec_zeta(98)) by (compute_only);
        assert(ZETAS@[98] < 3329) by (compute_only);
    }
    else if k == 99 {
        assert(ZETAS@[99] as int == spec_zeta(99)) by (compute_only);
        assert(ZETAS@[99] < 3329) by (compute_only);
    }
    else if k == 100 {
        assert(ZETAS@[100] as int == spec_zeta(100)) by (compute_only);
        assert(ZETAS@[100] < 3329) by (compute_only);
    }
    else if k == 101 {
        assert(ZETAS@[101] as int == spec_zeta(101)) by (compute_only);
        assert(ZETAS@[101] < 3329) by (compute_only);
    }
    else if k == 102 {
        assert(ZETAS@[102] as int == spec_zeta(102)) by (compute_only);
        assert(ZETAS@[102] < 3329) by (compute_only);
    }
    else if k == 103 {
        assert(ZETAS@[103] as int == spec_zeta(103)) by (compute_only);
        assert(ZETAS@[103] < 3329) by (compute_only);
    }
    else if k == 104 {
        assert(ZETAS@[104] as int == spec_zeta(104)) by (compute_only);
        assert(ZETAS@[104] < 3329) by (compute_only);
    }
    else if k == 105 {
        assert(ZETAS@[105] as int == spec_zeta(105)) by (compute_only);
        assert(ZETAS@[105] < 3329) by (compute_only);
    }
    else if k == 106 {
        assert(ZETAS@[106] as int == spec_zeta(106)) by (compute_only);
        assert(ZETAS@[106] < 3329) by (compute_only);
    }
    else if k == 107 {
        assert(ZETAS@[107] as int == spec_zeta(107)) by (compute_only);
        assert(ZETAS@[107] < 3329) by (compute_only);
    }
    else if k == 108 {
        assert(ZETAS@[108] as int == spec_zeta(108)) by (compute_only);
        assert(ZETAS@[108] < 3329) by (compute_only);
    }
    else if k == 109 {
        assert(ZETAS@[109] as int == spec_zeta(109)) by (compute_only);
        assert(ZETAS@[109] < 3329) by (compute_only);
    }
    else if k == 110 {
        assert(ZETAS@[110] as int == spec_zeta(110)) by (compute_only);
        assert(ZETAS@[110] < 3329) by (compute_only);
    }
    else if k == 111 {
        assert(ZETAS@[111] as int == spec_zeta(111)) by (compute_only);
        assert(ZETAS@[111] < 3329) by (compute_only);
    }
    else if k == 112 {
        assert(ZETAS@[112] as int == spec_zeta(112)) by (compute_only);
        assert(ZETAS@[112] < 3329) by (compute_only);
    }
    else if k == 113 {
        assert(ZETAS@[113] as int == spec_zeta(113)) by (compute_only);
        assert(ZETAS@[113] < 3329) by (compute_only);
    }
    else if k == 114 {
        assert(ZETAS@[114] as int == spec_zeta(114)) by (compute_only);
        assert(ZETAS@[114] < 3329) by (compute_only);
    }
    else if k == 115 {
        assert(ZETAS@[115] as int == spec_zeta(115)) by (compute_only);
        assert(ZETAS@[115] < 3329) by (compute_only);
    }
    else if k == 116 {
        assert(ZETAS@[116] as int == spec_zeta(116)) by (compute_only);
        assert(ZETAS@[116] < 3329) by (compute_only);
    }
    else if k == 117 {
        assert(ZETAS@[117] as int == spec_zeta(117)) by (compute_only);
        assert(ZETAS@[117] < 3329) by (compute_only);
    }
    else if k == 118 {
        assert(ZETAS@[118] as int == spec_zeta(118)) by (compute_only);
        assert(ZETAS@[118] < 3329) by (compute_only);
    }
    else if k == 119 {
        assert(ZETAS@[119] as int == spec_zeta(119)) by (compute_only);
        assert(ZETAS@[119] < 3329) by (compute_only);
    }
    else if k == 120 {
        assert(ZETAS@[120] as int == spec_zeta(120)) by (compute_only);
        assert(ZETAS@[120] < 3329) by (compute_only);
    }
    else if k == 121 {
        assert(ZETAS@[121] as int == spec_zeta(121)) by (compute_only);
        assert(ZETAS@[121] < 3329) by (compute_only);
    }
    else if k == 122 {
        assert(ZETAS@[122] as int == spec_zeta(122)) by (compute_only);
        assert(ZETAS@[122] < 3329) by (compute_only);
    }
    else if k == 123 {
        assert(ZETAS@[123] as int == spec_zeta(123)) by (compute_only);
        assert(ZETAS@[123] < 3329) by (compute_only);
    }
    else if k == 124 {
        assert(ZETAS@[124] as int == spec_zeta(124)) by (compute_only);
        assert(ZETAS@[124] < 3329) by (compute_only);
    }
    else if k == 125 {
        assert(ZETAS@[125] as int == spec_zeta(125)) by (compute_only);
        assert(ZETAS@[125] < 3329) by (compute_only);
    }
    else if k == 126 {
        assert(ZETAS@[126] as int == spec_zeta(126)) by (compute_only);
        assert(ZETAS@[126] < 3329) by (compute_only);
    }
    else if k == 127 {
        assert(ZETAS@[127] as int == spec_zeta(127)) by (compute_only);
        assert(ZETAS@[127] < 3329) by (compute_only);
    }
    else {
        assert(false);
    }
}

proof fn lemma_gamma_tab(k: int)
    requires
        0 <= k < 128,
    ensures
        GAMMAS@[k] as int == spec_gamma(k),
        GAMMAS@[k] < 3329,
{
    if k == 0 {
        assert(GAMMAS@[0] as int == spec_gamma(0)) by (compute_only);
        assert(GAMMAS@[0] < 3329) by (compute_only);
    }
    else if k == 1 {
        assert(GAMMAS@[1] as int == spec_gamma(1)) by (compute_only);
        assert(GAMMAS@[1] < 3329) by (compute_only);
    }
    else if k == 2 {
        assert(GAMMAS@[2] as int == spec_gamma(2)) by (compute_only);
        assert(GAMMAS@[2] < 3329) by (compute_only);
    }
    else if k == 3 {
        assert(GAMMAS@[3] as int == spec_gamma(3)) by (compute_only);
        assert(GAMMAS@[3] < 3329) by (compute_only);
    }
    else if k == 4 {
        assert(GAMMAS@[4] as int == spec_gamma(4)) by (compute_only);
        assert(GAMMAS@[4] < 3329) by (compute_only);
    }
    else if k == 5 {
        assert(GAMMAS@[5] as int == spec_gamma(5)) by (compute_only);
        assert(GAMMAS@[5] < 3329) by (compute_only);
    }
    else if k == 6 {
        assert(GAMMAS@[6] as int == spec_gamma(6)) by (compute_only);
        assert(GAMMAS@[6] < 3329) by (compute_only);
    }
    else if k == 7 {
        assert(GAMMAS@[7] as int == spec_gamma(7)) by (compute_only);
        assert(GAMMAS@[7] < 3329) by (compute_only);
    }
    else if k == 8 {
        assert(GAMMAS@[8] as int == spec_gamma(8)) by (compute_only);
        assert(GAMMAS@[8] < 3329) by (compute_only);
    }
    else if k == 9 {
        assert(GAMMAS@[9] as int == spec_gamma(9)) by (compute_only);
        assert(GAMMAS@[9] < 3329) by (compute_only);
    }
    else if k == 10 {
        assert(GAMMAS@[10] as int == spec_gamma(10)) by (compute_only);
        assert(GAMMAS@[10] < 3329) by (compute_only);
    }
    else if k == 11 {
        assert(GAMMAS@[11] as int == spec_gamma(11)) by (compute_only);
        assert(GAMMAS@[11] < 3329) by (compute_only);
    }
    else if k == 12 {
        assert(GAMMAS@[12] as int == spec_gamma(12)) by (compute_only);
        assert(GAMMAS@[12] < 3329) by (compute_only);
    }
    else if k == 13 {
        assert(GAMMAS@[13] as int == spec_gamma(13)) by (compute_only);
        assert(GAMMAS@[13] < 3329) by (compute_only);
    }
    else if k == 14 {
        assert(GAMMAS@[14] as int == spec_gamma(14)) by (compute_only);
        assert(GAMMAS@[14] < 3329) by (compute_only);
    }
    else if k == 15 {
        assert(GAMMAS@[15] as int == spec_gamma(15)) by (compute_only);
        assert(GAMMAS@[15] < 3329) by (compute_only);
    }
    else if k == 16 {
        assert(GAMMAS@[16] as int == spec_gamma(16)) by (compute_only);
        assert(GAMMAS@[16] < 3329) by (compute_only);
    }
    else if k == 17 {
        assert(GAMMAS@[17] as int == spec_gamma(17)) by (compute_only);
        assert(GAMMAS@[17] < 3329) by (compute_only);
    }
    else if k == 18 {
        assert(GAMMAS@[18] as int == spec_gamma(18)) by (compute_only);
        assert(GAMMAS@[18] < 3329) by (compute_only);
    }
    else if k == 19 {
        assert(GAMMAS@[19] as int == spec_gamma(19)) by (compute_only);
        assert(GAMMAS@[19] < 3329) by (compute_only);
    }
    else if k == 20 {
        assert(GAMMAS@[20] as int == spec_gamma(20)) by (compute_only);
        assert(GAMMAS@[20] < 3329) by (compute_only);
    }
    else if k == 21 {
        assert(GAMMAS@[21] as int == spec_gamma(21)) by (compute_only);
        assert(GAMMAS@[21] < 3329) by (compute_only);
    }
    else if k == 22 {
        assert(GAMMAS@[22] as int == spec_gamma(22)) by (compute_only);
        assert(GAMMAS@[22] < 3329) by (compute_only);
    }
    else if k == 23 {
        assert(GAMMAS@[23] as int == spec_gamma(23)) by (compute_only);
        assert(GAMMAS@[23] < 3329) by (compute_only);
    }
    else if k == 24 {
        assert(GAMMAS@[24] as int == spec_gamma(24)) by (compute_only);
        assert(GAMMAS@[24] < 3329) by (compute_only);
    }
    else if k == 25 {
        assert(GAMMAS@[25] as int == spec_gamma(25)) by (compute_only);
        assert(GAMMAS@[25] < 3329) by (compute_only);
    }
    else if k == 26 {
        assert(GAMMAS@[26] as int == spec_gamma(26)) by (compute_only);
        assert(GAMMAS@[26] < 3329) by (compute_only);
    }
    else if k == 27 {
        assert(GAMMAS@[27] as int == spec_gamma(27)) by (compute_only);
        assert(GAMMAS@[27] < 3329) by (compute_only);
    }
    else if k == 28 {
        assert(GAMMAS@[28] as int == spec_gamma(28)) by (compute_only);
        assert(GAMMAS@[28] < 3329) by (compute_only);
    }
    else if k == 29 {
        assert(GAMMAS@[29] as int == spec_gamma(29)) by (compute_only);
        assert(GAMMAS@[29] < 3329) by (compute_only);
    }
    else if k == 30 {
        assert(GAMMAS@[30] as int == spec_gamma(30)) by (compute_only);
        assert(GAMMAS@[30] < 3329) by (compute_only);
    }
    else if k == 31 {
        assert(GAMMAS@[31] as int == spec_gamma(31)) by (compute_only);
        assert(GAMMAS@[31] < 3329) by (compute_only);
    }
    else if k == 32 {
        assert(GAMMAS@[32] as int == spec_gamma(32)) by (compute_only);
        assert(GAMMAS@[32] < 3329) by (compute_only);
    }
    else if k == 33 {
        assert(GAMMAS@[33] as int == spec_gamma(33)) by (compute_only);
        assert(GAMMAS@[33] < 3329) by (compute_only);
    }
    else if k == 34 {
        assert(GAMMAS@[34] as int == spec_gamma(34)) by (compute_only);
        assert(GAMMAS@[34] < 3329) by (compute_only);
    }
    else if k == 35 {
        assert(GAMMAS@[35] as int == spec_gamma(35)) by (compute_only);
        assert(GAMMAS@[35] < 3329) by (compute_only);
    }
    else if k == 36 {
        assert(GAMMAS@[36] as int == spec_gamma(36)) by (compute_only);
        assert(GAMMAS@[36] < 3329) by (compute_only);
    }
    else if k == 37 {
        assert(GAMMAS@[37] as int == spec_gamma(37)) by (compute_only);
        assert(GAMMAS@[37] < 3329) by (compute_only);
    }
    else if k == 38 {
        assert(GAMMAS@[38] as int == spec_gamma(38)) by (compute_only);
        assert(GAMMAS@[38] < 3329) by (compute_only);
    }
    else if k == 39 {
        assert(GAMMAS@[39] as int == spec_gamma(39)) by (compute_only);
        assert(GAMMAS@[39] < 3329) by (compute_only);
    }
    else if k == 40 {
        assert(GAMMAS@[40] as int == spec_gamma(40)) by (compute_only);
        assert(GAMMAS@[40] < 3329) by (compute_only);
    }
    else if k == 41 {
        assert(GAMMAS@[41] as int == spec_gamma(41)) by (compute_only);
        assert(GAMMAS@[41] < 3329) by (compute_only);
    }
    else if k == 42 {
        assert(GAMMAS@[42] as int == spec_gamma(42)) by (compute_only);
        assert(GAMMAS@[42] < 3329) by (compute_only);
    }
    else if k == 43 {
        assert(GAMMAS@[43] as int == spec_gamma(43)) by (compute_only);
        assert(GAMMAS@[43] < 3329) by (compute_only);
    }
    else if k == 44 {
        assert(GAMMAS@[44] as int == spec_gamma(44)) by (compute_only);
        assert(GAMMAS@[44] < 3329) by (compute_only);
    }
    else if k == 45 {
        assert(GAMMAS@[45] as int == spec_gamma(45)) by (compute_only);
        assert(GAMMAS@[45] < 3329) by (compute_only);
    }
    else if k == 46 {
        assert(GAMMAS@[46] as int == spec_gamma(46)) by (compute_only);
        assert(GAMMAS@[46] < 3329) by (compute_only);
    }
    else if k == 47 {
        assert(GAMMAS@[47] as int == spec_gamma(47)) by (compute_only);
        assert(GAMMAS@[47] < 3329) by (compute_only);
    }
    else if k == 48 {
        assert(GAMMAS@[48] as int == spec_gamma(48)) by (compute_only);
        assert(GAMMAS@[48] < 3329) by (compute_only);
    }
    else if k == 49 {
        assert(GAMMAS@[49] as int == spec_gamma(49)) by (compute_only);
        assert(GAMMAS@[49] < 3329) by (compute_only);
    }
    else if k == 50 {
        assert(GAMMAS@[50] as int == spec_gamma(50)) by (compute_only);
        assert(GAMMAS@[50] < 3329) by (compute_only);
    }
    else if k == 51 {
        assert(GAMMAS@[51] as int == spec_gamma(51)) by (compute_only);
        assert(GAMMAS@[51] < 3329) by (compute_only);
    }
    else if k == 52 {
        assert(GAMMAS@[52] as int == spec_gamma(52)) by (compute_only);
        assert(GAMMAS@[52] < 3329) by (compute_only);
    }
    else if k == 53 {
        assert(GAMMAS@[53] as int == spec_gamma(53)) by (compute_only);
        assert(GAMMAS@[53] < 3329) by (compute_only);
    }
    else if k == 54 {
        assert(GAMMAS@[54] as int == spec_gamma(54)) by (compute_only);
        assert(GAMMAS@[54] < 3329) by (compute_only);
    }
    else if k == 55 {
        assert(GAMMAS@[55] as int == spec_gamma(55)) by (compute_only);
        assert(GAMMAS@[55] < 3329) by (compute_only);
    }
    else if k == 56 {
        assert(GAMMAS@[56] as int == spec_gamma(56)) by (compute_only);
        assert(GAMMAS@[56] < 3329) by (compute_only);
    }
    else if k == 57 {
        assert(GAMMAS@[57] as int == spec_gamma(57)) by (compute_only);
        assert(GAMMAS@[57] < 3329) by (compute_only);
    }
    else if k == 58 {
        assert(GAMMAS@[58] as int == spec_gamma(58)) by (compute_only);
        assert(GAMMAS@[58] < 3329) by (compute_only);
    }
    else if k == 59 {
        assert(GAMMAS@[59] as int == spec_gamma(59)) by (compute_only);
        assert(GAMMAS@[59] < 3329) by (compute_only);
    }
    else if k == 60 {
        assert(GAMMAS@[60] as int == spec_gamma(60)) by (compute_only);
        assert(GAMMAS@[60] < 3329) by (compute_only);
    }
    else if k == 61 {
        assert(GAMMAS@[61] as int == spec_gamma(61)) by (compute_only);
        assert(GAMMAS@[61] < 3329) by (compute_only);
    }
    else if k == 62 {
        assert(GAMMAS@[62] as int == spec_gamma(62)) by (compute_only);
        assert(GAMMAS@[62] < 3329) by (compute_only);
    }
    else if k == 63 {
        assert(GAMMAS@[63] as int == spec_gamma(63)) by (compute_only);
        assert(GAMMAS@[63] < 3329) by (compute_only);
    }
    else if k == 64 {
        assert(GAMMAS@[64] as int == spec_gamma(64)) by (compute_only);
        assert(GAMMAS@[64] < 3329) by (compute_only);
    }
    else if k == 65 {
        assert(GAMMAS@[65] as int == spec_gamma(65)) by (compute_only);
        assert(GAMMAS@[65] < 3329) by (compute_only);
    }
    else if k == 66 {
        assert(GAMMAS@[66] as int == spec_gamma(66)) by (compute_only);
        assert(GAMMAS@[66] < 3329) by (compute_only);
    }
    else if k == 67 {
        assert(GAMMAS@[67] as int == spec_gamma(67)) by (compute_only);
        assert(GAMMAS@[67] < 3329) by (compute_only);
    }
    else if k == 68 {
        assert(GAMMAS@[68] as int == spec_gamma(68)) by (compute_only);
        assert(GAMMAS@[68] < 3329) by (compute_only);
    }
    else if k == 69 {
        assert(GAMMAS@[69] as int == spec_gamma(69)) by (compute_only);
        assert(GAMMAS@[69] < 3329) by (compute_only);
    }
    else if k == 70 {
        assert(GAMMAS@[70] as int == spec_gamma(70)) by (compute_only);
        assert(GAMMAS@[70] < 3329) by (compute_only);
    }
    else if k == 71 {
        assert(GAMMAS@[71] as int == spec_gamma(71)) by (compute_only);
        assert(GAMMAS@[71] < 3329) by (compute_only);
    }
    else if k == 72 {
        assert(GAMMAS@[72] as int == spec_gamma(72)) by (compute_only);
        assert(GAMMAS@[72] < 3329) by (compute_only);
    }
    else if k == 73 {
        assert(GAMMAS@[73] as int == spec_gamma(73)) by (compute_only);
        assert(GAMMAS@[73] < 3329) by (compute_only);
    }
    else if k == 74 {
        assert(GAMMAS@[74] as int == spec_gamma(74)) by (compute_only);
        assert(GAMMAS@[74] < 3329) by (compute_only);
    }
    else if k == 75 {
        assert(GAMMAS@[75] as int == spec_gamma(75)) by (compute_only);
        assert(GAMMAS@[75] < 3329) by (compute_only);
    }
    else if k == 76 {
        assert(GAMMAS@[76] as int == spec_gamma(76)) by (compute_only);
        assert(GAMMAS@[76] < 3329) by (compute_only);
    }
    else if k == 77 {
        assert(GAMMAS@[77] as int == spec_gamma(77)) by (compute_only);
        assert(GAMMAS@[77] < 3329) by (compute_only);
    }
    else if k == 78 {
        assert(GAMMAS@[78] as int == spec_gamma(78)) by (compute_only);
        assert(GAMMAS@[78] < 3329) by (compute_only);
    }
    else if k == 79 {
        assert(GAMMAS@[79] as int == spec_gamma(79)) by (compute_only);
        assert(GAMMAS@[79] < 3329) by (compute_only);
    }
    else if k == 80 {
        assert(GAMMAS@[80] as int == spec_gamma(80)) by (compute_only);
        assert(GAMMAS@[80] < 3329) by (compute_only);
    }
    else if k == 81 {
        assert(GAMMAS@[81] as int == spec_gamma(81)) by (compute_only);
        assert(GAMMAS@[81] < 3329) by (compute_only);
    }
    else if k == 82 {
        assert(GAMMAS@[82] as int == spec_gamma(82)) by (compute_only);
        assert(GAMMAS@[82] < 3329) by (compute_only);
    }
    else if k == 83 {
        assert(GAMMAS@[83] as int == spec_gamma(83)) by (compute_only);
        assert(GAMMAS@[83] < 3329) by (compute_only);
    }
    else if k == 84 {
        assert(GAMMAS@[84] as int == spec_gamma(84)) by (compute_only);
        assert(GAMMAS@[84] < 3329) by (compute_only);
    }
    else if k == 85 {
        assert(GAMMAS@[85] as int == spec_gamma(85)) by (compute_only);
        assert(GAMMAS@[85] < 3329) by (compute_only);
    }
    else if k == 86 {
        assert(GAMMAS@[86] as int == spec_gamma(86)) by (compute_only);
        assert(GAMMAS@[86] < 3329) by (compute_only);
    }
    else if k == 87 {
        assert(GAMMAS@[87] as int == spec_gamma(87)) by (compute_only);
        assert(GAMMAS@[87] < 3329) by (compute_only);
    }
    else if k == 88 {
        assert(GAMMAS@[88] as int == spec_gamma(88)) by (compute_only);
        assert(GAMMAS@[88] < 3329) by (compute_only);
    }
    else if k == 89 {
        assert(GAMMAS@[89] as int == spec_gamma(89)) by (compute_only);
        assert(GAMMAS@[89] < 3329) by (compute_only);
    }
    else if k == 90 {
        assert(GAMMAS@[90] as int == spec_gamma(90)) by (compute_only);
        assert(GAMMAS@[90] < 3329) by (compute_only);
    }
    else if k == 91 {
        assert(GAMMAS@[91] as int == spec_gamma(91)) by (compute_only);
        assert(GAMMAS@[91] < 3329) by (compute_only);
    }
    else if k == 92 {
        assert(GAMMAS@[92] as int == spec_gamma(92)) by (compute_only);
        assert(GAMMAS@[92] < 3329) by (compute_only);
    }
    else if k == 93 {
        assert(GAMMAS@[93] as int == spec_gamma(93)) by (compute_only);
        assert(GAMMAS@[93] < 3329) by (compute_only);
    }
    else if k == 94 {
        assert(GAMMAS@[94] as int == spec_gamma(94)) by (compute_only);
        assert(GAMMAS@[94] < 3329) by (compute_only);
    }
    else if k == 95 {
        assert(GAMMAS@[95] as int == spec_gamma(95)) by (compute_only);
        assert(GAMMAS@[95] < 3329) by (compute_only);
    }
    else if k == 96 {
        assert(GAMMAS@[96] as int == spec_gamma(96)) by (compute_only);
        assert(GAMMAS@[96] < 3329) by (compute_only);
    }
    else if k == 97 {
        assert(GAMMAS@[97] as int == spec_gamma(97)) by (compute_only);
        assert(GAMMAS@[97] < 3329) by (compute_only);
    }
    else if k == 98 {
        assert(GAMMAS@[98] as int == spec_gamma(98)) by (compute_only);
        assert(GAMMAS@[98] < 3329) by (compute_only);
    }
    else if k == 99 {
        assert(GAMMAS@[99] as int == spec_gamma(99)) by (compute_only);
        assert(GAMMAS@[99] < 3329) by (compute_only);
    }
    else if k == 100 {
        assert(GAMMAS@[100] as int == spec_gamma(100)) by (compute_only);
        assert(GAMMAS@[100] < 3329) by (compute_only);
    }
    else if k == 101 {
        assert(GAMMAS@[101] as int == spec_gamma(101)) by (compute_only);
        assert(GAMMAS@[101] < 3329) by (compute_only);
    }
    else if k == 102 {
        assert(GAMMAS@[102] as int == spec_gamma(102)) by (compute_only);
        assert(GAMMAS@[102] < 3329) by (compute_only);
    }
    else if k == 103 {
        assert(GAMMAS@[103] as int == spec_gamma(103)) by (compute_only);
        assert(GAMMAS@[103] < 3329) by (compute_only);
    }
    else if k == 104 {
        assert(GAMMAS@[104] as int == spec_gamma(104)) by (compute_only);
        assert(GAMMAS@[104] < 3329) by (compute_only);
    }
    else if k == 105 {
        assert(GAMMAS@[105] as int == spec_gamma(105)) by (compute_only);
        assert(GAMMAS@[105] < 3329) by (compute_only);
    }
    else if k == 106 {
        assert(GAMMAS@[106] as int == spec_gamma(106)) by (compute_only);
        assert(GAMMAS@[106] < 3329) by (compute_only);
    }
    else if k == 107 {
        assert(GAMMAS@[107] as int == spec_gamma(107)) by (compute_only);
        assert(GAMMAS@[107] < 3329) by (compute_only);
    }
    else if k == 108 {
        assert(GAMMAS@[108] as int == spec_gamma(108)) by (compute_only);
        assert(GAMMAS@[108] < 3329) by (compute_only);
    }
    else if k == 109 {
        assert(GAMMAS@[109] as int == spec_gamma(109)) by (compute_only);
        assert(GAMMAS@[109] < 3329) by (compute_only);
    }
    else if k == 110 {
        assert(GAMMAS@[110] as int == spec_gamma(110)) by (compute_only);
        assert(GAMMAS@[110] < 3329) by (compute_only);
    }
    else if k == 111 {
        assert(GAMMAS@[111] as int == spec_gamma(111)) by (compute_only);
        assert(GAMMAS@[111] < 3329) by (compute_only);
    }
    else if k == 112 {
        assert(GAMMAS@[112] as int == spec_gamma(112)) by (compute_only);
        assert(GAMMAS@[112] < 3329) by (compute_only);
    }
    else if k == 113 {
        assert(GAMMAS@[113] as int == spec_gamma(113)) by (compute_only);
        assert(GAMMAS@[113] < 3329) by (compute_only);
    }
    else if k == 114 {
        assert(GAMMAS@[114] as int == spec_gamma(114)) by (compute_only);
        assert(GAMMAS@[114] < 3329) by (compute_only);
    }
    else if k == 115 {
        assert(GAMMAS@[115] as int == spec_gamma(115)) by (compute_only);
        assert(GAMMAS@[115] < 3329) by (compute_only);
    }
    else if k == 116 {
        assert(GAMMAS@[116] as int == spec_gamma(116)) by (compute_only);
        assert(GAMMAS@[116] < 3329) by (compute_only);
    }
    else if k == 117 {
        assert(GAMMAS@[117] as int == spec_gamma(117)) by (compute_only);
        assert(GAMMAS@[117] < 3329) by (compute_only);
    }
    else if k == 118 {
        assert(GAMMAS@[118] as int == spec_gamma(118)) by (compute_only);
        assert(GAMMAS@[118] < 3329) by (compute_only);
    }
    else if k == 119 {
        assert(GAMMAS@[119] as int == spec_gamma(119)) by (compute_only);
        assert(GAMMAS@[119] < 3329) by (compute_only);
    }
    else if k == 120 {
        assert(GAMMAS@[120] as int == spec_gamma(120)) by (compute_only);
        assert(GAMMAS@[120] < 3329) by (compute_only);
    }
    else if k == 121 {
        assert(GAMMAS@[121] as int == spec_gamma(121)) by (compute_only);
        assert(GAMMAS@[121] < 3329) by (compute_only);
    }
    else if k == 122 {
        assert(GAMMAS@[122] as int == spec_gamma(122)) by (compute_only);
        assert(GAMMAS@[122] < 3329) by (compute_only);
    }
    else if k == 123 {
        assert(GAMMAS@[123] as int == spec_gamma(123)) by (compute_only);
        assert(GAMMAS@[123] < 3329) by (compute_only);
    }
    else if k == 124 {
        assert(GAMMAS@[124] as int == spec_gamma(124)) by (compute_only);
        assert(GAMMAS@[124] < 3329) by (compute_only);
    }
    else if k == 125 {
        assert(GAMMAS@[125] as int == spec_gamma(125)) by (compute_only);
        assert(GAMMAS@[125] < 3329) by (compute_only);
    }
    else if k == 126 {
        assert(GAMMAS@[126] as int == spec_gamma(126)) by (compute_only);
        assert(GAMMAS@[126] < 3329) by (compute_only);
    }
    else if k == 127 {
        assert(GAMMAS@[127] as int == spec_gamma(127)) by (compute_only);
        assert(GAMMAS@[127] < 3329) by (compute_only);
    }
    else {
        assert(false);
    }
}


// ---------------------------------------------------------------------------
// Exec: arithmetic facts for the loop bounds
// ---------------------------------------------------------------------------

proof fn lemma_blk_bounds(len: int, nb: int, blk: int)
    requires
        2 <= len <= 128,
        len * nb == 128,
        0 <= blk <= nb,
    ensures
        blk < nb ==> blk * (2 * len) < 256,
        blk < nb ==> (blk + 1) * (2 * len) <= 256,
        blk == nb ==> blk * (2 * len) == 256,
        nb <= 64,
        blk < nb ==> nb + blk <= 127,
{
    assert(nb <= 64) by (nonlinear_arith)
        requires
            2 <= len,
            len * nb == 128,
            0 <= blk <= nb,
    ;
    assert(blk < nb ==> (blk + 1) * (2 * len) <= 256) by (nonlinear_arith)
        requires
            2 <= len,
            len * nb == 128,
            0 <= blk <= nb,
    ;
    assert(blk < nb ==> blk * (2 * len) < 256) by (nonlinear_arith)
        requires
            2 <= len,
            len * nb == 128,
            0 <= blk <= nb,
    ;
    assert(blk == nb ==> blk * (2 * len) == 256) by (nonlinear_arith)
        requires
            len * nb == 128,
    ;
}

// ---------------------------------------------------------------------------
// Exec: Algorithm 9
// ---------------------------------------------------------------------------

/// One layer (fixed `len`) of Algorithm 9; `nb = 128 / len` blocks, zeta index from `nb`.
#[inline(never)]
fn ntt_layer(f: &mut Poly, len: usize, nb: usize)
    requires
        spec_poly_canon(old(f)@),
        2 <= len <= 128,
        len * nb == 128,
    ensures
        final(f)@ == spec_ntt_blocks(old(f)@, len as int, nb as int, 0).0,
        spec_ntt_blocks(old(f)@, len as int, nb as int, 0).1 == 2 * nb,
        spec_poly_canon(final(f)@),
{
    let ghost f0 = f@;
    let mut start: usize = 0;
    let mut blk: usize = 0;
    while blk < nb
        invariant
            2 <= len <= 128,
            len * nb == 128,
            0 <= blk <= nb,
            start as int == (blk as int) * (2 * len as int),
            spec_poly_canon(f@),
            spec_ntt_blocks(f@, len as int, (nb + blk) as int, start as int) == spec_ntt_blocks(
                f0,
                len as int,
                nb as int,
                0,
            ),
        decreases nb - blk,
    {
        proof {
            lemma_blk_bounds(len as int, nb as int, blk as int);
            assert(((blk as int) + 1) * (2 * len as int) == (blk as int) * (2 * len as int) + 2 * (len as int))
                by (nonlinear_arith);
        }
        let i: usize = nb + blk;
        let z: u32 = (ZETAS_LO[i] as u32) + (ZETAS_HI[i] as u32) * 256;
        proof {
            lemma_zeta_bytes(i as int);
            lemma_zeta_tab(i as int);
        }
        let ghost fb = f@;
        let ghost zz = spec_zeta(i as int);
        let end: usize = start + len;
        let mut j: usize = start;
        while j < end
            invariant
                2 <= len <= 128,
                end == start + len,
                start + 2 * len <= 256,
                start <= j <= end,
                z as int == zz,
                z < 3329,
                spec_poly_canon(f@),
                spec_ntt_bfly(f@, len as int, zz, j as int, end as int) == spec_ntt_bfly(
                    fb,
                    len as int,
                    zz,
                    start as int,
                    end as int,
                ),
            decreases end - j,
        {
            let t = mul_mod_q(z, f[j + len] as u32);
            let a = f[j] as u32;
            let ghost fcur = f@;
            let x = sub_mod_q(a, t);
            f[j + len] = x as u16;
            let y = add_mod_q(a, t);
            f[j] = y as u16;
            proof {
                assert(f@ =~= fcur.update((j + len) as int, x as u16).update(j as int, y as u16));
                assert(spec_ntt_bfly(fcur, len as int, zz, j as int, end as int) == spec_ntt_bfly(
                    f@,
                    len as int,
                    zz,
                    (j + 1) as int,
                    end as int,
                ));
                assert forall|k: int| 0 <= k < 256 implies f@[k] < 3329 by {
                    if k == j as int {
                    } else if k == (j + len) as int {
                    } else {
                        assert(f@[k] == fcur[k]);
                    }
                }
            }
            j += 1;
        }
        proof {
            assert(spec_ntt_bfly(f@, len as int, zz, end as int, end as int) == f@);
            assert(spec_ntt_blocks(fb, len as int, i as int, start as int) == spec_ntt_blocks(
                f@,
                len as int,
                (i + 1) as int,
                (start + 2 * len) as int,
            ));
        }
        proof {
            assert(((blk as int) + 1) * (2 * len as int) == (blk as int) * (2 * len as int) + 2 * (len as int))
                by (nonlinear_arith);
        }
        start = start + 2 * len;
        blk += 1;
    }
    proof {
        assert(start as int == 256) by (nonlinear_arith)
            requires
                len * nb == 128,
                start as int == (nb as int) * (2 * len as int),
        ;
    }
}

/// Scalar FIPS 203 Algorithm 9: in-place forward NTT.
#[inline(never)]
pub(crate) fn ntt_scalar(f: &mut Poly)
    requires
        spec_poly_canon(old(f)@),
    ensures
        final(f)@ == spec_ntt(old(f)@),
        spec_poly_canon(final(f)@),
{
    let ghost f0 = f@;
    ntt_layer(f, 128, 1);
    let ghost f1 = f@;
    ntt_layer(f, 64, 2);
    let ghost f2 = f@;
    ntt_layer(f, 32, 4);
    let ghost f3 = f@;
    ntt_layer(f, 16, 8);
    let ghost f4 = f@;
    ntt_layer(f, 8, 16);
    let ghost f5 = f@;
    ntt_layer(f, 4, 32);
    let ghost f6 = f@;
    ntt_layer(f, 2, 64);
    proof {
        reveal_with_fuel(spec_ntt_layers, 8);
        assert(spec_ntt(f0) == spec_ntt_layers(f0, 128, 1));
        assert(spec_ntt_layers(f0, 128, 1) == spec_ntt_layers(f1, 64, 2));
        assert(spec_ntt_layers(f1, 64, 2) == spec_ntt_layers(f2, 32, 4));
        assert(spec_ntt_layers(f2, 32, 4) == spec_ntt_layers(f3, 16, 8));
        assert(spec_ntt_layers(f3, 16, 8) == spec_ntt_layers(f4, 8, 16));
        assert(spec_ntt_layers(f4, 8, 16) == spec_ntt_layers(f5, 4, 32));
        assert(spec_ntt_layers(f5, 4, 32) == spec_ntt_layers(f6, 2, 64));
        assert(spec_ntt_layers(f6, 2, 64) == spec_ntt_layers(f@, 1, 128));
        assert(spec_ntt_layers(f@, 1, 128) == f@);
    }
}

/// FIPS 203 Algorithm 9: in-place forward NTT (`AVX2` accelerated when enabled).
#[inline(never)]
pub fn ntt(f: &mut Poly)
    requires
        spec_poly_canon(old(f)@),
    ensures
        final(f)@ == spec_ntt(old(f)@),
        spec_poly_canon(final(f)@),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        crate::simd_hs::mlkem_ntt_avx2(f);
    } else {
        ntt_scalar(f);
    }
}

// ---------------------------------------------------------------------------
// Exec: Algorithm 10
// ---------------------------------------------------------------------------

/// One layer of Algorithm 10; `nb = 128 / len` blocks, zeta index counting down from `2nb - 1`.
#[inline(never)]
fn inv_ntt_layer(f: &mut Poly, len: usize, nb: usize)
    requires
        spec_poly_canon(old(f)@),
        2 <= len <= 128,
        len * nb == 128,
    ensures
        final(f)@ == spec_inv_blocks(old(f)@, len as int, 2 * nb - 1, 0).0,
        spec_inv_blocks(old(f)@, len as int, 2 * nb - 1, 0).1 == nb - 1,
        spec_poly_canon(final(f)@),
{
    let ghost f0 = f@;
    let mut start: usize = 0;
    let mut blk: usize = 0;
    while blk < nb
        invariant
            2 <= len <= 128,
            len * nb == 128,
            0 <= blk <= nb,
            start as int == (blk as int) * (2 * len as int),
            spec_poly_canon(f@),
            spec_inv_blocks(f@, len as int, (2 * nb - 1 - blk) as int, start as int)
                == spec_inv_blocks(f0, len as int, (2 * nb - 1) as int, 0),
        decreases nb - blk,
    {
        proof {
            lemma_blk_bounds(len as int, nb as int, blk as int);
            assert(((blk as int) + 1) * (2 * len as int) == (blk as int) * (2 * len as int) + 2 * (len as int))
                by (nonlinear_arith);
        }
        let i: usize = 2 * nb - 1 - blk;
        let z: u32 = (ZETAS_LO[i] as u32) + (ZETAS_HI[i] as u32) * 256;
        proof {
            lemma_zeta_bytes(i as int);
            lemma_zeta_tab(i as int);
        }
        let ghost fb = f@;
        let ghost zz = spec_zeta(i as int);
        let end: usize = start + len;
        let mut j: usize = start;
        while j < end
            invariant
                2 <= len <= 128,
                end == start + len,
                start + 2 * len <= 256,
                start <= j <= end,
                z as int == zz,
                z < 3329,
                spec_poly_canon(f@),
                spec_inv_bfly(f@, len as int, zz, j as int, end as int) == spec_inv_bfly(
                    fb,
                    len as int,
                    zz,
                    start as int,
                    end as int,
                ),
            decreases end - j,
        {
            let t = f[j] as u32;
            let u = f[j + len] as u32;
            let ghost fcur = f@;
            let s = add_mod_q(t, u);
            f[j] = s as u16;
            let d = sub_mod_q(u, t);
            let m = mul_mod_q(z, d);
            f[j + len] = m as u16;
            proof {
                assert(f@ =~= fcur.update(j as int, s as u16).update((j + len) as int, m as u16));
                assert(spec_inv_bfly(fcur, len as int, zz, j as int, end as int) == spec_inv_bfly(
                    f@,
                    len as int,
                    zz,
                    (j + 1) as int,
                    end as int,
                ));
                assert forall|k: int| 0 <= k < 256 implies f@[k] < 3329 by {
                    if k == j as int {
                    } else if k == (j + len) as int {
                    } else {
                        assert(f@[k] == fcur[k]);
                    }
                }
            }
            j += 1;
        }
        proof {
            assert(spec_inv_bfly(f@, len as int, zz, end as int, end as int) == f@);
            assert(spec_inv_blocks(fb, len as int, i as int, start as int) == spec_inv_blocks(
                f@,
                len as int,
                (i - 1) as int,
                (start + 2 * len) as int,
            ));
        }
        proof {
            assert(((blk as int) + 1) * (2 * len as int) == (blk as int) * (2 * len as int) + 2 * (len as int))
                by (nonlinear_arith);
        }
        start = start + 2 * len;
        blk += 1;
    }
    proof {
        assert(start as int == 256) by (nonlinear_arith)
            requires
                len * nb == 128,
                start as int == (nb as int) * (2 * len as int),
        ;
    }
}

/// Scalar FIPS 203 Algorithm 10: in-place inverse NTT (including the final `* 3303`).
#[inline(never)]
pub(crate) fn inv_ntt_scalar(f: &mut Poly)
    requires
        spec_poly_canon(old(f)@),
    ensures
        final(f)@ == spec_inv_ntt(old(f)@),
        spec_poly_canon(final(f)@),
{
    let ghost f0 = f@;
    inv_ntt_layer(f, 2, 64);
    let ghost f1 = f@;
    inv_ntt_layer(f, 4, 32);
    let ghost f2 = f@;
    inv_ntt_layer(f, 8, 16);
    let ghost f3 = f@;
    inv_ntt_layer(f, 16, 8);
    let ghost f4 = f@;
    inv_ntt_layer(f, 32, 4);
    let ghost f5 = f@;
    inv_ntt_layer(f, 64, 2);
    let ghost f6 = f@;
    inv_ntt_layer(f, 128, 1);
    let ghost g = f@;
    proof {
        reveal_with_fuel(spec_inv_layers, 8);
        assert(spec_inv_layers(f0, 2, 127) == spec_inv_layers(f1, 4, 63));
        assert(spec_inv_layers(f1, 4, 63) == spec_inv_layers(f2, 8, 31));
        assert(spec_inv_layers(f2, 8, 31) == spec_inv_layers(f3, 16, 15));
        assert(spec_inv_layers(f3, 16, 15) == spec_inv_layers(f4, 32, 7));
        assert(spec_inv_layers(f4, 32, 7) == spec_inv_layers(f5, 64, 3));
        assert(spec_inv_layers(f5, 64, 3) == spec_inv_layers(f6, 128, 1));
        assert(spec_inv_layers(f6, 128, 1) == spec_inv_layers(g, 256, 0));
        assert(spec_inv_layers(g, 256, 0) == g);
    }
    let mut k: usize = 0;
    while k < 256
        invariant
            0 <= k <= 256,
            g == spec_inv_layers(f0, 2, 127),
            spec_poly_canon(g),
            forall|m: int| 0 <= m < k ==> #[trigger] f@[m] == spec_mul_q(g[m] as int, 3303) as u16,
            forall|m: int| k <= m < 256 ==> #[trigger] f@[m] == g[m],
        decreases 256 - k,
    {
        let r = mul_mod_q(f[k] as u32, 3303);
        f[k] = r as u16;
        k += 1;
    }
    proof {
        assert(f@ =~= spec_inv_ntt(f0));
        assert forall|m: int| 0 <= m < 256 implies f@[m] < 3329 by {
            assert(spec_mul_q(g[m] as int, 3303) < 3329);
        }
    }
}

/// FIPS 203 Algorithm 10: in-place inverse NTT (`AVX2` accelerated when enabled).
#[inline(never)]
pub fn inv_ntt(f: &mut Poly)
    requires
        spec_poly_canon(old(f)@),
    ensures
        final(f)@ == spec_inv_ntt(old(f)@),
        spec_poly_canon(final(f)@),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        crate::simd_hs::mlkem_invntt_avx2(f);
    } else {
        inv_ntt_scalar(f);
    }
}

// ---------------------------------------------------------------------------
// Exec: Algorithms 11 and 12
// ---------------------------------------------------------------------------

proof fn lemma_bcm_c0(a0: int, a1: int, b0: int, b1: int, g: int)
    ensures
        spec_add_q(spec_mul_q(a0, b0), spec_mul_q(spec_mul_q(a1, b1), g)) == spec_bcm_c0(
            a0,
            a1,
            b0,
            b1,
            g,
        ),
{
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(a1 * b1, g, 3329);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a0 * b0, a1 * b1 * g, 3329);
}

proof fn lemma_bcm_c1(a0: int, a1: int, b0: int, b1: int)
    ensures
        spec_add_q(spec_mul_q(a0, b1), spec_mul_q(a1, b0)) == spec_bcm_c1(a0, a1, b0, b1),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a0 * b1, a1 * b0, 3329);
}

/// Scalar `acc <- acc + MultiplyNTTs(f, g)` (Algorithms 11 and 12), coefficient-wise `mod q`.
#[inline(never)]
pub(crate) fn multiply_ntts_acc_scalar(acc: &mut Poly, f: &Poly, g: &Poly)
    requires
        spec_poly_canon(old(acc)@),
        spec_poly_canon(f@),
        spec_poly_canon(g@),
    ensures
        final(acc)@ == spec_poly_add(old(acc)@, spec_multiply_ntts(f@, g@)),
        spec_poly_canon(final(acc)@),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            spec_poly_canon(f@),
            spec_poly_canon(g@),
            spec_poly_canon(old(acc)@),
            forall|m: int|
                0 <= m < 2 * i ==> #[trigger] acc@[m] == spec_poly_add(
                    old(acc)@,
                    spec_multiply_ntts(f@, g@),
                )[m],
            forall|m: int| 2 * i <= m < 256 ==> #[trigger] acc@[m] == old(acc)@[m],
        decreases 128 - i,
    {
        let k: usize = 2 * i;
        let a0 = f[k] as u32;
        let a1 = f[k + 1] as u32;
        let b0 = g[k] as u32;
        let b1 = g[k + 1] as u32;
        let gam = GAMMAS[i] as u32;
        proof {
            lemma_gamma_tab(i as int);
        }
        let p00 = mul_mod_q(a0, b0);
        let p11 = mul_mod_q(a1, b1);
        let p11g = mul_mod_q(p11, gam);
        let c0 = add_mod_q(p00, p11g);
        let p01 = mul_mod_q(a0, b1);
        let p10 = mul_mod_q(a1, b0);
        let c1 = add_mod_q(p01, p10);
        let ghost acc_before = acc@;
        let r0 = add_mod_q(acc[k] as u32, c0);
        acc[k] = r0 as u16;
        let r1 = add_mod_q(acc[k + 1] as u32, c1);
        acc[k + 1] = r1 as u16;
        proof {
            lemma_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gam as int);
            lemma_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int);
            assert((k as int) % 2 == 0);
            assert(((k + 1) as int) % 2 == 1);
            assert((k as int) / 2 == i as int);
            assert(spec_multiply_ntts(f@, g@)[k as int] == spec_bcm_c0(
                a0 as int,
                a1 as int,
                b0 as int,
                b1 as int,
                spec_gamma(i as int),
            ) as u16);
            assert(spec_multiply_ntts(f@, g@)[(k + 1) as int] == spec_bcm_c1(
                a0 as int,
                a1 as int,
                b0 as int,
                b1 as int,
            ) as u16);
            assert(c0 as int == spec_bcm_c0(a0 as int, a1 as int, b0 as int, b1 as int, gam as int));
            assert(c1 as int == spec_bcm_c1(a0 as int, a1 as int, b0 as int, b1 as int));
            assert(gam as int == spec_gamma(i as int));
            assert(acc@[k as int] == spec_poly_add(old(acc)@, spec_multiply_ntts(f@, g@))[k as int]);
            assert(acc@[(k + 1) as int] == spec_poly_add(old(acc)@, spec_multiply_ntts(f@, g@))[(k + 1) as int]);
            assert forall|m: int| 0 <= m < 2 * (i + 1) implies acc@[m] == spec_poly_add(
                old(acc)@,
                spec_multiply_ntts(f@, g@),
            )[m] by {
                if m < 2 * i as int {
                    assert(acc@[m] == acc_before[m]);
                }
            }
            assert forall|m: int| 2 * (i + 1) <= m < 256 implies acc@[m] == old(acc)@[m] by {
                assert(acc@[m] == acc_before[m]);
            }
        }
        i += 1;
    }
    proof {
        assert(acc@ =~= spec_poly_add(old(acc)@, spec_multiply_ntts(f@, g@)));
        assert forall|m: int| 0 <= m < 256 implies acc@[m] < 3329 by {
            assert(spec_add_q(old(acc)@[m] as int, spec_multiply_ntts(f@, g@)[m] as int) < 3329);
        }
    }
}

/// `acc <- acc + MultiplyNTTs(f, g)` (`AVX2` accelerated when enabled).
#[inline(never)]
pub fn multiply_ntts_acc(acc: &mut Poly, f: &Poly, g: &Poly)
    requires
        spec_poly_canon(old(acc)@),
        spec_poly_canon(f@),
        spec_poly_canon(g@),
    ensures
        final(acc)@ == spec_poly_add(old(acc)@, spec_multiply_ntts(f@, g@)),
        spec_poly_canon(final(acc)@),
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        crate::simd_hs::mlkem_basemul_acc_avx2(acc, f, g);
    } else {
        multiply_ntts_acc_scalar(acc, f, g);
    }
}

} // verus!
