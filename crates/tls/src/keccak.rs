//! Verus-verified FIPS 202 Keccak-f[1600] permutation, sponge, SHA3-256, SHA3-512,
//! SHAKE128 and SHAKE256 (with incremental squeeze).
//!
//! The state is a flat `[u64; 25]` of little-endian lanes indexed `x + 5 * y`
//! (FIPS 202 §3.1.2), so the exec state is exactly the spec `Seq<u64>`. Spec functions are
//! byte-oriented (FIPS 202 Appendix B.1/B.2 padding and lane order) and are the source of
//! truth; exec code is proven against them. All control flow depends only on public
//! quantities (rate, positions, lengths); all rotation counts are literals.

use vstd::prelude::*;

use crate::aead::zeroize_slice;

verus! {

/// Keccak-f[1600] state: 25 little-endian 64-bit lanes, lane `(x, y)` at index `x + 5 * y`.
pub type KeccakState = [u64; 25];

/// FIPS 202 §3.2.5 round constants (cross-checked against the Algorithm 5/6 LFSR).
pub const KECCAK_RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

pub const SHA3_256_RATE: usize = 136;
pub const SHA3_512_RATE: usize = 72;
pub const SHAKE128_RATE: usize = 168;
pub const SHAKE256_RATE: usize = 136;
/// Domain-separation byte for SHA-3 (`01` suffix + first padding bit, FIPS 202 Appendix B.2).
pub const SHA3_DS: u8 = 0x06;
/// Domain-separation byte for SHAKE (`1111` suffix + first padding bit).
pub const SHAKE_DS: u8 = 0x1f;

// ---------------------------------------------------------------------------
// Spec: permutation (FIPS 202 §3.2)
// ---------------------------------------------------------------------------

pub open spec fn spec_rotl64(x: u64, n: u64) -> u64 {
    if n == 0 {
        x
    } else {
        (x << n) | (x >> sub(64u64, n))
    }
}

/// FIPS 202 Table 2 rotation offsets, indexed by lane `i = x + 5y`.
pub open spec fn spec_keccak_rho_offset(i: int) -> u64 {
    if i == 0 { 0 } else if i == 1 { 1 } else if i == 2 { 62 } else if i == 3 { 28 }
    else if i == 4 { 27 } else if i == 5 { 36 } else if i == 6 { 44 } else if i == 7 { 6 }
    else if i == 8 { 55 } else if i == 9 { 20 } else if i == 10 { 3 } else if i == 11 { 10 }
    else if i == 12 { 43 } else if i == 13 { 25 } else if i == 14 { 39 } else if i == 15 { 41 }
    else if i == 16 { 45 } else if i == 17 { 15 } else if i == 18 { 21 } else if i == 19 { 8 }
    else if i == 20 { 18 } else if i == 21 { 2 } else if i == 22 { 61 } else if i == 23 { 56 }
    else { 14 }
}

pub open spec fn spec_theta_c(a: Seq<u64>, x: int) -> u64 {
    a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]
}

pub open spec fn spec_theta_d(a: Seq<u64>, x: int) -> u64 {
    spec_theta_c(a, (x + 4) % 5) ^ spec_rotl64(spec_theta_c(a, (x + 1) % 5), 1)
}

/// FIPS 202 Algorithm 1 (θ).
#[verifier::opaque]
pub open spec fn spec_keccak_theta(a: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |i: int| a[i] ^ spec_theta_d(a, i % 5))
}

/// FIPS 202 Algorithm 2 (ρ).
#[verifier::opaque]
pub open spec fn spec_keccak_rho(a: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |i: int| spec_rotl64(a[i], spec_keccak_rho_offset(i)))
}

/// FIPS 202 Algorithm 3 (π): `A'[x, y] = A[(x + 3y) mod 5, x]`.
#[verifier::opaque]
pub open spec fn spec_keccak_pi(a: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |i: int| a[((i % 5) + 3 * (i / 5)) % 5 + 5 * (i % 5)])
}

/// FIPS 202 Algorithm 4 (χ).
#[verifier::opaque]
pub open spec fn spec_keccak_chi(a: Seq<u64>) -> Seq<u64> {
    Seq::new(
        25,
        |i: int|
            a[i] ^ (!a[((i % 5) + 1) % 5 + 5 * (i / 5)] & a[((i % 5) + 2) % 5 + 5 * (i / 5)]),
    )
}

/// FIPS 202 Algorithm 6 (ι) with the round constant supplied.
pub open spec fn spec_keccak_iota(a: Seq<u64>, rc: u64) -> Seq<u64> {
    a.update(0, a[0] ^ rc)
}

/// One round `Rnd(A, ir) = ι(χ(π(ρ(θ(A)))), ir)`.
pub open spec fn spec_keccak_round(a: Seq<u64>, ir: int) -> Seq<u64> {
    spec_keccak_iota(
        spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(a)))),
        KECCAK_RC@[ir],
    )
}

/// Rounds `0..n` applied in order.
#[verifier::opaque]
pub open spec fn spec_keccak_rounds(a: Seq<u64>, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 {
        a
    } else {
        spec_keccak_round(spec_keccak_rounds(a, (n - 1) as nat), (n - 1) as int)
    }
}

/// Keccak-f[1600] (FIPS 202 Algorithm 7): 24 rounds.
pub open spec fn spec_keccak_f1600(a: Seq<u64>) -> Seq<u64> {
    spec_keccak_rounds(a, 24)
}

/// `k`-fold application of Keccak-f[1600].
pub open spec fn spec_keccak_f_iter(a: Seq<u64>, k: nat) -> Seq<u64>
    decreases k,
{
    if k == 0 {
        a
    } else {
        spec_keccak_f1600(spec_keccak_f_iter(a, (k - 1) as nat))
    }
}

proof fn lemma_keccak_rounds_advance(a: Seq<u64>, r: nat)
    requires
        r < 24,
    ensures
        spec_keccak_rounds(a, r + 1) == spec_keccak_round(spec_keccak_rounds(a, r), r as int),
{
    reveal(spec_keccak_rounds);
    assert(((r + 1 - 1) as nat) == r);
}

proof fn lemma_keccak_rounds_zero(a: Seq<u64>)
    ensures
        spec_keccak_rounds(a, 0) == a,
{
    reveal(spec_keccak_rounds);
}

pub proof fn lemma_keccak_f_iter_succ(a: Seq<u64>, k: nat)
    ensures
        spec_keccak_f_iter(a, k + 1) == spec_keccak_f1600(spec_keccak_f_iter(a, k)),
{
    assert(((k + 1 - 1) as nat) == k);
}

// ---------------------------------------------------------------------------
// Exec: permutation
// ---------------------------------------------------------------------------

#[inline(always)]
fn rotl64(x: u64, n: u64) -> (r: u64)
    requires
        1 <= n <= 63,
    ensures
        r == spec_rotl64(x, n),
{
    (x << n) | (x >> (64 - n))
}

#[inline(always)]
fn theta(s: &mut KeccakState)
    ensures
        final(s)@ == spec_keccak_theta(old(s)@),
{
    let c0 = s[0] ^ s[5] ^ s[10] ^ s[15] ^ s[20];
    let c1 = s[1] ^ s[6] ^ s[11] ^ s[16] ^ s[21];
    let c2 = s[2] ^ s[7] ^ s[12] ^ s[17] ^ s[22];
    let c3 = s[3] ^ s[8] ^ s[13] ^ s[18] ^ s[23];
    let c4 = s[4] ^ s[9] ^ s[14] ^ s[19] ^ s[24];
    let d0 = c4 ^ rotl64(c1, 1);
    let d1 = c0 ^ rotl64(c2, 1);
    let d2 = c1 ^ rotl64(c3, 1);
    let d3 = c2 ^ rotl64(c4, 1);
    let d4 = c3 ^ rotl64(c0, 1);
    let ghost a = s@;
    s[0] = s[0] ^ d0;
    s[5] = s[5] ^ d0;
    s[10] = s[10] ^ d0;
    s[15] = s[15] ^ d0;
    s[20] = s[20] ^ d0;
    s[1] = s[1] ^ d1;
    s[6] = s[6] ^ d1;
    s[11] = s[11] ^ d1;
    s[16] = s[16] ^ d1;
    s[21] = s[21] ^ d1;
    s[2] = s[2] ^ d2;
    s[7] = s[7] ^ d2;
    s[12] = s[12] ^ d2;
    s[17] = s[17] ^ d2;
    s[22] = s[22] ^ d2;
    s[3] = s[3] ^ d3;
    s[8] = s[8] ^ d3;
    s[13] = s[13] ^ d3;
    s[18] = s[18] ^ d3;
    s[23] = s[23] ^ d3;
    s[4] = s[4] ^ d4;
    s[9] = s[9] ^ d4;
    s[14] = s[14] ^ d4;
    s[19] = s[19] ^ d4;
    s[24] = s[24] ^ d4;
    proof {
        reveal(spec_keccak_theta);
        assert(c0 == spec_theta_c(a, 0));
        assert(c1 == spec_theta_c(a, 1));
        assert(c2 == spec_theta_c(a, 2));
        assert(c3 == spec_theta_c(a, 3));
        assert(c4 == spec_theta_c(a, 4));
        assert(d0 == spec_theta_d(a, 0));
        assert(d1 == spec_theta_d(a, 1));
        assert(d2 == spec_theta_d(a, 2));
        assert(d3 == spec_theta_d(a, 3));
        assert(d4 == spec_theta_d(a, 4));
        assert(s@ =~= spec_keccak_theta(a));
    }
}

/// ρ then π, fused: `b[i] = rotl(a[src(i)], rho_offset(src(i)))`.
#[inline(always)]
fn rho_pi(a: &KeccakState) -> (b: KeccakState)
    ensures
        b@ == spec_keccak_pi(spec_keccak_rho(a@)),
{
    let mut b = [0u64; 25];
    b[0] = a[0];
    b[1] = rotl64(a[6], 44);
    b[2] = rotl64(a[12], 43);
    b[3] = rotl64(a[18], 21);
    b[4] = rotl64(a[24], 14);
    b[5] = rotl64(a[3], 28);
    b[6] = rotl64(a[9], 20);
    b[7] = rotl64(a[10], 3);
    b[8] = rotl64(a[16], 45);
    b[9] = rotl64(a[22], 61);
    b[10] = rotl64(a[1], 1);
    b[11] = rotl64(a[7], 6);
    b[12] = rotl64(a[13], 25);
    b[13] = rotl64(a[19], 8);
    b[14] = rotl64(a[20], 18);
    b[15] = rotl64(a[4], 27);
    b[16] = rotl64(a[5], 36);
    b[17] = rotl64(a[11], 10);
    b[18] = rotl64(a[17], 15);
    b[19] = rotl64(a[23], 56);
    b[20] = rotl64(a[2], 62);
    b[21] = rotl64(a[8], 55);
    b[22] = rotl64(a[14], 39);
    b[23] = rotl64(a[15], 41);
    b[24] = rotl64(a[21], 2);
    proof {
        reveal(spec_keccak_rho);
        reveal(spec_keccak_pi);
        assert(b@ =~= spec_keccak_pi(spec_keccak_rho(a@)));
    }
    b
}

#[inline(always)]
fn chi(s: &mut KeccakState, b: &KeccakState)
    ensures
        final(s)@ == spec_keccak_chi(b@),
{
    s[0] = b[0] ^ (!b[1] & b[2]);
    s[1] = b[1] ^ (!b[2] & b[3]);
    s[2] = b[2] ^ (!b[3] & b[4]);
    s[3] = b[3] ^ (!b[4] & b[0]);
    s[4] = b[4] ^ (!b[0] & b[1]);
    s[5] = b[5] ^ (!b[6] & b[7]);
    s[6] = b[6] ^ (!b[7] & b[8]);
    s[7] = b[7] ^ (!b[8] & b[9]);
    s[8] = b[8] ^ (!b[9] & b[5]);
    s[9] = b[9] ^ (!b[5] & b[6]);
    s[10] = b[10] ^ (!b[11] & b[12]);
    s[11] = b[11] ^ (!b[12] & b[13]);
    s[12] = b[12] ^ (!b[13] & b[14]);
    s[13] = b[13] ^ (!b[14] & b[10]);
    s[14] = b[14] ^ (!b[10] & b[11]);
    s[15] = b[15] ^ (!b[16] & b[17]);
    s[16] = b[16] ^ (!b[17] & b[18]);
    s[17] = b[17] ^ (!b[18] & b[19]);
    s[18] = b[18] ^ (!b[19] & b[15]);
    s[19] = b[19] ^ (!b[15] & b[16]);
    s[20] = b[20] ^ (!b[21] & b[22]);
    s[21] = b[21] ^ (!b[22] & b[23]);
    s[22] = b[22] ^ (!b[23] & b[24]);
    s[23] = b[23] ^ (!b[24] & b[20]);
    s[24] = b[24] ^ (!b[20] & b[21]);
    proof {
        reveal(spec_keccak_chi);
        assert(s@ =~= spec_keccak_chi(b@));
    }
}

#[inline(always)]
fn keccak_round(s: &mut KeccakState, ir: usize)
    requires
        ir < 24,
    ensures
        final(s)@ == spec_keccak_round(old(s)@, ir as int),
{
    theta(s);
    let b = rho_pi(s);
    chi(s, &b);
    s[0] = s[0] ^ KECCAK_RC[ir];
}

/// Keccak-f[1600] permutation (FIPS 202 Algorithm 7).
#[inline(never)]
/// @ct_contract(id = KeccakF1600, name = "keccak::keccak_f1600", pub_out_alt(state), entry_pub(state), exit_pub(state))
pub fn keccak_f1600(state: &mut KeccakState)
    ensures
        final(state)@ == spec_keccak_f1600(old(state)@),
{
    let mut r: usize = 0;
    proof {
        lemma_keccak_rounds_zero(state@);
    }
    while r < 24
        invariant
            0 <= r <= 24,
            state@ == spec_keccak_rounds(old(state)@, r as nat),
        decreases 24 - r,
    {
        keccak_round(state, r);
        proof {
            lemma_keccak_rounds_advance(old(state)@, r as nat);
        }
        r += 1;
    }
}

/// Scalar 4-way `Keccak-f[1600]` fallback.
#[inline(never)]
pub(crate) fn keccak_f1600_x4_scalar(states: &mut [KeccakState; 4])
    ensures
        forall|k: int| 0 <= k < 4 ==> final(states)@[k]@ == spec_keccak_f1600(old(states)@[k]@),
{
    keccak_f1600(&mut states[0]);
    keccak_f1600(&mut states[1]);
    keccak_f1600(&mut states[2]);
    keccak_f1600(&mut states[3]);
    let _ = crate::primitives::ct_barrier_u64(states[3][0]);
}

/// 4-way parallel `Keccak-f[1600]` (`AVX2` accelerated when enabled).
/// `ws` is a caller-supplied 1,600-byte ping-pong workspace (kept separate from the
/// callee's saved-GPR stack frame so M3 can track it as a pure `PubMemRange`).
#[inline(never)]
pub fn keccak_f1600_x4(states: &mut [KeccakState; 4], ws: &mut [KeccakState; 8])
    requires
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < 25 ==> old(ws)@[k]@[j] == 0u64,
    ensures
        forall|k: int| 0 <= k < 4 ==> final(states)@[k]@ == spec_keccak_f1600(old(states)@[k]@),
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < 25 ==> final(ws)@[k]@[j] == 0u64,
{
    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        crate::simd_hs::keccak_f1600_x4_avx2(states, ws);
    } else {
        keccak_f1600_x4_scalar(states);
    }
}

// ---------------------------------------------------------------------------
// Zeroization
// ---------------------------------------------------------------------------

/// Opaque DCE barrier with volatile zeroization for a Keccak state.
pub use crate::primitives::observe_zeroized_keccak_state;

/// DCE-resistant constant-time zeroization of a Keccak state.
#[inline(never)]
pub fn zeroize_keccak_state(buf: &mut KeccakState)
    ensures
        forall|k: int| 0 <= k < 25 ==> final(buf)@[k] == 0u64,
{
    observe_zeroized_keccak_state(buf);
}

// ---------------------------------------------------------------------------
// Spec: bytes <-> lanes and the sponge (FIPS 202 §4, Algorithm 8; Appendix B)
// ---------------------------------------------------------------------------

pub open spec fn spec_valid_rate(r: int) -> bool {
    r == 168 || r == 136 || r == 72
}

pub open spec fn spec_zero_state() -> Seq<u64> {
    Seq::new(25, |i: int| 0u64)
}

/// Little-endian 64-bit word at `b[off..off + 8]`.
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

/// Byte `j` (0 = least significant) of a little-endian lane.
pub open spec fn spec_lane_byte(v: u64, j: int) -> u8 {
    if j == 0 {
        (v & 0xffu64) as u8
    } else if j == 1 {
        ((v >> 8u64) & 0xffu64) as u8
    } else if j == 2 {
        ((v >> 16u64) & 0xffu64) as u8
    } else if j == 3 {
        ((v >> 24u64) & 0xffu64) as u8
    } else if j == 4 {
        ((v >> 32u64) & 0xffu64) as u8
    } else if j == 5 {
        ((v >> 40u64) & 0xffu64) as u8
    } else if j == 6 {
        ((v >> 48u64) & 0xffu64) as u8
    } else {
        ((v >> 56u64) & 0xffu64) as u8
    }
}

/// The 200-byte serialization of a state (lane `i` at bytes `8i..8i + 8`, little endian).
pub open spec fn spec_state_bytes(s: Seq<u64>) -> Seq<u8> {
    Seq::new(200, |k: int| spec_lane_byte(s[k / 8], k % 8))
}

/// XOR the first `rate` bytes of `blk` into the first `rate / 8` lanes.
pub open spec fn spec_xor_block(s: Seq<u64>, blk: Seq<u8>, rate: int) -> Seq<u64> {
    Seq::new(25, |i: int| if i < rate / 8 { s[i] ^ spec_read_u64_le(blk, 8 * i) } else { s[i] })
}

/// Absorb every complete `rate`-byte block of `data` (trailing partial block ignored).
#[verifier::opaque]
pub open spec fn spec_absorb_blocks(s: Seq<u64>, data: Seq<u8>, rate: int) -> Seq<u64>
    decreases data.len(),
{
    if rate <= 0 || (data.len() as int) < rate {
        s
    } else {
        let prev = spec_absorb_blocks(s, data.subrange(0, data.len() - rate), rate);
        spec_keccak_f1600(
            spec_xor_block(prev, data.subrange(data.len() - rate, data.len() as int), rate),
        )
    }
}

/// Byte `j` of the padding tail `ds || 00..00 || 80` (they merge when the tail is one byte).
pub open spec fn spec_pad_byte(rem: int, rate: int, ds: u8, j: int) -> u8 {
    (if j == 0 { ds } else { 0u8 }) | (if j == rate - rem - 1 { 0x80u8 } else { 0u8 })
}

pub open spec fn spec_pad_tail(rem: int, rate: int, ds: u8) -> Seq<u8> {
    Seq::new((rate - rem) as nat, |j: int| spec_pad_byte(rem, rate, ds, j))
}

/// `pad10*1` with the domain-separation suffix (FIPS 202 Appendix B.2, byte form).
pub open spec fn spec_keccak_pad(msg: Seq<u8>, rate: int, ds: u8) -> Seq<u8> {
    msg + spec_pad_tail((msg.len() as int) % rate, rate, ds)
}

/// State after absorbing the whole padded message.
pub open spec fn spec_keccak_absorb_final(msg: Seq<u8>, rate: int, ds: u8) -> Seq<u64> {
    spec_absorb_blocks(spec_zero_state(), spec_keccak_pad(msg, rate, ds), rate)
}

/// Output byte `j`: the `(j % rate)`-th byte of the state after `j / rate` extra permutations.
pub open spec fn spec_keccak_squeeze_byte(s0: Seq<u64>, rate: int, j: int) -> u8 {
    spec_state_bytes(spec_keccak_f_iter(s0, (j / rate) as nat))[j % rate]
}

pub open spec fn spec_keccak_squeeze(s0: Seq<u64>, rate: int, n: nat) -> Seq<u8> {
    Seq::new(n, |j: int| spec_keccak_squeeze_byte(s0, rate, j))
}

/// Full sponge `Keccak[c](msg || suffix, n)` at byte granularity.
pub open spec fn spec_keccak(rate: int, ds: u8, msg: Seq<u8>, n: nat) -> Seq<u8> {
    spec_keccak_squeeze(spec_keccak_absorb_final(msg, rate, ds), rate, n)
}

pub open spec fn spec_sha3_256(msg: Seq<u8>) -> Seq<u8> {
    spec_keccak(136, 0x06u8, msg, 32)
}

pub open spec fn spec_sha3_512(msg: Seq<u8>) -> Seq<u8> {
    spec_keccak(72, 0x06u8, msg, 64)
}

pub open spec fn spec_shake128(msg: Seq<u8>, n: nat) -> Seq<u8> {
    spec_keccak(168, 0x1fu8, msg, n)
}

pub open spec fn spec_shake256(msg: Seq<u8>, n: nat) -> Seq<u8> {
    spec_keccak(136, 0x1fu8, msg, n)
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

pub(crate) proof fn lemma_absorb_blocks_short(s: Seq<u64>, data: Seq<u8>, rate: int)
    requires
        (data.len() as int) < rate,
    ensures
        spec_absorb_blocks(s, data, rate) == s,
{
    reveal(spec_absorb_blocks);
}

pub(crate) proof fn lemma_absorb_blocks_step(s: Seq<u64>, data: Seq<u8>, rate: int)
    requires
        rate > 0,
        (data.len() as int) >= rate,
    ensures
        spec_absorb_blocks(s, data, rate) == spec_keccak_f1600(
            spec_xor_block(
                spec_absorb_blocks(s, data.subrange(0, data.len() - rate), rate),
                data.subrange(data.len() - rate, data.len() as int),
                rate,
            ),
        ),
{
    reveal(spec_absorb_blocks);
}

pub(crate) proof fn lemma_xor_block_congr(s: Seq<u64>, a: Seq<u8>, b: Seq<u8>, rate: int)
    requires
        spec_valid_rate(rate),
        a.len() >= rate,
        b.len() >= rate,
        forall|k: int| 0 <= k < rate ==> a[k] == b[k],
    ensures
        spec_xor_block(s, a, rate) == spec_xor_block(s, b, rate),
{
    assert forall|i: int| 0 <= i < 25 implies spec_xor_block(s, a, rate)[i] == spec_xor_block(
        s,
        b,
        rate,
    )[i] by {
        if i < rate / 8 {
            assert(8 * i + 7 < rate);
            assert(a[8 * i] == b[8 * i]);
            assert(a[8 * i + 1] == b[8 * i + 1]);
            assert(a[8 * i + 2] == b[8 * i + 2]);
            assert(a[8 * i + 3] == b[8 * i + 3]);
            assert(a[8 * i + 4] == b[8 * i + 4]);
            assert(a[8 * i + 5] == b[8 * i + 5]);
            assert(a[8 * i + 6] == b[8 * i + 6]);
            assert(a[8 * i + 7] == b[8 * i + 7]);
        }
    }
    assert(spec_xor_block(s, a, rate) =~= spec_xor_block(s, b, rate));
}

proof fn lemma_state_bytes_index(s: Seq<u64>, i: int, j: int)
    requires
        0 <= i < 25,
        0 <= j < 8,
        s.len() == 25,
    ensures
        spec_state_bytes(s)[8 * i + j] == spec_lane_byte(s[i], j),
{
    assert((8 * i + j) / 8 == i);
    assert((8 * i + j) % 8 == j);
}

// ---------------------------------------------------------------------------
// Exec: byte/lane conversion and block absorption
// ---------------------------------------------------------------------------

#[inline(always)]
fn read_u64_le(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b@.len(),
    ensures
        r == spec_read_u64_le(b@, off as int),
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8)
        | ((b[off + 2] as u64) << 16)
        | ((b[off + 3] as u64) << 24)
        | ((b[off + 4] as u64) << 32)
        | ((b[off + 5] as u64) << 40)
        | ((b[off + 6] as u64) << 48)
        | ((b[off + 7] as u64) << 56)
}

#[inline(always)]
fn write_u64_le(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == spec_lane_byte(v, 0),
        final(b)@[(off + 1) as int] == spec_lane_byte(v, 1),
        final(b)@[(off + 2) as int] == spec_lane_byte(v, 2),
        final(b)@[(off + 3) as int] == spec_lane_byte(v, 3),
        final(b)@[(off + 4) as int] == spec_lane_byte(v, 4),
        final(b)@[(off + 5) as int] == spec_lane_byte(v, 5),
        final(b)@[(off + 6) as int] == spec_lane_byte(v, 6),
        final(b)@[(off + 7) as int] == spec_lane_byte(v, 7),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 8) ==> final(b)@[k] == old(b)@[k],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
    b[off + 4] = ((v >> 32) & 0xff) as u8;
    b[off + 5] = ((v >> 40) & 0xff) as u8;
    b[off + 6] = ((v >> 48) & 0xff) as u8;
    b[off + 7] = ((v >> 56) & 0xff) as u8;
}

/// XOR the first `rate` bytes of `blk` into the state.
#[inline]
fn xor_block(state: &mut KeccakState, blk: &[u8], rate: usize)
    requires
        spec_valid_rate(rate as int),
        blk@.len() >= rate,
    ensures
        final(state)@ == spec_xor_block(old(state)@, blk@, rate as int),
{
    if rate > 168 {
        return;
    }
    let lanes = rate / 8;
    if lanes > 21 {
        return;
    }
    let mut i: usize = 0;
    while i < lanes
        invariant
            0 <= i <= lanes,
            lanes == rate / 8,
            spec_valid_rate(rate as int),
            blk@.len() >= rate,
            forall|k: int|
                0 <= k < 25 ==> #[trigger] state@[k] == (if k < i {
                    old(state)@[k] ^ spec_read_u64_le(blk@, 8 * k)
                } else {
                    old(state)@[k]
                }),
        decreases lanes - i,
    {
        assert(8 * i + 8 <= rate);
        let w = read_u64_le(blk, 8 * i);
        state[i] = state[i] ^ w;
        i += 1;
    }
    proof {
        assert(final(state)@ =~= spec_xor_block(old(state)@, blk@, rate as int));
    }
}

/// `state <- f(state XOR block)`.
#[inline]
pub(crate) fn absorb_block(state: &mut KeccakState, blk: &[u8], rate: usize)
    requires
        spec_valid_rate(rate as int),
        blk@.len() >= rate,
    ensures
        final(state)@ == spec_keccak_f1600(spec_xor_block(old(state)@, blk@, rate as int)),
{
    xor_block(state, blk, rate);
    keccak_f1600(state);
}

/// Absorb `rho[0..32] || b0 || b1` with SHAKE128 padding directly into `state`.
#[inline]
pub(crate) fn shake128_absorb_34(state: &mut KeccakState, rho: &[u8], b0: u8, b1: u8)
    requires
        rho@.len() == 32,
        old(state)@ == spec_zero_state(),
    ensures
        final(state)@ == spec_keccak_absorb_final(rho@.push(b0).push(b1), 168, 0x1fu8),
{
    let mut blk: [u8; 168] = [0u8; 168];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            rho@.len() == 32,
            blk@.len() == 168,
            forall|k: int| 0 <= k < i ==> #[trigger] blk@[k] == rho@[k],
            forall|k: int| i <= k < 168 ==> #[trigger] blk@[k] == 0u8,
        decreases 32 - i,
    {
        blk[i] = rho[i];
        i += 1;
    }
    blk[32] = b0;
    blk[33] = b1;
    blk[34] = SHAKE_DS;
    blk[167] = 0x80u8;
    absorb_block(state, &blk, SHAKE128_RATE);
    proof {
        let seed = rho@.push(b0).push(b1);
        let padded = spec_keccak_pad(seed, 168, 0x1fu8);
        assert(seed.len() == 34);
        assert((seed.len() as int) % 168 == 34);
        assert(padded.len() == 168);
        assert(padded.subrange(0, 0) =~= Seq::<u8>::empty());
        lemma_absorb_blocks_short(spec_zero_state(), Seq::<u8>::empty(), 168);
        lemma_absorb_blocks_step(spec_zero_state(), padded, 168);
        assert(padded.subrange(0, 168) =~= padded);
        assert forall|k: int| 0 <= k < 168 implies blk@[k] == padded[k] by {
            if k < 32 {
                assert(seed[k] == rho@[k]);
            } else if k == 32 {
                assert(seed[32] == b0);
            } else if k == 33 {
                assert(seed[33] == b1);
            } else if k == 34 {
                assert(0x1fu8 | 0u8 == 0x1fu8) by (bit_vector);
                assert(spec_pad_byte(34, 168, 0x1fu8, 0) == 0x1fu8);
            } else if k == 167 {
                assert(0u8 | 0x80u8 == 0x80u8) by (bit_vector);
                assert(spec_pad_byte(34, 168, 0x1fu8, 133) == 0x80u8);
            } else {
                assert(0u8 | 0u8 == 0u8) by (bit_vector);
                assert(spec_pad_byte(34, 168, 0x1fu8, k - 34) == 0u8);
            }
        }
        lemma_xor_block_congr(old(state)@, blk@, padded, 168);
    }
}

/// Absorb 4 independent `rho[0..32] || b0s[l] || b1s[l]` SHAKE128 blocks in parallel using `keccak_f1600_x4`.
#[inline]
pub(crate) fn shake128_absorb_34_x4(
    states: &mut [KeccakState; 4],
    ws: &mut [KeccakState; 8],
    rho: &[u8; 32],
    b0s: &[u8; 4],
    b1s: &[u8; 4],
)
    requires
        forall|l: int| 0 <= l < 4 ==> old(states)@[l]@ == spec_zero_state(),
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < 25 ==> old(ws)@[k]@[j] == 0u64,
    ensures
        forall|l: int|
            0 <= l < 4 ==> final(states)@[l]@ == spec_keccak_absorb_final(
                rho@.push(b0s@[l]).push(b1s@[l]),
                168,
                0x1fu8,
            ),
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < 25 ==> final(ws)@[k]@[j] == 0u64,
{
    let mut blk: [u8; 168] = [0u8; 168];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            blk@.len() == 168,
            forall|k: int| 0 <= k < i ==> #[trigger] blk@[k] == rho@[k],
            forall|k: int| i <= k < 168 ==> #[trigger] blk@[k] == 0u8,
        decreases 32 - i,
    {
        blk[i] = rho[i];
        i += 1;
    }
    blk[34] = SHAKE_DS;
    blk[167] = 0x80u8;

    let mut l: usize = 0;
    while l < 4
        invariant
            0 <= l <= 4,
            blk@.len() == 168,
            forall|k: int| 0 <= k < 32 ==> #[trigger] blk@[k] == rho@[k],
            blk@[34] == SHAKE_DS,
            blk@[167] == 0x80u8,
            forall|k: int| 35 <= k < 167 ==> #[trigger] blk@[k] == 0u8,
            forall|j: int|
                0 <= j < l ==> states@[j]@ == spec_xor_block(
                    spec_zero_state(),
                    spec_keccak_pad(rho@.push(b0s@[j]).push(b1s@[j]), 168, 0x1fu8),
                    168,
                ),
            forall|j: int| l <= j < 4 ==> states@[j]@ == spec_zero_state(),
        decreases 4 - l,
    {
        let b0 = b0s[l];
        let b1 = b1s[l];
        blk[32] = b0;
        blk[33] = b1;
        xor_block(&mut states[l], &blk, SHAKE128_RATE);
        proof {
            let seed = rho@.push(b0).push(b1);
            let padded = spec_keccak_pad(seed, 168, 0x1fu8);
            assert(seed.len() == 34);
            assert((seed.len() as int) % 168 == 34);
            assert(padded.len() == 168);
            assert forall|k: int| 0 <= k < 168 implies blk@[k] == padded[k] by {
                if k < 32 {
                    assert(seed[k] == rho@[k]);
                } else if k == 32 {
                    assert(seed[32] == b0);
                } else if k == 33 {
                    assert(seed[33] == b1);
                } else if k == 34 {
                    assert(0x1fu8 | 0u8 == 0x1fu8) by (bit_vector);
                    assert(spec_pad_byte(34, 168, 0x1fu8, 0) == 0x1fu8);
                } else if k == 167 {
                    assert(0u8 | 0x80u8 == 0x80u8) by (bit_vector);
                    assert(spec_pad_byte(34, 168, 0x1fu8, 133) == 0x80u8);
                } else {
                    assert(0u8 | 0u8 == 0u8) by (bit_vector);
                    assert(spec_pad_byte(34, 168, 0x1fu8, k - 34) == 0u8);
                }
            }
            lemma_xor_block_congr(old(states)@[l as int]@, blk@, padded, 168);
        }
        l += 1;
    }

    let ghost pre = states@;
    keccak_f1600_x4(states, ws);
    proof {
        assert forall|j: int| 0 <= j < 4 implies states@[j]@ == spec_keccak_absorb_final(
            rho@.push(b0s@[j]).push(b1s@[j]),
            168,
            0x1fu8,
        ) by {
            let seed = rho@.push(b0s@[j]).push(b1s@[j]);
            let padded = spec_keccak_pad(seed, 168, 0x1fu8);
            assert(padded.len() == 168);
            assert(padded.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(padded.subrange(0, 168) =~= padded);
            lemma_absorb_blocks_short(spec_zero_state(), Seq::<u8>::empty(), 168);
            lemma_absorb_blocks_step(spec_zero_state(), padded, 168);
            assert(pre[j]@ == spec_xor_block(spec_zero_state(), padded, 168));
        }
    }
}

/// Serialize the first `rate` bytes of the state into `buf`.
#[inline]
pub(crate) fn serialize_state(state: &KeccakState, buf: &mut [u8], rate: usize)
    requires
        spec_valid_rate(rate as int),
        old(buf)@.len() >= rate,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < rate ==> final(buf)@[k] == spec_state_bytes(state@)[k],
{
    if rate > 168 {
        return;
    }
    let lanes = rate / 8;
    if lanes > 21 {
        return;
    }
    let mut i: usize = 0;
    while i < lanes
        invariant
            0 <= i <= lanes,
            lanes == rate / 8,
            spec_valid_rate(rate as int),
            buf@.len() == old(buf)@.len(),
            buf@.len() >= rate,
            forall|k: int| 0 <= k < 8 * i ==> #[trigger] buf@[k] == spec_state_bytes(state@)[k],
        decreases lanes - i,
    {
        assert(8 * i + 8 <= rate);
        let ghost prev = buf@;
        write_u64_le(buf, 8 * i, state[i]);
        proof {
            lemma_state_bytes_index(state@, i as int, 0);
            lemma_state_bytes_index(state@, i as int, 1);
            lemma_state_bytes_index(state@, i as int, 2);
            lemma_state_bytes_index(state@, i as int, 3);
            lemma_state_bytes_index(state@, i as int, 4);
            lemma_state_bytes_index(state@, i as int, 5);
            lemma_state_bytes_index(state@, i as int, 6);
            lemma_state_bytes_index(state@, i as int, 7);
            assert forall|k: int| 0 <= k < 8 * (i + 1) implies buf@[k] == spec_state_bytes(state@)[k] by {
                if k < 8 * i {
                    assert(buf@[k] == prev[k]);
                }
            }
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// Sponge (absorbing) state
// ---------------------------------------------------------------------------

/// Absorbing sponge: `buf[..buf_len]` holds the not-yet-absorbed tail of the message.
pub struct KeccakSponge {
    pub state: KeccakState,
    pub buf: [u8; 168],
    pub buf_len: usize,
    pub rate: usize,
    pub ds: u8,
}

impl KeccakSponge {
    pub open spec fn wf(&self) -> bool {
        spec_valid_rate(self.rate as int) && self.buf_len < self.rate
    }
}

/// `(rate, buf_len, state, buf)` is the sponge state after absorbing exactly `msg`.
pub open spec fn spec_sponge_parts(
    rate: int,
    buf_len: int,
    st: Seq<u64>,
    buf: Seq<u8>,
    msg: Seq<u8>,
) -> bool {
    spec_valid_rate(rate) && buf.len() >= rate && buf_len == (msg.len() as int) % rate && st
        == spec_absorb_blocks(
        spec_zero_state(),
        msg.subrange(0, (msg.len() as int) - buf_len),
        rate,
    ) && (forall|k: int| 0 <= k < buf_len ==> #[trigger] buf[k] == msg[(msg.len() as int) - buf_len + k])
}

pub open spec fn spec_sponge_matches(h: &KeccakSponge, msg: Seq<u8>) -> bool {
    spec_sponge_parts(h.rate as int, h.buf_len as int, h.state@, h.buf@, msg)
}

/// One-byte step of the sponge invariant.
proof fn lemma_sponge_push_step(
    rate: int,
    m: Seq<u8>,
    b: u8,
    old_len: int,
    old_state: Seq<u64>,
    old_buf: Seq<u8>,
    new_len: int,
    new_state: Seq<u64>,
    new_buf: Seq<u8>,
)
    requires
        spec_sponge_parts(rate, old_len, old_state, old_buf, m),
        old_len < rate,
        new_buf == old_buf.update(old_len, b),
        old_len + 1 < rate ==> (new_len == old_len + 1 && new_state == old_state),
        old_len + 1 == rate ==> (new_len == 0 && new_state == spec_keccak_f1600(
            spec_xor_block(old_state, new_buf, rate),
        )),
    ensures
        spec_sponge_parts(rate, new_len, new_state, new_buf, m.push(b)),
{
    let len = m.len() as int;
    let full = len - old_len;
    let m2 = m.push(b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, rate);
    let q = len / rate;
    assert(len == rate * q + old_len);
    assert(m2.len() as int == len + 1);
    if old_len + 1 < rate {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(len + 1, rate, q, old_len + 1);
        assert((len + 1) % rate == old_len + 1);
        assert(m2.subrange(0, full) =~= m.subrange(0, full));
        assert forall|k: int| 0 <= k < new_len implies new_buf[k] == m2[(len + 1) - new_len + k] by {
            if k < old_len {
                assert(new_buf[k] == old_buf[k]);
                assert(old_buf[k] == m[full + k]);
            } else {
                assert(k == old_len);
            }
        }
    } else {
        assert(old_len + 1 == rate);
        assert(len + 1 == (q + 1) * rate + 0) by (nonlinear_arith)
            requires
                len == rate * q + old_len,
                old_len + 1 == rate,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(len + 1, rate, q + 1, 0);
        assert((len + 1) % rate == 0);
        assert(m2.len() as int - rate == full);
        assert(m2.subrange(0, full) =~= m.subrange(0, full));
        assert(m2.subrange(0, (len + 1) - 0) =~= m2);
        lemma_absorb_blocks_step(spec_zero_state(), m2, rate);
        let blk = m2.subrange(full, len + 1);
        assert(blk.len() == rate);
        assert forall|k: int| 0 <= k < rate implies new_buf[k] == blk[k] by {
            if k < old_len {
                assert(new_buf[k] == old_buf[k]);
                assert(old_buf[k] == m[full + k]);
            } else {
                assert(k == old_len);
            }
        }
        lemma_xor_block_congr(old_state, new_buf, blk, rate);
    }
}

/// An all-zero sponge (empty buffer, valid rate) has absorbed the empty message.
pub proof fn lemma_sponge_matches_empty(h: &KeccakSponge)
    requires
        spec_valid_rate(h.rate as int),
        h.buf_len == 0,
        forall|k: int| 0 <= k < 25 ==> h.state@[k] == 0u64,
    ensures
        spec_sponge_matches(h, Seq::empty()),
{
    let e = Seq::<u8>::empty();
    assert(e.subrange(0, 0) =~= e);
    lemma_absorb_blocks_short(spec_zero_state(), e, h.rate as int);
    assert(h.state@ =~= spec_zero_state());
}

impl KeccakSponge {
    pub fn new(rate: usize, ds: u8) -> (s: KeccakSponge)
        requires
            spec_valid_rate(rate as int),
        ensures
            s.wf(),
            s.rate == rate,
            s.ds == ds,
            spec_sponge_matches(&s, Seq::empty()),
    {
        let s = KeccakSponge { state: [0u64; 25], buf: [0u8; 168], buf_len: 0, rate, ds };
        proof {
            let e = Seq::<u8>::empty();
            assert(e.subrange(0, 0) =~= e);
            lemma_absorb_blocks_short(spec_zero_state(), e, rate as int);
            assert(s.state@ =~= spec_zero_state());
        }
        s
    }

    /// Absorb a single byte.
    #[inline]
    fn push_byte(&mut self, b: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rate == old(self).rate,
            final(self).ds == old(self).ds,
            forall|m: Seq<u8>|
                #[trigger] spec_sponge_matches(old(self), m) ==> spec_sponge_matches(
                    final(self),
                    m.push(b),
                ),
    {
        let ghost before = *self;
        if self.buf_len >= 168 || self.rate > 168 || self.rate == 0 {
            return;
        }
        self.buf[self.buf_len] = b;
        self.buf_len += 1;
        let ghost buf1 = self.buf@;
        if self.buf_len == self.rate {
            absorb_block(&mut self.state, &self.buf, self.rate);
            self.buf_len = 0;
        }
        proof {
            assert forall|m: Seq<u8>| spec_sponge_matches(&before, m) implies spec_sponge_matches(
                self,
                m.push(b),
            ) by {
                assert(buf1 == before.buf@.update(before.buf_len as int, b));
                lemma_sponge_push_step(
                    before.rate as int,
                    m,
                    b,
                    before.buf_len as int,
                    before.state@,
                    before.buf@,
                    self.buf_len as int,
                    self.state@,
                    self.buf@,
                );
            }
        }
    }

    /// Absorb `data`.
    #[inline(never)]
    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rate == old(self).rate,
            final(self).ds == old(self).ds,
            forall|prev: Seq<u8>|
                #[trigger] spec_sponge_matches(old(self), prev) ==> spec_sponge_matches(
                    final(self),
                    prev + data@,
                ),
            spec_sponge_matches(old(self), Seq::empty()) ==> spec_sponge_matches(
                final(self),
                data@,
            ),
    {
        let n = data.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == data@.len(),
                self.wf(),
                self.rate == old(self).rate,
                self.ds == old(self).ds,
                forall|prev: Seq<u8>|
                    #[trigger] spec_sponge_matches(old(self), prev) ==> spec_sponge_matches(
                        self,
                        prev + data@.subrange(0, i as int),
                    ),
            decreases n - i,
        {
            let ghost before = *self;
            self.push_byte(data[i]);
            proof {
                assert forall|prev: Seq<u8>| spec_sponge_matches(old(self), prev) implies spec_sponge_matches(
                    self,
                    prev + data@.subrange(0, (i + 1) as int),
                ) by {
                    let m = prev + data@.subrange(0, i as int);
                    assert(spec_sponge_matches(&before, m));
                    assert(m.push(data@[i as int]) =~= prev + data@.subrange(0, (i + 1) as int));
                }
            }
            i += 1;
        }
        proof {
            assert(data@.subrange(0, n as int) =~= data@);
            assert forall|prev: Seq<u8>| spec_sponge_matches(old(self), prev) implies spec_sponge_matches(
                self,
                prev + data@,
            ) by {
                assert(prev + data@.subrange(0, n as int) =~= prev + data@);
            }
            if spec_sponge_matches(old(self), Seq::empty()) {
                assert(Seq::<u8>::empty() + data@ =~= data@);
            }
        }
    }

    /// Scrub the state and buffer.
    #[inline]
    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).buf@[k] == 0u8,
            final(self).buf_len == 0,
            final(self).rate == old(self).rate,
            final(self).ds == old(self).ds,
    {
        zeroize_keccak_state(&mut self.state);
        zeroize_slice(&mut self.buf);
        self.buf_len = 0;
    }
}

// ---------------------------------------------------------------------------
// XOF (squeezing) state
// ---------------------------------------------------------------------------

/// Squeezing sponge. `buf[..rate]` caches the serialized state; the permutation for the
/// next block is applied lazily, only when another byte is requested.
pub struct KeccakXof {
    pub state: KeccakState,
    pub buf: [u8; 168],
    pub pos: usize,
    pub rate: usize,
}

impl KeccakXof {
    pub open spec fn wf(&self) -> bool {
        spec_valid_rate(self.rate as int) && self.pos <= self.rate
    }
}

/// `total` bytes of the output stream of the sponge whose post-absorb state is `s0` have been
/// squeezed.
pub open spec fn spec_xof_parts(
    rate: int,
    pos: int,
    st: Seq<u64>,
    buf: Seq<u8>,
    s0: Seq<u64>,
    total: int,
) -> bool {
    let blocks = if total == 0 {
        0int
    } else {
        (total - 1) / rate
    };
    spec_valid_rate(rate) && buf.len() >= rate && total >= 0 && pos == total - blocks * rate && st
        == spec_keccak_f_iter(s0, blocks as nat) && (forall|k: int|
        0 <= k < rate ==> #[trigger] buf[k] == spec_state_bytes(st)[k])
}

pub open spec fn spec_xof_matches(x: &KeccakXof, s0: Seq<u64>, total: nat) -> bool {
    spec_xof_parts(x.rate as int, x.pos as int, x.state@, x.buf@, s0, total as int)
}

/// One-byte step of the squeeze invariant.
proof fn lemma_xof_step(
    rate: int,
    s0: Seq<u64>,
    total: int,
    pos: int,
    st: Seq<u64>,
    buf: Seq<u8>,
    pos1: int,
    st1: Seq<u64>,
    buf1: Seq<u8>,
)
    requires
        spec_xof_parts(rate, pos, st, buf, s0, total),
        pos <= rate,
        pos == rate ==> (pos1 == 0 && st1 == spec_keccak_f1600(st) && buf1.len() >= rate
            && forall|k: int| 0 <= k < rate ==> #[trigger] buf1[k] == spec_state_bytes(st1)[k]),
        pos < rate ==> (pos1 == pos && st1 == st && buf1 == buf),
    ensures
        pos1 < rate,
        spec_xof_parts(rate, pos1 + 1, st1, buf1, s0, total + 1),
        buf1[pos1] == spec_keccak_squeeze_byte(s0, rate, total),
{
    assert(rate > 0);
    if total == 0 {
        assert(pos == 0);
        assert(0int / rate == 0);
        assert(0int % rate == 0);
        assert(spec_keccak_f_iter(s0, 0) == s0);
        assert(pos < rate);
        assert(st == s0);
        assert(buf1[0] == spec_state_bytes(s0)[0]);
        assert(spec_keccak_squeeze_byte(s0, rate, 0) == spec_state_bytes(
            spec_keccak_f_iter(s0, 0),
        )[0]);
        assert((total + 1 - 1) / rate == 0);
        assert(spec_xof_parts(rate, pos1 + 1, st1, buf1, s0, total + 1));
    } else {
        let blocks = (total - 1) / rate;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(total - 1, rate);
        let rem = (total - 1) % rate;
        assert(total - 1 == rate * blocks + rem);
        assert(pos == rem + 1);
        assert(0 <= rem < rate);
        if pos < rate {
            assert(total == blocks * rate + pos) by (nonlinear_arith)
                requires
                    total - 1 == rate * blocks + rem,
                    pos == rem + 1,
            ;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(total, rate, blocks, pos);
            assert(total / rate == blocks);
            assert(total % rate == pos);
            assert((total + 1 - 1) / rate == blocks);
            assert(pos1 == pos && st1 == st && buf1 == buf);
            assert(buf1[pos1] == spec_state_bytes(st1)[pos1]);
            assert(spec_keccak_squeeze_byte(s0, rate, total) == spec_state_bytes(
                spec_keccak_f_iter(s0, blocks as nat),
            )[pos]);
            assert(spec_xof_parts(rate, pos1 + 1, st1, buf1, s0, total + 1));
        } else {
            assert(pos == rate);
            assert(rem == rate - 1);
            assert(total == (blocks + 1) * rate + 0) by (nonlinear_arith)
                requires
                    total - 1 == rate * blocks + rem,
                    rem == rate - 1,
            ;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(total, rate, blocks + 1, 0);
            assert(total / rate == blocks + 1);
            assert(total % rate == 0);
            lemma_keccak_f_iter_succ(s0, blocks as nat);
            assert(((blocks + 1) as nat) == (blocks as nat) + 1);
            assert(st1 == spec_keccak_f_iter(s0, (blocks + 1) as nat));
            assert(buf1[pos1] == spec_state_bytes(st1)[0]);
            assert(spec_keccak_squeeze_byte(s0, rate, total) == spec_state_bytes(
                spec_keccak_f_iter(s0, (blocks + 1) as nat),
            )[0]);
            assert((total + 1 - 1) / rate == blocks + 1);
            assert(pos1 + 1 == (total + 1) - (blocks + 1) * rate) by (nonlinear_arith)
                requires
                    total == (blocks + 1) * rate,
                    pos1 == 0,
            ;
            assert(spec_xof_parts(rate, pos1 + 1, st1, buf1, s0, total + 1));
        }
    }
}

impl KeccakSponge {
    /// Pad, absorb the final block and switch to squeezing. Scrubs `self`.
    #[inline(never)]
    pub fn finalize_xof(&mut self) -> (x: KeccakXof)
        requires
            old(self).wf(),
        ensures
            x.wf(),
            x.rate == old(self).rate,
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(old(self), msg) ==> spec_xof_matches(
                    &x,
                    spec_keccak_absorb_final(msg, old(self).rate as int, old(self).ds),
                    0,
                ),
            forall|k: int| 0 <= k < 25 ==> final(self).state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).buf@[k] == 0u8,
            final(self).buf_len == 0,
            final(self).rate == old(self).rate,
            final(self).ds == old(self).ds,
    {
        let rem = self.buf_len;
        let rate = self.rate;
        if rem >= 168 || rate > 168 || rate == 0 {
            return KeccakXof { state: [0u64; 25], buf: [0u8; 168], pos: 0, rate: 168 };
        }
        let ghost old_buf = self.buf@;
        let ghost old_state = self.state@;
        self.buf[rem] = self.ds;
        let mut i: usize = rem + 1;
        while i < rate
            invariant
                rem + 1 <= i <= rate,
                rem == self.buf_len,
                rate == self.rate,
                self.wf(),
                self.buf@.len() == 168,
                forall|k: int| 0 <= k < rem ==> self.buf@[k] == old_buf[k],
                self.buf@[rem as int] == self.ds,
                forall|k: int| rem < k < i ==> self.buf@[k] == 0u8,
            decreases rate - i,
        {
            self.buf[i] = 0;
            i += 1;
        }
        let ghost b1 = self.buf@;
        self.buf[rate - 1] = self.buf[rate - 1] | 0x80;
        proof {
            let ds = self.ds;
            let r = rate as int;
            let rm = rem as int;
            assert(forall|v: u8| (v | 0u8) == v) by (bit_vector);
            assert(forall|v: u8| (0u8 | v) == v) by (bit_vector);
            if rm == r - 1 {
                assert(b1[r - 1] == ds);
            } else {
                assert(b1[r - 1] == 0u8);
            }
            assert forall|k: int| rm <= k < r implies self.buf@[k] == spec_pad_byte(
                rm,
                r,
                ds,
                k - rm,
            ) by {
                if k == r - 1 {
                    if rm == r - 1 {
                        assert(spec_pad_byte(rm, r, ds, 0) == (ds | 0x80u8));
                    } else {
                        assert(spec_pad_byte(rm, r, ds, k - rm) == (0u8 | 0x80u8));
                    }
                } else if k == rm {
                    assert(spec_pad_byte(rm, r, ds, 0) == (ds | 0u8));
                } else {
                    assert(spec_pad_byte(rm, r, ds, k - rm) == (0u8 | 0u8));
                }
            }
        }
        let ghost padded = self.buf@;
        absorb_block(&mut self.state, &self.buf, rate);
        let ghost s0 = self.state@;
        let mut xbuf = [0u8; 168];
        serialize_state(&self.state, &mut xbuf, rate);
        let x = KeccakXof { state: self.state, buf: xbuf, pos: 0, rate };
        let ghost ds_g = self.ds;
        proof {
            assert forall|msg: Seq<u8>| spec_sponge_matches(&*old(self), msg) implies spec_xof_matches(
                &x,
                spec_keccak_absorb_final(msg, rate as int, ds_g),
                0,
            ) by {
                lemma_finalize_absorb(
                    rate as int,
                    ds_g,
                    msg,
                    old_state,
                    old_buf,
                    padded,
                    rem as int,
                    s0,
                );
                assert(spec_keccak_f_iter(s0, 0) == s0);
            }
        }
        zeroize_keccak_state(&mut self.state);
        zeroize_slice(&mut self.buf);
        self.buf_len = 0;
        x
    }

    /// Pad, absorb the final block and switch to squeezing into `dst` in-place. Scrubs `self`.
    #[verifier::rlimit(40)]
    #[inline(never)]
    pub fn finalize_xof_into(&mut self, dst: &mut KeccakXof)
        requires
            old(self).wf(),
        ensures
            final(dst).wf(),
            final(dst).rate == old(self).rate,
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(old(self), msg) ==> spec_xof_matches(
                    final(dst),
                    spec_keccak_absorb_final(msg, old(self).rate as int, old(self).ds),
                    0,
                ),
            forall|k: int| 0 <= k < 25 ==> final(self).state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).buf@[k] == 0u8,
            final(self).buf_len == 0,
            final(self).rate == old(self).rate,
            final(self).ds == old(self).ds,
    {
        let rem = self.buf_len;
        let rate = self.rate;
        if rem >= 168 || rate > 168 || rate == 0 {
            dst.pos = 0;
            dst.rate = 168;
            return;
        }
        let ghost old_buf = self.buf@;
        let ghost old_state = self.state@;
        self.buf[rem] = self.ds;
        let mut i: usize = rem + 1;
        while i < rate
            invariant
                rem + 1 <= i <= rate,
                rem == self.buf_len,
                rate == self.rate,
                self.wf(),
                self.buf@.len() == 168,
                forall|k: int| 0 <= k < rem ==> self.buf@[k] == old_buf[k],
                self.buf@[rem as int] == self.ds,
                forall|k: int| rem < k < i ==> self.buf@[k] == 0u8,
            decreases rate - i,
        {
            self.buf[i] = 0;
            i += 1;
        }
        let ghost b1 = self.buf@;
        self.buf[rate - 1] = self.buf[rate - 1] | 0x80u8;
        proof {
            let rm = rem as int;
            let r = rate as int;
            let ds = self.ds;
            assert(forall|v: u8| (v | 0u8) == v) by (bit_vector);
            assert(forall|v: u8| (0u8 | v) == v) by (bit_vector);
            if rm == r - 1 {
                assert(b1[r - 1] == ds);
            } else {
                assert(b1[r - 1] == 0u8);
            }
            assert forall|k: int| rm <= k < r implies self.buf@[k] == spec_pad_byte(
                rm,
                r,
                ds,
                k - rm,
            ) by {
                if k == r - 1 {
                    if rm == r - 1 {
                        assert(spec_pad_byte(rm, r, ds, 0) == (ds | 0x80u8));
                    } else {
                        assert(spec_pad_byte(rm, r, ds, k - rm) == (0u8 | 0x80u8));
                    }
                } else if k == rm {
                    assert(spec_pad_byte(rm, r, ds, 0) == (ds | 0u8));
                } else {
                    assert(spec_pad_byte(rm, r, ds, k - rm) == (0u8 | 0u8));
                }
            }
            assert forall|k: int| 0 <= k < r implies self.buf@[k] == (
                if k < rm { old_buf[k] } else { spec_pad_byte(rm, r, ds, k - rm) }
            ) by {
                if k < rm {
                    assert(self.buf@[k] == b1[k]);
                    assert(b1[k] == old_buf[k]);
                }
            }
        }
        let ghost padded = self.buf@;
        absorb_block(&mut self.state, &self.buf, rate);
        let ghost s0 = self.state@;
        let mut si: usize = 0;
        while si < 25
            invariant
                0 <= si <= 25,
                dst.state@.len() == 25,
                self.state@.len() == 25,
                forall|k: int| 0 <= k < si ==> dst.state@[k] == self.state@[k],
            decreases 25 - si,
        {
            dst.state[si] = self.state[si];
            si += 1;
        }
        proof {
            assert(dst.state@ =~= self.state@);
        }
        serialize_state(&self.state, &mut dst.buf, rate);
        dst.pos = 0;
        dst.rate = rate;
        let ghost ds_g = self.ds;
        proof {
            assert forall|msg: Seq<u8>| spec_sponge_matches(&*old(self), msg) implies spec_xof_matches(
                dst,
                spec_keccak_absorb_final(msg, rate as int, ds_g),
                0,
            ) by {
                lemma_finalize_absorb(
                    rate as int,
                    ds_g,
                    msg,
                    old_state,
                    old_buf,
                    padded,
                    rem as int,
                    s0,
                );
                assert(spec_keccak_f_iter(s0, 0) == s0);
            }
        }
        zeroize_keccak_state(&mut self.state);
        zeroize_slice(&mut self.buf);
        self.buf_len = 0;
    }
}

/// The padded final block absorbs to `absorb_final(msg)`.
proof fn lemma_finalize_absorb(
    rate: int,
    ds: u8,
    msg: Seq<u8>,
    old_state: Seq<u64>,
    old_buf: Seq<u8>,
    padded: Seq<u8>,
    rem: int,
    new_state: Seq<u64>,
)
    requires
        spec_sponge_parts(rate, rem, old_state, old_buf, msg),
        padded.len() >= rate,
        forall|k: int| 0 <= k < rem ==> padded[k] == old_buf[k],
        forall|k: int| rem <= k < rate ==> padded[k] == spec_pad_byte(rem, rate, ds, k - rem),
        new_state == spec_keccak_f1600(spec_xor_block(old_state, padded, rate)),
    ensures
        new_state == spec_keccak_absorb_final(msg, rate, ds),
{
    let len = msg.len() as int;
    let full = len - rem;
    let pad = spec_keccak_pad(msg, rate, ds);
    assert(pad.len() as int == full + rate);
    assert(pad.len() as int >= rate);
    lemma_absorb_blocks_step(spec_zero_state(), pad, rate);
    assert(pad.subrange(0, pad.len() - rate) =~= msg.subrange(0, full));
    let blk = pad.subrange(pad.len() - rate, pad.len() as int);
    assert(blk.len() == rate);
    assert forall|k: int| 0 <= k < rate implies padded[k] == blk[k] by {
        if k < rem {
            assert(padded[k] == old_buf[k]);
            assert(old_buf[k] == msg[full + k]);
            assert(blk[k] == pad[full + k]);
        } else {
            assert(blk[k] == pad[full + k]);
            assert(pad[full + k] == spec_pad_tail(rem, rate, ds)[k - rem]);
        }
    }
    lemma_xor_block_congr(old_state, padded, blk, rate);
}

impl KeccakXof {
    /// Squeeze `out.len()` more output bytes.
    #[inline(never)]
    pub fn squeeze(&mut self, out: &mut [u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rate == old(self).rate,
            final(out)@.len() == old(out)@.len(),
            forall|s0: Seq<u64>, total: nat|
                #[trigger] spec_xof_matches(old(self), s0, total) ==> (spec_xof_matches(
                    final(self),
                    s0,
                    total + old(out)@.len(),
                ) && forall|j: int|
                    0 <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == spec_keccak_squeeze_byte(
                        s0,
                        old(self).rate as int,
                        total as int + j,
                    )),
    {
        if self.rate > 168 || self.rate == 0 {
            return;
        }
        let n = out.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == out@.len(),
                out@.len() == old(out)@.len(),
                self.wf(),
                self.rate == old(self).rate,
                forall|s0: Seq<u64>, total: nat|
                    #[trigger] spec_xof_matches(old(self), s0, total) ==> (spec_xof_matches(
                        self,
                        s0,
                        total + (i as nat),
                    ) && forall|j: int|
                        0 <= j < i ==> #[trigger] out@[j] == spec_keccak_squeeze_byte(
                            s0,
                            old(self).rate as int,
                            total as int + j,
                        )),
            decreases n - i,
        {
            let ghost before = *self;
            if self.pos == self.rate {
                keccak_f1600(&mut self.state);
                serialize_state(&self.state, &mut self.buf, self.rate);
                self.pos = 0;
            }
            let ghost mid = *self;
            if self.pos >= 168 {
                return;
            }
            let byte = self.buf[self.pos];
            let ghost out_before = out@;
            out[i] = byte;
            self.pos += 1;
            proof {
                assert forall|s0: Seq<u64>, total: nat| spec_xof_matches(old(self), s0, total) implies (
                    spec_xof_matches(self, s0, total + ((i + 1) as nat)) && forall|j: int|
                    0 <= j < i + 1 ==> out@[j] == spec_keccak_squeeze_byte(
                        s0,
                        old(self).rate as int,
                        total as int + j,
                    )) by {
                    assert(spec_xof_matches(&before, s0, total + (i as nat)));
                    lemma_xof_step(
                        before.rate as int,
                        s0,
                        (total + i) as int,
                        before.pos as int,
                        before.state@,
                        before.buf@,
                        mid.pos as int,
                        mid.state@,
                        mid.buf@,
                    );
                    assert forall|j: int| 0 <= j < i + 1 implies out@[j] == spec_keccak_squeeze_byte(
                        s0,
                        old(self).rate as int,
                        total as int + j,
                    ) by {
                        if j < i {
                            assert(out@[j] == out_before[j]);
                        }
                    }
                }
            }
            i += 1;
        }
    }

    /// Scrub the state and buffer.
    #[inline]
    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).buf@[k] == 0u8,
            final(self).pos == 0,
            final(self).rate == old(self).rate,
    {
        zeroize_keccak_state(&mut self.state);
        zeroize_slice(&mut self.buf);
        self.pos = 0;
    }
}

// ---------------------------------------------------------------------------
// SHA3-256 / SHA3-512 / SHAKE128 / SHAKE256 streaming wrappers
// ---------------------------------------------------------------------------

/// Streaming SHA3-256 (FIPS 202).
pub struct Sha3_256 {
    pub inner: KeccakSponge,
}

impl Sha3_256 {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 136 && self.inner.ds == 0x06u8
    }

    pub fn new() -> (s: Sha3_256)
        ensures
            s.wf(),
            spec_sponge_matches(&s.inner, Seq::empty()),
    {
        Sha3_256 { inner: KeccakSponge::new(SHA3_256_RATE, SHA3_DS) }
    }

    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|prev: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, prev) ==> spec_sponge_matches(
                    &final(self).inner,
                    prev + data@,
                ),
            spec_sponge_matches(&old(self).inner, Seq::empty()) ==> spec_sponge_matches(
                &final(self).inner,
                data@,
            ),
    {
        self.inner.update(data);
    }

    /// Finish and return the digest. Scrubs `self`.
    pub fn finalize(&mut self) -> (out: [u8; 32])
        requires
            old(self).wf(),
        ensures
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, msg) ==> out@ == spec_sha3_256(msg),
    {
        let ghost inner0 = self.inner;
        let mut x = self.inner.finalize_xof();
        let ghost x0 = x;
        let mut out = [0u8; 32];
        x.squeeze(&mut out);
        x.zeroize();
        proof {
            assert forall|msg: Seq<u8>| spec_sponge_matches(&inner0, msg) implies out@ == spec_sha3_256(msg) by {
                let s0 = spec_keccak_absorb_final(msg, 136, 0x06u8);
                assert(spec_xof_matches(&x0, s0, 0));
                assert(out@ =~= spec_sha3_256(msg));
            }
        }
        out
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

/// Streaming SHA3-512 (FIPS 202).
pub struct Sha3_512 {
    pub inner: KeccakSponge,
}

impl Sha3_512 {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 72 && self.inner.ds == 0x06u8
    }

    pub fn new() -> (s: Sha3_512)
        ensures
            s.wf(),
            spec_sponge_matches(&s.inner, Seq::empty()),
    {
        Sha3_512 { inner: KeccakSponge::new(SHA3_512_RATE, SHA3_DS) }
    }

    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|prev: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, prev) ==> spec_sponge_matches(
                    &final(self).inner,
                    prev + data@,
                ),
            spec_sponge_matches(&old(self).inner, Seq::empty()) ==> spec_sponge_matches(
                &final(self).inner,
                data@,
            ),
    {
        self.inner.update(data);
    }

    pub fn finalize(&mut self) -> (out: [u8; 64])
        requires
            old(self).wf(),
        ensures
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, msg) ==> out@ == spec_sha3_512(msg),
    {
        let ghost inner0 = self.inner;
        let mut x = self.inner.finalize_xof();
        let ghost x0 = x;
        let mut out = [0u8; 64];
        x.squeeze(&mut out);
        x.zeroize();
        proof {
            assert forall|msg: Seq<u8>| spec_sponge_matches(&inner0, msg) implies out@ == spec_sha3_512(msg) by {
                let s0 = spec_keccak_absorb_final(msg, 72, 0x06u8);
                assert(spec_xof_matches(&x0, s0, 0));
                assert(out@ =~= spec_sha3_512(msg));
            }
        }
        out
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

/// Streaming SHAKE128 absorb side.
pub struct Shake128 {
    pub inner: KeccakSponge,
}

/// SHAKE128 squeeze side (incremental).
pub struct Shake128Xof {
    pub inner: KeccakXof,
}

impl Shake128 {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 168 && self.inner.ds == 0x1fu8
    }

    pub fn new() -> (s: Shake128)
        ensures
            s.wf(),
            spec_sponge_matches(&s.inner, Seq::empty()),
    {
        Shake128 { inner: KeccakSponge::new(SHAKE128_RATE, SHAKE_DS) }
    }

    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|prev: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, prev) ==> spec_sponge_matches(
                    &final(self).inner,
                    prev + data@,
                ),
            spec_sponge_matches(&old(self).inner, Seq::empty()) ==> spec_sponge_matches(
                &final(self).inner,
                data@,
            ),
    {
        self.inner.update(data);
    }

    /// Switch to squeezing. Scrubs `self`.
    pub fn finalize_xof(&mut self) -> (x: Shake128Xof)
        requires
            old(self).wf(),
        ensures
            x.wf(),
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, msg) ==> spec_xof_matches(
                    &x.inner,
                    spec_keccak_absorb_final(msg, 168, 0x1fu8),
                    0,
                ),
    {
        Shake128Xof { inner: self.inner.finalize_xof() }
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

impl Shake128Xof {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 168
    }

    #[inline(never)]
    pub fn squeeze(&mut self, out: &mut [u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(out)@.len() == old(out)@.len(),
            forall|s0: Seq<u64>, total: nat|
                #[trigger] spec_xof_matches(&old(self).inner, s0, total) ==> (spec_xof_matches(
                    &final(self).inner,
                    s0,
                    total + old(out)@.len(),
                ) && forall|j: int|
                    0 <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == spec_keccak_squeeze_byte(
                        s0,
                        168,
                        total as int + j,
                    )),
    {
        self.inner.squeeze(out);
    }

    /// Squeeze exactly one 168-byte rate block.
    pub fn squeeze_block(&mut self, out: &mut [u8; 168])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|s0: Seq<u64>, total: nat|
                #[trigger] spec_xof_matches(&old(self).inner, s0, total) ==> (spec_xof_matches(
                    &final(self).inner,
                    s0,
                    total + 168,
                ) && forall|j: int|
                    0 <= j < 168 ==> #[trigger] final(out)@[j] == spec_keccak_squeeze_byte(
                        s0,
                        168,
                        total as int + j,
                    )),
    {
        self.inner.squeeze(out);
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

/// Streaming SHAKE256 absorb side.
pub struct Shake256 {
    pub inner: KeccakSponge,
}

/// SHAKE256 squeeze side (incremental).
pub struct Shake256Xof {
    pub inner: KeccakXof,
}

impl Shake256 {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 136 && self.inner.ds == 0x1fu8
    }

    pub fn new() -> (s: Shake256)
        ensures
            s.wf(),
            spec_sponge_matches(&s.inner, Seq::empty()),
    {
        Shake256 { inner: KeccakSponge::new(SHAKE256_RATE, SHAKE_DS) }
    }

    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|prev: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, prev) ==> spec_sponge_matches(
                    &final(self).inner,
                    prev + data@,
                ),
            spec_sponge_matches(&old(self).inner, Seq::empty()) ==> spec_sponge_matches(
                &final(self).inner,
                data@,
            ),
    {
        self.inner.update(data);
    }

    pub fn finalize_xof(&mut self) -> (x: Shake256Xof)
        requires
            old(self).wf(),
        ensures
            x.wf(),
            forall|msg: Seq<u8>|
                #[trigger] spec_sponge_matches(&old(self).inner, msg) ==> spec_xof_matches(
                    &x.inner,
                    spec_keccak_absorb_final(msg, 136, 0x1fu8),
                    0,
                ),
    {
        Shake256Xof { inner: self.inner.finalize_xof() }
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

impl Shake256Xof {
    pub open spec fn wf(&self) -> bool {
        self.inner.wf() && self.inner.rate == 136
    }

    #[inline(never)]
    pub fn squeeze(&mut self, out: &mut [u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(out)@.len() == old(out)@.len(),
            forall|s0: Seq<u64>, total: nat|
                #[trigger] spec_xof_matches(&old(self).inner, s0, total) ==> (spec_xof_matches(
                    &final(self).inner,
                    s0,
                    total + old(out)@.len(),
                ) && forall|j: int|
                    0 <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == spec_keccak_squeeze_byte(
                        s0,
                        136,
                        total as int + j,
                    )),
    {
        self.inner.squeeze(out);
    }

    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 25 ==> final(self).inner.state@[k] == 0u64,
            forall|k: int| 0 <= k < 168 ==> final(self).inner.buf@[k] == 0u8,
    {
        self.inner.zeroize();
    }
}

// ---------------------------------------------------------------------------
// One-shot APIs (all internal state is scrubbed before returning)
// ---------------------------------------------------------------------------

/// SHA3-256 (FIPS 202) of `data`.
pub fn sha3_256(data: &[u8]) -> (out: [u8; 32])
    ensures
        out@ == spec_sha3_256(data@),
{
    let mut h = Sha3_256::new();
    h.update(data);
    proof {
        assert(Seq::<u8>::empty() + data@ =~= data@);
    }
    h.finalize()
}

/// SHA3-512 (FIPS 202) of `data`.
pub fn sha3_512(data: &[u8]) -> (out: [u8; 64])
    ensures
        out@ == spec_sha3_512(data@),
{
    let mut h = Sha3_512::new();
    h.update(data);
    h.finalize()
}

/// SHAKE128 (FIPS 202) of `data`, writing `out.len()` bytes.
pub fn shake128(data: &[u8], out: &mut [u8])
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == spec_shake128(data@, old(out)@.len()),
{
    let mut h = Shake128::new();
    h.update(data);
    let mut x = h.finalize_xof();
    let ghost x0 = x;
    x.squeeze(out);
    x.zeroize();
    proof {
        let s0 = spec_keccak_absorb_final(data@, 168, 0x1fu8);
        assert(spec_xof_matches(&x0.inner, s0, 0));
        assert(out@ =~= spec_shake128(data@, old(out)@.len()));
    }
}

/// SHAKE256 (FIPS 202) of `data`, writing `out.len()` bytes.
pub fn shake256(data: &[u8], out: &mut [u8])
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == spec_shake256(data@, old(out)@.len()),
{
    let mut h = Shake256::new();
    h.update(data);
    let mut x = h.finalize_xof();
    let ghost x0 = x;
    x.squeeze(out);
    x.zeroize();
    proof {
        let s0 = spec_keccak_absorb_final(data@, 136, 0x1fu8);
        assert(spec_xof_matches(&x0.inner, s0, 0));
        assert(out@ =~= spec_shake256(data@, old(out)@.len()));
    }
}

} // verus!

#[cfg(test)]
mod tests;
