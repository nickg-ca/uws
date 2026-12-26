//! FIPS 180-4 SHA-384 implementation and Verus equivalence proofs.

use vstd::prelude::*;

use crate::aead::{read_u64_be, write_u64_be};
use crate::sha256::u64_add;

verus! {


// ===========================================================================
// 1. FIPS 180-4 SHA-384 (`sha384`)
// ===========================================================================

pub open spec fn spec_rotr64(x: u64, n: u64) -> u64 {
    (x >> n) | (x << sub(64u64, n))
}

#[verifier::opaque]
pub open spec fn spec_ch64(x: u64, y: u64, z: u64) -> u64 {
    (x & y) ^ (!x & z)
}

#[verifier::opaque]
pub open spec fn spec_maj64(x: u64, y: u64, z: u64) -> u64 {
    (x & y) ^ (x & z) ^ (y & z)
}

#[verifier::opaque]
pub open spec fn spec_big_sigma0_64(x: u64) -> u64 {
    spec_rotr64(x, 28) ^ spec_rotr64(x, 34) ^ spec_rotr64(x, 39)
}

#[verifier::opaque]
pub open spec fn spec_big_sigma1_64(x: u64) -> u64 {
    spec_rotr64(x, 14) ^ spec_rotr64(x, 18) ^ spec_rotr64(x, 41)
}

#[verifier::opaque]
pub open spec fn spec_small_sigma0_64(x: u64) -> u64 {
    spec_rotr64(x, 1) ^ spec_rotr64(x, 8) ^ (x >> 7u64)
}

#[verifier::opaque]
pub open spec fn spec_small_sigma1_64(x: u64) -> u64 {
    spec_rotr64(x, 19) ^ spec_rotr64(x, 61) ^ (x >> 6u64)
}

pub open spec fn spec_u64_add(a: u64, b: u64) -> u64 {
    (((a as int) + (b as int)) % 0x1_0000_0000_0000_0000) as u64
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

pub open spec fn spec_u64_be_bytes(v: u64) -> Seq<u8> {
    seq![
        ((v >> 56u64) & 0xffu64) as u8,
        ((v >> 48u64) & 0xffu64) as u8,
        ((v >> 40u64) & 0xffu64) as u8,
        ((v >> 32u64) & 0xffu64) as u8,
        ((v >> 24u64) & 0xffu64) as u8,
        ((v >> 16u64) & 0xffu64) as u8,
        ((v >> 8u64) & 0xffu64) as u8,
        (v & 0xffu64) as u8,
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha384_iv() -> Seq<u64> {
    seq![
        0xcbbb9d5dc1059ed8u64,
        0x629a292a367cd507u64,
        0x9159015a3070dd17u64,
        0x152fecd8f70e5939u64,
        0x67332667ffc00b31u64,
        0x8eb44a8768581511u64,
        0xdb0c2e0d64f98fa7u64,
        0x47b5481dbefa4fa4u64,
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha384_k() -> Seq<u64> {
    seq![
        0x428a2f98d728ae22u64, 0x7137449123ef65cdu64, 0xb5c0fbcfec4d3b2fu64, 0xe9b5dba58189dbbcu64,
        0x3956c25bf348b538u64, 0x59f111f1b605d019u64, 0x923f82a4af194f9bu64, 0xab1c5ed5da6d8118u64,
        0xd807aa98a3030242u64, 0x12835b0145706fbeu64, 0x243185be4ee4b28cu64, 0x550c7dc3d5ffb4e2u64,
        0x72be5d74f27b896fu64, 0x80deb1fe3b1696b1u64, 0x9bdc06a725c71235u64, 0xc19bf174cf692694u64,
        0xe49b69c19ef14ad2u64, 0xefbe4786384f25e3u64, 0x0fc19dc68b8cd5b5u64, 0x240ca1cc77ac9c65u64,
        0x2de92c6f592b0275u64, 0x4a7484aa6ea6e483u64, 0x5cb0a9dcbd41fbd4u64, 0x76f988da831153b5u64,
        0x983e5152ee66dfabu64, 0xa831c66d2db43210u64, 0xb00327c898fb213fu64, 0xbf597fc7beef0ee4u64,
        0xc6e00bf33da88fc2u64, 0xd5a79147930aa725u64, 0x06ca6351e003826fu64, 0x142929670a0e6e70u64,
        0x27b70a8546d22ffcu64, 0x2e1b21385c26c926u64, 0x4d2c6dfc5ac42aedu64, 0x53380d139d95b3dfu64,
        0x650a73548baf63deu64, 0x766a0abb3c77b2a8u64, 0x81c2c92e47edaee6u64, 0x92722c851482353bu64,
        0xa2bfe8a14cf10364u64, 0xa81a664bbc423001u64, 0xc24b8b70d0f89791u64, 0xc76c51a30654be30u64,
        0xd192e819d6ef5218u64, 0xd69906245565a910u64, 0xf40e35855771202au64, 0x106aa07032bbd1b8u64,
        0x19a4c116b8d2d0c8u64, 0x1e376c085141ab53u64, 0x2748774cdf8eeb99u64, 0x34b0bcb5e19b48a8u64,
        0x391c0cb3c5c95a63u64, 0x4ed8aa4ae3418acbu64, 0x5b9cca4f7763e373u64, 0x682e6ff3d6b2b8a3u64,
        0x748f82ee5defb2fcu64, 0x78a5636f43172f60u64, 0x84c87814a1f0ab72u64, 0x8cc702081a6439ecu64,
        0x90befffa23631e28u64, 0xa4506cebde82bde9u64, 0xbef9a3f7b2c67915u64, 0xc67178f2e372532bu64,
        0xca273eceea26619cu64, 0xd186b8c721c0c207u64, 0xeada7dd6cde0eb1eu64, 0xf57d4f7fee6ed178u64,
        0x06f067aa72176fbau64, 0x0a637dc5a2c898a6u64, 0x113f9804bef90daeu64, 0x1b710b35131c471bu64,
        0x28db77f523047d84u64, 0x32caab7b40c72493u64, 0x3c9ebe0a15c9bebcu64, 0x431d67c49c100d4cu64,
        0x4cc5d4becb3e42b6u64, 0x597f299cfc657e2au64, 0x5fcb6fab3ad6faecu64, 0x6c44198c4a475817u64,
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha384_w(block: Seq<u8>, t: int) -> u64
    decreases (if t <= 0 { 0int } else { t }),
{
    if t < 0 {
        0u64
    } else if t < 16 {
        spec_read_u64_be(block, t * 8)
    } else {
        spec_u64_add(
            spec_u64_add(
                spec_u64_add(
                    spec_small_sigma1_64(spec_sha384_w(block, t - 2)),
                    spec_sha384_w(block, t - 7),
                ),
                spec_small_sigma0_64(spec_sha384_w(block, t - 15)),
            ),
            spec_sha384_w(block, t - 16),
        )
    }
}

#[verifier::opaque]
pub open spec fn spec_sha384_round1(st: Seq<u64>, kt: u64, wt: u64) -> Seq<u64> {
    let a = st[0];
    let b = st[1];
    let c = st[2];
    let d = st[3];
    let e = st[4];
    let f = st[5];
    let g = st[6];
    let h = st[7];
    let t1 = spec_u64_add(
        spec_u64_add(
            spec_u64_add(spec_u64_add(h, spec_big_sigma1_64(e)), spec_ch64(e, f, g)),
            kt,
        ),
        wt,
    );
    let t2 = spec_u64_add(spec_big_sigma0_64(a), spec_maj64(a, b, c));
    seq![
        spec_u64_add(t1, t2),
        a,
        b,
        c,
        spec_u64_add(d, t1),
        e,
        f,
        g,
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha384_rounds(st: Seq<u64>, block: Seq<u8>, rounds: nat) -> Seq<u64>
    decreases rounds,
{
    if rounds == 0 {
        st
    } else {
        let r = (rounds - 1) as int;
        let prev = spec_sha384_rounds(st, block, (rounds - 1) as nat);
        spec_sha384_round1(prev, spec_sha384_k()[r], spec_sha384_w(block, r))
    }
}

#[verifier::opaque]
pub open spec fn spec_sha384_compress(st: Seq<u64>, block: Seq<u8>) -> Seq<u64> {
    let r = spec_sha384_rounds(st, block.subrange(0, 128), 80);
    seq![
        spec_u64_add(st[0], r[0]),
        spec_u64_add(st[1], r[1]),
        spec_u64_add(st[2], r[2]),
        spec_u64_add(st[3], r[3]),
        spec_u64_add(st[4], r[4]),
        spec_u64_add(st[5], r[5]),
        spec_u64_add(st[6], r[6]),
        spec_u64_add(st[7], r[7]),
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha384_blocks(st: Seq<u64>, padded: Seq<u8>) -> Seq<u64>
    decreases padded.len(),
{
    if padded.len() < 128 {
        st
    } else {
        spec_sha384_blocks(
            spec_sha384_compress(st, padded.subrange(0, 128)),
            padded.subrange(128, padded.len() as int),
        )
    }
}

#[verifier::opaque]
pub open spec fn spec_sha384_pad(msg: Seq<u8>) -> Seq<u8> {
    let rem = (msg.len() as int) % 128;
    let zero_len: nat = if rem < 112 { (111 - rem) as nat } else { (239 - rem) as nat };
    let bit_len: nat = ((msg.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat;
    let hi: u64 = (bit_len / 0x1_0000_0000_0000_0000nat) as u64;
    let lo: u64 = (bit_len % 0x1_0000_0000_0000_0000nat) as u64;
    msg + seq![0x80u8] + Seq::new(zero_len, |_i: int| 0u8)
        + spec_u64_be_bytes(hi) + spec_u64_be_bytes(lo)
}

pub open spec fn spec_sha384_words_to_bytes(st: Seq<u64>) -> Seq<u8> {
    spec_u64_be_bytes(st[0]) + spec_u64_be_bytes(st[1])
        + spec_u64_be_bytes(st[2]) + spec_u64_be_bytes(st[3])
        + spec_u64_be_bytes(st[4]) + spec_u64_be_bytes(st[5])
}

/// FIPS 180-4 §5.1.2 / §5.3.4 / §6.5 SHA-384 digest over `msg` (48 bytes).
#[verifier::opaque]
pub open spec fn spec_sha384(msg: Seq<u8>) -> Seq<u8> {
    spec_sha384_words_to_bytes(spec_sha384_blocks(spec_sha384_iv(), spec_sha384_pad(msg)))
}

proof fn lemma_sha384_rounds_len(st: Seq<u64>, block: Seq<u8>, rounds: nat)
    requires
        st.len() == 8,
    ensures
        spec_sha384_rounds(st, block, rounds).len() == 8,
    decreases rounds,
{
    reveal(spec_sha384_rounds);
    reveal(spec_sha384_round1);
    if rounds > 0 {
        lemma_sha384_rounds_len(st, block, (rounds - 1) as nat);
    }
}

proof fn lemma_sha384_blocks_len(st: Seq<u64>, padded: Seq<u8>)
    requires
        st.len() == 8,
    ensures
        spec_sha384_blocks(st, padded).len() == 8,
    decreases padded.len(),
{
    reveal(spec_sha384_blocks);
    reveal(spec_sha384_compress);
    if padded.len() >= 128 {
        lemma_sha384_blocks_len(
            spec_sha384_compress(st, padded.subrange(0, 128)),
            padded.subrange(128, padded.len() as int),
        );
    }
}

pub proof fn lemma_sha384_blocks_step(st: Seq<u64>, prefix: Seq<u8>, blk: Seq<u8>)
    requires
        prefix.len() % 128 == 0,
        blk.len() == 128,
    ensures
        spec_sha384_blocks(st, prefix + blk)
            == spec_sha384_compress(spec_sha384_blocks(st, prefix), blk),
    decreases prefix.len(),
{
    reveal_with_fuel(spec_sha384_blocks, 2);
    if prefix.len() == 0 {
        assert((prefix + blk).subrange(0, 128) =~= blk);
        assert((prefix + blk).subrange(128, 128) =~= Seq::<u8>::empty());
        assert(spec_sha384_blocks(spec_sha384_compress(st, blk), Seq::<u8>::empty())
            == spec_sha384_compress(st, blk));
    } else {
        let head = prefix.subrange(0, 128);
        let tail = prefix.subrange(128, prefix.len() as int);
        assert((prefix + blk).subrange(0, 128) =~= head);
        assert((prefix + blk).subrange(128, (prefix + blk).len() as int) =~= tail + blk);
        lemma_sha384_blocks_step(spec_sha384_compress(st, head), tail, blk);
    }
}

proof fn lemma_sha384_compress_congr(st: Seq<u64>, b1: Seq<u8>, b2: Seq<u8>)
    requires
        b1.len() >= 128 && b2.len() >= 128,
        b1.subrange(0, 128) == b2.subrange(0, 128),
    ensures
        spec_sha384_compress(st, b1) == spec_sha384_compress(st, b2),
{
    reveal(spec_sha384_compress);
}

pub proof fn lemma_spec_sha384_len(msg: Seq<u8>)
    ensures
        spec_sha384(msg).len() == 48,
{
    reveal(spec_sha384);
    reveal(spec_sha384_iv);
    lemma_sha384_blocks_len(spec_sha384_iv(), spec_sha384_pad(msg));
}

proof fn lemma_sha384_w_init(full: Seq<u8>, t: int, v: u64)
    requires
        full.len() >= 128,
        0 <= t < 16,
        v == spec_read_u64_be(full, t * 8),
    ensures
        v == spec_sha384_w(full.subrange(0, 128), t),
{
    reveal(spec_sha384_w);
    let blk = full.subrange(0, 128);
    let off = t * 8;
    assert(blk[off] == full[off]
        && blk[off + 1] == full[off + 1]
        && blk[off + 2] == full[off + 2]
        && blk[off + 3] == full[off + 3]
        && blk[off + 4] == full[off + 4]
        && blk[off + 5] == full[off + 5]
        && blk[off + 6] == full[off + 6]
        && blk[off + 7] == full[off + 7]);
}

proof fn lemma_u64_mod_linear(a: u64, b: u64)
    ensures
        spec_u64_add(a, b) as int
            == if (a as int) + (b as int) >= 0x1_0000_0000_0000_0000 {
                (a as int) + (b as int) - 0x1_0000_0000_0000_0000
            } else {
                (a as int) + (b as int)
            },
{
    let x = a as int;
    let y = b as int;
    let m: int = 0x1_0000_0000_0000_0000;
    assert(((x + y) % m == if x + y >= m { x + y - m } else { x + y })
        && 0 <= (x + y) % m < m) by (nonlinear_arith)
        requires
            0 <= x < m,
            0 <= y < m,
            m == 0x1_0000_0000_0000_0000,
    ;
}

proof fn lemma_sha384_w_expand(
    blk: Seq<u8>,
    t: int,
    w16: u64,
    w15: u64,
    w7: u64,
    w2: u64,
    wi: u64,
)
    requires
        16 <= t < 80,
        w16 == spec_sha384_w(blk, t - 16),
        w15 == spec_sha384_w(blk, t - 15),
        w7 == spec_sha384_w(blk, t - 7),
        w2 == spec_sha384_w(blk, t - 2),
        wi == spec_u64_add(
            spec_u64_add(w16, spec_small_sigma0_64(w15)),
            spec_u64_add(w7, spec_small_sigma1_64(w2)),
        ),
    ensures
        wi == spec_sha384_w(blk, t),
{
    reveal(spec_sha384_w);
    let s0 = spec_small_sigma0_64(w15);
    let s1 = spec_small_sigma1_64(w2);
    let p1 = spec_u64_add(w16, s0);
    let p2 = spec_u64_add(w7, s1);
    let q1 = spec_u64_add(s1, w7);
    let q2 = spec_u64_add(q1, s0);
    lemma_u64_mod_linear(w16, s0);
    lemma_u64_mod_linear(w7, s1);
    lemma_u64_mod_linear(p1, p2);
    lemma_u64_mod_linear(s1, w7);
    lemma_u64_mod_linear(q1, s0);
    lemma_u64_mod_linear(q2, w16);
}

proof fn lemma_sha384_round_step(
    init: Seq<u64>,
    blk: Seq<u8>,
    r: nat,
    a0: u64,
    b0: u64,
    c0: u64,
    d0: u64,
    e0: u64,
    f0: u64,
    g0: u64,
    h0: u64,
    kt: u64,
    wt: u64,
    t1_a: u64,
    t1_b: u64,
    t1: u64,
    t2: u64,
    a1: u64,
    e1: u64,
)
    requires
        r < 80,
        seq![a0, b0, c0, d0, e0, f0, g0, h0] == spec_sha384_rounds(init, blk, r),
        kt == spec_sha384_k()[r as int],
        wt == spec_sha384_w(blk, r as int),
        t1_a == spec_u64_add(h0, spec_big_sigma1_64(e0)),
        t1_b == spec_u64_add(spec_ch64(e0, f0, g0), kt),
        t1 == spec_u64_add(spec_u64_add(t1_a, t1_b), wt),
        t2 == spec_u64_add(spec_big_sigma0_64(a0), spec_maj64(a0, b0, c0)),
        e1 == spec_u64_add(d0, t1),
        a1 == spec_u64_add(t1, t2),
    ensures
        seq![a1, a0, b0, c0, e1, e0, f0, g0] == spec_sha384_rounds(init, blk, r + 1),
{
    reveal(spec_sha384_rounds);
    reveal(spec_sha384_round1);
    assert(((r + 1 - 1) as nat) == r);
    let prev = spec_sha384_rounds(init, blk, r);
    assert(prev[0] == a0 && prev[1] == b0 && prev[2] == c0 && prev[3] == d0
        && prev[4] == e0 && prev[5] == f0 && prev[6] == g0 && prev[7] == h0);
    let chv = spec_ch64(e0, f0, g0);
    let u1 = spec_u64_add(t1_a, chv);
    lemma_u64_mod_linear(chv, kt);
    lemma_u64_mod_linear(t1_a, t1_b);
    lemma_u64_mod_linear(t1_a, chv);
    lemma_u64_mod_linear(u1, kt);
    assert(spec_u64_add(t1_a, t1_b) == spec_u64_add(u1, kt));
    assert(seq![a1, a0, b0, c0, e1, e0, f0, g0] =~= spec_sha384_rounds(init, blk, r + 1));
}

proof fn lemma_sha384_bitlen_u64(nu: u64)
    ensures
        (nu >> 61u64)
            == (((((nu as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
                / 0x1_0000_0000_0000_0000nat) as u64),
        (((nu & 0x1fff_ffff_ffff_ffffu64) << 3u64))
            == (((((nu as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
                % 0x1_0000_0000_0000_0000nat) as u64),
{
    let hi: u64 = nu >> 61u64;
    let lo: u64 = (nu & 0x1fff_ffff_ffff_ffffu64) << 3u64;
    assert(
        hi == nu / 0x2000_0000_0000_0000u64
            && lo == mul(nu % 0x2000_0000_0000_0000u64, 8u64)
    ) by (bit_vector)
        requires
            hi == (nu >> 61u64),
            lo == ((nu & 0x1fff_ffff_ffff_ffffu64) << 3u64),
    ;
    let nn: nat = nu as nat;
    let q: nat = nn / 0x2000_0000_0000_0000nat;
    let r: nat = nn % 0x2000_0000_0000_0000nat;
    assert(nn * 8 == q * 0x1_0000_0000_0000_0000nat + r * 8
        && r * 8 < 0x1_0000_0000_0000_0000nat
        && nn * 8 < 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
        && (nn * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat == nn * 8
        && (nn * 8) / 0x1_0000_0000_0000_0000nat == q
        && (nn * 8) % 0x1_0000_0000_0000_0000nat == r * 8) by (nonlinear_arith)
        requires
            nn < 0x1_0000_0000_0000_0000nat,
            q == nn / 0x2000_0000_0000_0000nat,
            r == nn % 0x2000_0000_0000_0000nat,
    ;
}

#[inline]
pub fn rotr64(x: u64, n: u64) -> (r: u64)
    requires
        1 <= n <= 63,
    ensures
        r == spec_rotr64(x, n),
{
    (x >> n) | (x << (64 - n))
}

#[inline]
pub fn ch64(x: u64, y: u64, z: u64) -> (r: u64)
    ensures
        r == spec_ch64(x, y, z),
{
    proof { reveal(spec_ch64); }
    (x & y) ^ (!x & z)
}

#[inline]
pub fn maj64(x: u64, y: u64, z: u64) -> (r: u64)
    ensures
        r == spec_maj64(x, y, z),
{
    proof { reveal(spec_maj64); }
    (x & y) ^ (x & z) ^ (y & z)
}

#[inline]
pub fn big_sigma0_64(x: u64) -> (r: u64)
    ensures
        r == spec_big_sigma0_64(x),
{
    proof { reveal(spec_big_sigma0_64); }
    rotr64(x, 28) ^ rotr64(x, 34) ^ rotr64(x, 39)
}

#[inline]
pub fn big_sigma1_64(x: u64) -> (r: u64)
    ensures
        r == spec_big_sigma1_64(x),
{
    proof { reveal(spec_big_sigma1_64); }
    rotr64(x, 14) ^ rotr64(x, 18) ^ rotr64(x, 41)
}

#[inline]
pub fn small_sigma0_64(x: u64) -> (r: u64)
    ensures
        r == spec_small_sigma0_64(x),
{
    proof { reveal(spec_small_sigma0_64); }
    rotr64(x, 1) ^ rotr64(x, 8) ^ (x >> 7)
}

#[inline]
pub fn small_sigma1_64(x: u64) -> (r: u64)
    ensures
        r == spec_small_sigma1_64(x),
{
    proof { reveal(spec_small_sigma1_64); }
    rotr64(x, 19) ^ rotr64(x, 61) ^ (x >> 6)
}

pub fn sha384_k() -> (k: [u64; 80])
    ensures
        k@ =~= spec_sha384_k(),
        k@ == spec_sha384_k(),
{
    proof { reveal(spec_sha384_k); }
    [
        0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
        0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
        0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
        0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
        0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
        0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
        0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
        0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
        0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
        0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
        0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
        0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
        0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
        0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
        0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
        0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
        0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
        0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
        0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
        0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
    ]
}

/// @ct_contract(id = Sha384CompressBlock, pub_alt(block), dae_len(block = 128), secret(block), entry_pub(state), exit_pub(state))
pub fn sha384_compress_block(state: &mut [u64; 8], block: &[u8])
    requires
        block@.len() >= 128,
    ensures
        final(state)@ == spec_sha384_compress(old(state)@, block@),
{
    let k_tbl = sha384_k();
    let mut w = [0u64; 16];

    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            block@.len() >= 128,
            forall|t: int|
                0 <= t < (i as int)
                    ==> #[trigger] w@[t] == spec_sha384_w(block@.subrange(0, 128), t),
        decreases 16 - i,
    {
        let ghost prev_w = w@;
        w[i] = read_u64_be(block, i * 8);
        proof {
            lemma_sha384_w_init(block@, i as int, w@[i as int]);
            assert forall|t: int| 0 <= t < (i + 1) as int implies
                #[trigger] w@[t] == spec_sha384_w(block@.subrange(0, 128), t) by {
                if t < i as int {
                    assert(w@[t] == prev_w[t]);
                }
            }
        }
        i += 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    proof {
        reveal(spec_sha384_rounds);
        assert(seq![a, b, c, d, e, f, g, h] =~= old(state)@);
        assert(spec_sha384_rounds(old(state)@, block@.subrange(0, 128), 0) == old(state)@);
    }

    let mut r: usize = 0;
    while r < 80
        invariant
            0 <= r <= 80,
            k_tbl@ == spec_sha384_k(),
            state@ == old(state)@,
            w@.len() == 16,
            forall|k: int|
                (if r < 16 { 0 } else { (r as int) - 16 }) <= k && k < (if r < 16 { 16 } else { r as int })
                    ==> #[trigger] w@[(k % 16) as int] == spec_sha384_w(block@.subrange(0, 128), k),
            seq![a, b, c, d, e, f, g, h]
                == spec_sha384_rounds(old(state)@, block@.subrange(0, 128), r as nat),
        decreases 80 - r,
    {
        let ghost a0 = a;
        let ghost b0 = b;
        let ghost c0 = c;
        let ghost d0 = d;
        let ghost e0 = e;
        let ghost f0 = f;
        let ghost g0 = g;
        let ghost h0 = h;
        let ghost prev_w = w@;
        let wt = if r < 16 {
            w[r]
        } else {
            let r1 = r + 1;
            let r9 = r + 9;
            let r14 = r + 14;
            let idx0 = r & 15;
            let idx1 = r1 & 15;
            let idx9 = r9 & 15;
            let idx14 = r14 & 15;
            proof {
                assert((r & 15usize) == (r % 16usize)) by (bit_vector)
                    requires 16usize <= r && r < 80usize;
                assert((r1 & 15usize) == (r1 % 16usize)) by (bit_vector)
                    requires 17usize <= r1 && r1 < 81usize;
                assert((r9 & 15usize) == (r9 % 16usize)) by (bit_vector)
                    requires 25usize <= r9 && r9 < 89usize;
                assert((r14 & 15usize) == (r14 % 16usize)) by (bit_vector)
                    requires 30usize <= r14 && r14 < 94usize;
                assert(((r as int) - 16) % 16 == (r as int) % 16);
                assert(((r as int) - 15) % 16 == (r1 as int) % 16);
                assert(((r as int) - 7) % 16 == (r9 as int) % 16);
                assert(((r as int) - 2) % 16 == (r14 as int) % 16);
            }
            let s0 = small_sigma0_64(w[idx1]);
            let s1 = small_sigma1_64(w[idx14]);
            let nw = u64_add(u64_add(w[idx0], s0), u64_add(w[idx9], s1));
            w[idx0] = nw;
            proof {
                lemma_sha384_w_expand(
                    block@.subrange(0, 128),
                    r as int,
                    prev_w[idx0 as int],
                    prev_w[idx1 as int],
                    prev_w[idx9 as int],
                    prev_w[idx14 as int],
                    nw,
                );
            }
            nw
        };
        proof {
            if r < 16 {
                assert((r as int) % 16 == (r as int));
            }
            assert(wt == spec_sha384_w(block@.subrange(0, 128), r as int));
            assert forall|k: int|
                (if r + 1 < 16 { 0 } else { (r as int) + 1 - 16 }) <= k && k < (if r + 1 < 16 { 16 } else { (r as int) + 1 })
                implies #[trigger] w@[(k % 16) as int] == spec_sha384_w(block@.subrange(0, 128), k)
            by {
                if r < 16 {
                    assert(w@ == prev_w);
                } else if k < (r as int) {
                    assert(k % 16 != (r as int) % 16);
                    assert(w@[(k % 16) as int] == prev_w[(k % 16) as int]);
                }
            }
        }
        let t1_a = u64_add(h, big_sigma1_64(e));
        let t1_b = u64_add(ch64(e, f, g), k_tbl[r]);
        let t1 = u64_add(u64_add(t1_a, t1_b), wt);
        let t2 = u64_add(big_sigma0_64(a), maj64(a, b, c));
        h = g;
        g = f;
        f = e;
        e = u64_add(d, t1);
        d = c;
        c = b;
        b = a;
        a = u64_add(t1, t2);
        proof {
            lemma_sha384_round_step(
                old(state)@,
                block@.subrange(0, 128),
                r as nat,
                a0,
                b0,
                c0,
                d0,
                e0,
                f0,
                g0,
                h0,
                k_tbl@[r as int],
                wt,
                t1_a,
                t1_b,
                t1,
                t2,
                a,
                e,
            );
        }
        r += 1;
    }

    state[0] = u64_add(state[0], a);
    state[1] = u64_add(state[1], b);
    state[2] = u64_add(state[2], c);
    state[3] = u64_add(state[3], d);
    state[4] = u64_add(state[4], e);
    state[5] = u64_add(state[5], f);
    state[6] = u64_add(state[6], g);
    state[7] = u64_add(state[7], h);
    proof {
        reveal(spec_sha384_compress);
        assert(state@ =~= spec_sha384_compress(old(state)@, block@));
    }
}

proof fn lemma_sha384_pad_short(
    data: Seq<u8>,
    off: usize,
    rem: usize,
    pad: Seq<u8>,
    hi: u64,
    lo: u64,
    st_before: Seq<u64>,
    st_after: Seq<u64>,
)
    requires
        off + rem == data.len(),
        off % 128 == 0,
        rem < 112,
        pad.len() == 256,
        forall|k: int| 0 <= k < (rem as int) ==> pad[k] == data[(off as int) + k],
        pad[rem as int] == 0x80u8,
        forall|k: int| (rem as int) + 1 <= k < 112 ==> pad[k] == 0u8,
        pad.subrange(112, 120) == spec_u64_be_bytes(hi),
        pad.subrange(120, 128) == spec_u64_be_bytes(lo),
        hi == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            / 0x1_0000_0000_0000_0000nat) as u64,
        lo == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            % 0x1_0000_0000_0000_0000nat) as u64,
        st_before == spec_sha384_blocks(spec_sha384_iv(), data.subrange(0, off as int)),
        st_after == spec_sha384_compress(st_before, pad.subrange(0, 128)),
    ensures
        st_after == spec_sha384_blocks(spec_sha384_iv(), spec_sha384_pad(data)),
{
    reveal(spec_sha384_pad);
    assert((data.len() as int) % 128 == rem as int);
    let b1 = data.subrange(off as int, data.len() as int)
        + seq![0x80u8]
        + Seq::new((111 - (rem as int)) as nat, |_k: int| 0u8)
        + spec_u64_be_bytes(hi)
        + spec_u64_be_bytes(lo);
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(0, 128)[k] == b1[k] by {
        if k < rem as int {
            assert(b1[k] == data[(off as int) + k]);
        } else if k == rem as int {
            assert(b1[k] == 0x80u8);
        } else if k < 112 {
            assert(b1[k] == 0u8);
        } else if k < 120 {
            assert(pad.subrange(0, 128)[k] == pad.subrange(112, 120)[k - 112]);
            assert(b1[k] == spec_u64_be_bytes(hi)[k - 112]);
        } else {
            assert(pad.subrange(0, 128)[k] == pad.subrange(120, 128)[k - 120]);
            assert(b1[k] == spec_u64_be_bytes(lo)[k - 120]);
        }
    }
    assert(pad.subrange(0, 128) =~= b1);
    lemma_sha384_compress_congr(st_before, pad.subrange(0, 128), b1);
    let full_prefix = data.subrange(0, off as int);
    assert(full_prefix + b1 =~= spec_sha384_pad(data));
    lemma_sha384_blocks_step(spec_sha384_iv(), full_prefix, b1);
}

proof fn lemma_sha384_pad_long(
    data: Seq<u8>,
    off: usize,
    rem: usize,
    pad: Seq<u8>,
    hi: u64,
    lo: u64,
    st_before: Seq<u64>,
    st_mid: Seq<u64>,
    st_after: Seq<u64>,
)
    requires
        off + rem == data.len(),
        off % 128 == 0,
        112 <= rem < 128,
        pad.len() == 256,
        forall|k: int| 0 <= k < (rem as int) ==> pad[k] == data[(off as int) + k],
        pad[rem as int] == 0x80u8,
        forall|k: int| (rem as int) + 1 <= k < 240 ==> pad[k] == 0u8,
        pad.subrange(240, 248) == spec_u64_be_bytes(hi),
        pad.subrange(248, 256) == spec_u64_be_bytes(lo),
        hi == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            / 0x1_0000_0000_0000_0000nat) as u64,
        lo == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            % 0x1_0000_0000_0000_0000nat) as u64,
        st_before == spec_sha384_blocks(spec_sha384_iv(), data.subrange(0, off as int)),
        st_mid == spec_sha384_compress(st_before, pad.subrange(0, 128)),
        st_after == spec_sha384_compress(st_mid, pad.subrange(128, 256)),
    ensures
        st_after == spec_sha384_blocks(spec_sha384_iv(), spec_sha384_pad(data)),
{
    reveal(spec_sha384_pad);
    assert((data.len() as int) % 128 == rem as int);
    let b1 = data.subrange(off as int, data.len() as int)
        + seq![0x80u8]
        + Seq::new((127 - (rem as int)) as nat, |_k: int| 0u8);
    let b2 = Seq::new(112, |_k: int| 0u8)
        + spec_u64_be_bytes(hi)
        + spec_u64_be_bytes(lo);
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(0, 128)[k] == b1[k] by {
        if k < rem as int {
            assert(b1[k] == data[(off as int) + k]);
        } else if k == rem as int {
            assert(b1[k] == 0x80u8);
        } else {
            assert(b1[k] == 0u8);
        }
    }
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(128, 256)[k] == b2[k] by {
        if k < 112 {
            assert(b2[k] == 0u8);
        } else if k < 120 {
            assert(pad.subrange(128, 256)[k] == pad.subrange(240, 248)[k - 112]);
            assert(b2[k] == spec_u64_be_bytes(hi)[k - 112]);
        } else {
            assert(pad.subrange(128, 256)[k] == pad.subrange(248, 256)[k - 120]);
            assert(b2[k] == spec_u64_be_bytes(lo)[k - 120]);
        }
    }
    assert(pad.subrange(0, 128) =~= b1);
    assert(pad.subrange(128, 256) =~= b2);
    lemma_sha384_compress_congr(st_before, pad.subrange(0, 128), b1);
    lemma_sha384_compress_congr(st_mid, pad.subrange(128, 256), b2);
    let full_prefix = data.subrange(0, off as int);
    lemma_sha384_blocks_step(spec_sha384_iv(), full_prefix, b1);
    lemma_sha384_blocks_step(spec_sha384_iv(), full_prefix + b1, b2);
    assert((full_prefix + b1) + b2 =~= spec_sha384_pad(data));
}

proof fn lemma_join_6x8_bytes(out: Seq<u8>, st: Seq<u64>)
    requires
        out.len() == 48,
        st.len() == 8,
        forall|w: int| 0 <= w < 6 ==> #[trigger] out.subrange(w * 8, w * 8 + 8) == spec_u64_be_bytes(st[w]),
    ensures
        out == spec_sha384_words_to_bytes(st),
{
    assert forall|i: int| 0 <= i < 48 implies #[trigger] out[i] == spec_sha384_words_to_bytes(st)[i] by {
        let w = i / 8;
        let sub = out.subrange(w * 8, w * 8 + 8);
        assert(sub == spec_u64_be_bytes(st[w]));
        assert(out[i] == sub[i - w * 8]);
    }
    assert(out =~= spec_sha384_words_to_bytes(st));
}

/// Compute the 48-byte FIPS 180-4 SHA-384 digest of `data`.
/// @ct_contract(id = Sha384, pub_alt(data), len(data = 0..=16384), secret(data), exit_pub(sret))
pub fn sha384(data: &[u8]) -> (out: [u8; 48])
    ensures
        out@.len() == 48,
        out@ == spec_sha384(data@),
{
    let mut state: [u64; 8] = [
        0xcbbb9d5dc1059ed8,
        0x629a292a367cd507,
        0x9159015a3070dd17,
        0x152fecd8f70e5939,
        0x67332667ffc00b31,
        0x8eb44a8768581511,
        0xdb0c2e0d64f98fa7,
        0x47b5481dbefa4fa4,
    ];

    proof {
        reveal(spec_sha384_blocks);
        reveal(spec_sha384_iv);
        assert(state@ =~= spec_sha384_iv());
        assert(data@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(state@ == spec_sha384_blocks(spec_sha384_iv(), data@.subrange(0, 0)));
    }

    let n = data.len();
    let mut off: usize = 0;
    while n - off >= 128
        invariant
            0 <= off <= n,
            off % 128 == 0,
            n == data@.len(),
            state@ == spec_sha384_blocks(spec_sha384_iv(), data@.subrange(0, off as int)),
        decreases n - off,
    {
        sha384_compress_block(&mut state, &data[off..off + 128]);
        proof {
            let prefix = data@.subrange(0, off as int);
            let blk = data@.subrange(off as int, (off + 128) as int);
            lemma_sha384_blocks_step(spec_sha384_iv(), prefix, blk);
            assert(prefix + blk =~= data@.subrange(0, (off + 128) as int));
        }
        off = off + 128;
    }

    let rem = n - off;
    let mut pad = [0u8; 256];
    let mut i: usize = 0;
    while i < rem
        invariant
            0 <= i <= rem,
            rem < 128,
            off + rem == n,
            n == data@.len(),
            forall|k: int| 0 <= k < (i as int) ==> pad@[k] == data@[(off as int) + k],
            forall|k: int| (i as int) <= k < 256 ==> pad@[k] == 0u8,
        decreases rem - i,
    {
        let ghost prev_pad = pad@;
        pad[i] = data[off + i];
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies pad@[k] == data@[(off as int) + k] by {
                if k < i as int {
                    assert(pad@[k] == prev_pad[k]);
                }
            }
            assert forall|k: int| (i + 1) as int <= k < 256 implies pad@[k] == 0u8 by {
                assert(pad@[k] == prev_pad[k]);
            }
        }
        i += 1;
    }
    let ghost pad_before_80 = pad@;
    pad[rem] = 0x80;

    let bit_len_lo: u64 = ((n as u64) & 0x1fff_ffff_ffff_ffffu64) << 3;
    let bit_len_hi: u64 = (n as u64) >> 61;

    proof {
        lemma_sha384_bitlen_u64(n as u64);
        assert forall|k: int| 0 <= k < (rem as int) implies pad@[k] == data@[(off as int) + k] by {
            assert(pad@[k] == pad_before_80[k]);
        }
        assert forall|k: int| (rem as int) + 1 <= k < 256 implies pad@[k] == 0u8 by {
            assert(pad@[k] == pad_before_80[k]);
        }
    }

    if rem < 112 {
        write_u64_be(&mut pad, 112, bit_len_hi);
        let ghost pad_after_hi = pad@;
        write_u64_be(&mut pad, 120, bit_len_lo);
        let ghost st_before = state@;
        sha384_compress_block(&mut state, &pad[0..128]);
        proof {
            assert(pad_after_hi.subrange(112, 120) =~= spec_u64_be_bytes(bit_len_hi));
            assert(pad@.subrange(112, 120) =~= pad_after_hi.subrange(112, 120));
            assert(pad@.subrange(120, 128) =~= spec_u64_be_bytes(bit_len_lo));
            lemma_sha384_pad_short(data@, off, rem, pad@, bit_len_hi, bit_len_lo, st_before, state@);
        }
    } else {
        write_u64_be(&mut pad, 240, bit_len_hi);
        let ghost pad_after_hi = pad@;
        write_u64_be(&mut pad, 248, bit_len_lo);
        let ghost st_before = state@;
        sha384_compress_block(&mut state, &pad[0..128]);
        let ghost st_mid = state@;
        sha384_compress_block(&mut state, &pad[128..256]);
        proof {
            assert(pad_after_hi.subrange(240, 248) =~= spec_u64_be_bytes(bit_len_hi));
            assert(pad@.subrange(240, 248) =~= pad_after_hi.subrange(240, 248));
            assert(pad@.subrange(248, 256) =~= spec_u64_be_bytes(bit_len_lo));
            lemma_sha384_pad_long(data@, off, rem, pad@, bit_len_hi, bit_len_lo, st_before, st_mid, state@);
        }
    }

    proof {
        lemma_sha384_blocks_len(spec_sha384_iv(), spec_sha384_pad(data@));
    }
    let ghost st_final = state@;
    let mut out = [0u8; 48];
    let mut j: usize = 0;
    while j < 6
        invariant
            0 <= j <= 6,
            state@ == st_final,
            st_final == spec_sha384_blocks(spec_sha384_iv(), spec_sha384_pad(data@)),
            st_final.len() == 8,
            out@.len() == 48,
            forall|w: int|
                0 <= w < (j as int)
                    ==> #[trigger] out@.subrange(w * 8, w * 8 + 8) == spec_u64_be_bytes(st_final[w]),
        decreases 6 - j,
    {
        let ghost prev_out = out@;
        write_u64_be(&mut out, j * 8, state[j]);
        proof {
            let off8 = (j * 8) as int;
            assert(out@.subrange(off8, off8 + 8) =~= spec_u64_be_bytes(st_final[j as int]));
            assert forall|w: int| 0 <= w < (j + 1) as int implies
                #[trigger] out@.subrange(w * 8, w * 8 + 8) == spec_u64_be_bytes(st_final[w]) by {
                if w < j as int {
                    assert(out@.subrange(w * 8, w * 8 + 8) =~= prev_out.subrange(w * 8, w * 8 + 8));
                }
            }
        }
        j += 1;
    }
    proof {
        reveal(spec_sha384);
        lemma_join_6x8_bytes(out@, st_final);
    }
    out
}


} // verus!
