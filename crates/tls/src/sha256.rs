//! Verus-verified SHA-256 (FIPS 180-4), HMAC-SHA256 (RFC 2104), HKDF-SHA256
//! (RFC 5869), and TLS 1.3 `HKDF-Expand-Label` / `Derive-Secret` (RFC 8446 §7.1).

use vstd::prelude::*;

verus! {

pub open spec fn spec_u32_wadd(a: u32, b: u32) -> u32 {
    if (a as int) + (b as int) >= 0x1_0000_0000 {
        ((a as int) + (b as int) - 0x1_0000_0000) as u32
    } else {
        ((a as int) + (b as int)) as u32
    }
}

pub open spec fn spec_rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << sub(32u32, n))
}

#[verifier::opaque]
pub open spec fn spec_ch(x: u32, y: u32, z: u32) -> u32 {
    z ^ (x & (y ^ z))
}

#[verifier::opaque]
pub open spec fn spec_maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) | (z & (x ^ y))
}

#[verifier::opaque]
pub open spec fn spec_big_sigma0(x: u32) -> u32 {
    spec_rotr32(x, 2) ^ spec_rotr32(x, 13) ^ spec_rotr32(x, 22)
}

#[verifier::opaque]
pub open spec fn spec_big_sigma1(x: u32) -> u32 {
    spec_rotr32(x, 6) ^ spec_rotr32(x, 11) ^ spec_rotr32(x, 25)
}

#[verifier::opaque]
pub open spec fn spec_small_sigma0(x: u32) -> u32 {
    spec_rotr32(x, 7) ^ spec_rotr32(x, 18) ^ (x >> 3u32)
}

#[verifier::opaque]
pub open spec fn spec_small_sigma1(x: u32) -> u32 {
    spec_rotr32(x, 17) ^ spec_rotr32(x, 19) ^ (x >> 10u32)
}

pub open spec fn spec_read_u32_be(b: Seq<u8>, off: int) -> u32 {
    (((b[off] as nat) * 0x100_0000
        + (b[off + 1] as nat) * 0x1_0000
        + (b[off + 2] as nat) * 0x100
        + (b[off + 3] as nat)) as u32)
}

pub open spec fn spec_u32_be_bytes(v: u32) -> Seq<u8> {
    seq![
        ((v as nat) / 0x100_0000) as u8,
        (((v as nat) / 0x1_0000) % 0x100) as u8,
        (((v as nat) / 0x100) % 0x100) as u8,
        ((v as nat) % 0x100) as u8,
    ]
}

#[inline(always)]
pub fn u32_add(a: u32, b: u32) -> (r: u32)
    ensures
        r as int == ((a as int) + (b as int)) % 0x1_0000_0000,
{
    a.wrapping_add(b)
}

#[inline(always)]
pub fn u64_add(a: u64, b: u64) -> (r: u64)
    ensures
        r as int == ((a as int) + (b as int)) % 0x1_0000_0000_0000_0000,
{
    a.wrapping_add(b)
}

#[inline(always)]
pub fn rotr32(x: u32, n: u32) -> (r: u32)
    requires
        1 <= n <= 31,
    ensures
        r == spec_rotr32(x, n),
{
    (x >> n) | (x << (32 - n))
}

#[inline(always)]
pub fn ch(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_ch(x, y, z),
{
    proof { reveal(spec_ch); }
    z ^ (x & (y ^ z))
}

#[inline(always)]
pub fn maj(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_maj(x, y, z),
{
    proof { reveal(spec_maj); }
    (x & y) | (z & (x ^ y))
}

#[inline(always)]
pub fn big_sigma0(x: u32) -> (r: u32)
    ensures
        r == spec_big_sigma0(x),
{
    proof { reveal(spec_big_sigma0); }
    rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)
}

#[inline(always)]
pub fn big_sigma1(x: u32) -> (r: u32)
    ensures
        r == spec_big_sigma1(x),
{
    proof { reveal(spec_big_sigma1); }
    rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)
}

#[inline(always)]
pub fn small_sigma0(x: u32) -> (r: u32)
    ensures
        r == spec_small_sigma0(x),
{
    proof { reveal(spec_small_sigma0); }
    rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3)
}

#[inline(always)]
pub fn small_sigma1(x: u32) -> (r: u32)
    ensures
        r == spec_small_sigma1(x),
{
    proof { reveal(spec_small_sigma1); }
    rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10)
}

#[inline]
pub fn read_u32_be(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        (v as nat)
            == (b@[off as int] as nat) * 0x100_0000
                + (b@[(off + 1) as int] as nat) * 0x1_0000
                + (b@[(off + 2) as int] as nat) * 0x100
                + (b@[(off + 3) as int] as nat),
{
    let b0 = b[off];
    let b1 = b[off + 1];
    let b2 = b[off + 2];
    let b3 = b[off + 3];
    let v: u32 = ((b0 as u32) << 24)
        | ((b1 as u32) << 16)
        | ((b2 as u32) << 8)
        | (b3 as u32);
    assert(
        (v as u64)
            == add(
                add(
                    add(mul(b0 as u64, 0x100_0000u64), mul(b1 as u64, 0x1_0000u64)),
                    mul(b2 as u64, 0x100u64),
                ),
                b3 as u64,
            )
    ) by (bit_vector)
        requires
            v == (((b0 as u32) << 24u32)
                | ((b1 as u32) << 16u32)
                | ((b2 as u32) << 8u32)
                | (b3 as u32)),
    ;
    v
}

#[inline]
pub fn write_u32_be(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        (final(b)@[off as int] as nat) * 0x100_0000
            + (final(b)@[(off + 1) as int] as nat) * 0x1_0000
            + (final(b)@[(off + 2) as int] as nat) * 0x100
            + (final(b)@[(off + 3) as int] as nat) == (v as nat),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 4)
                ==> final(b)@[k] == old(b)@[k],
{
    let b0: u8 = ((v >> 24) & 0xff) as u8;
    let b1: u8 = ((v >> 16) & 0xff) as u8;
    let b2: u8 = ((v >> 8) & 0xff) as u8;
    let b3: u8 = (v & 0xff) as u8;
    assert(
        add(
            add(
                add(mul(b0 as u64, 0x100_0000u64), mul(b1 as u64, 0x1_0000u64)),
                mul(b2 as u64, 0x100u64),
            ),
            b3 as u64,
        ) == (v as u64)
    ) by (bit_vector)
        requires
            b0 == (((v >> 24u32) & 0xffu32) as u8),
            b1 == (((v >> 16u32) & 0xffu32) as u8),
            b2 == (((v >> 8u32) & 0xffu32) as u8),
            b3 == ((v & 0xffu32) as u8),
    ;
    b[off] = b0;
    b[off + 1] = b1;
    b[off + 2] = b2;
    b[off + 3] = b3;
}

pub const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
    0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
    0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
    0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
    0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
    0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

#[inline]
pub fn sha256_k() -> (k: [u32; 64]) {
    SHA256_K
}

pub open spec fn spec_sha256_iv() -> Seq<u32> {
    seq![
        0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32,
        0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32,
    ]
}

pub struct Sha256RegsSpec {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    pub e: u32,
    pub f: u32,
    pub g: u32,
    pub h: u32,
}

#[verifier::opaque]
pub open spec fn spec_sha256_sched_op(w0: u32, w1: u32, w9: u32, w14: u32) -> u32 {
    spec_u32_wadd(
        spec_u32_wadd(spec_u32_wadd(w0, spec_small_sigma0(w1)), w9),
        spec_small_sigma1(w14),
    )
}

#[verifier::opaque]
pub open spec fn spec_sha256_w(block: Seq<u8>, t: nat) -> u32
    decreases t,
{
    if t < 16 {
        spec_read_u32_be(block, (t * 4) as int)
    } else {
        spec_sha256_sched_op(
            spec_sha256_w(block, (t - 16) as nat),
            spec_sha256_w(block, (t - 15) as nat),
            spec_sha256_w(block, (t - 7) as nat),
            spec_sha256_w(block, (t - 2) as nat),
        )
    }
}

#[verifier::opaque]
pub open spec fn spec_sha256_round1(s: Sha256RegsSpec, kw: u32) -> Sha256RegsSpec {
    let t1 = spec_u32_wadd(
        spec_u32_wadd(spec_u32_wadd(s.h, spec_big_sigma1(s.e)), spec_ch(s.e, s.f, s.g)),
        kw,
    );
    let t2 = spec_u32_wadd(spec_big_sigma0(s.a), spec_maj(s.a, s.b, s.c));
    Sha256RegsSpec {
        a: spec_u32_wadd(t1, t2),
        b: s.a,
        c: s.b,
        d: s.c,
        e: spec_u32_wadd(s.d, t1),
        f: s.e,
        g: s.f,
        h: s.g,
    }
}

#[verifier::opaque]
pub open spec fn spec_sha256_rounds(init: Sha256RegsSpec, block: Seq<u8>, n: nat) -> Sha256RegsSpec
    decreases n,
{
    if n == 0 {
        init
    } else {
        let r = (n - 1) as nat;
        let prev = spec_sha256_rounds(init, block, r);
        let kw = spec_u32_wadd(spec_sha256_w(block, r), SHA256_K@[r as int]);
        spec_sha256_round1(prev, kw)
    }
}

#[verifier::opaque]
pub open spec fn spec_sha256_compress(state: Seq<u32>, block: Seq<u8>) -> Seq<u32> {
    let init = Sha256RegsSpec {
        a: state[0], b: state[1], c: state[2], d: state[3],
        e: state[4], f: state[5], g: state[6], h: state[7],
    };
    let r = spec_sha256_rounds(init, block.subrange(0, 64), 64);
    seq![
        spec_u32_wadd(state[0], r.a),
        spec_u32_wadd(state[1], r.b),
        spec_u32_wadd(state[2], r.c),
        spec_u32_wadd(state[3], r.d),
        spec_u32_wadd(state[4], r.e),
        spec_u32_wadd(state[5], r.f),
        spec_u32_wadd(state[6], r.g),
        spec_u32_wadd(state[7], r.h),
    ]
}

#[verifier::opaque]
pub open spec fn spec_sha256_blocks(state: Seq<u32>, data: Seq<u8>) -> Seq<u32>
    decreases data.len(),
{
    if data.len() < 64 {
        state
    } else {
        let prev = spec_sha256_blocks(state, data.subrange(0, data.len() - 64));
        spec_sha256_compress(prev, data.subrange(data.len() - 64, data.len() as int))
    }
}

#[verifier::opaque]
pub open spec fn spec_zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |_i: int| 0u8)
}

proof fn lemma_spec_zeros_len(n: nat)
    ensures
        spec_zeros(n).len() == n,
{
    reveal(spec_zeros);
}

proof fn lemma_spec_zeros_add(a: nat, b: nat)
    ensures
        spec_zeros(a + b) == spec_zeros(a) + spec_zeros(b),
{
    reveal(spec_zeros);
    assert(spec_zeros(a + b) =~= spec_zeros(a) + spec_zeros(b));
}

proof fn lemma_spec_zeros_eq(n: nat)
    ensures
        Seq::new(n, |_i: int| 0u8) == spec_zeros(n),
{
    reveal(spec_zeros);
    assert(Seq::new(n, |_i: int| 0u8) =~= spec_zeros(n));
}

pub open spec fn spec_sha256_pad(msg: Seq<u8>) -> Seq<u8> {
    let rem = (msg.len() as int) % 64;
    let zero_len: nat = if rem < 56 { (55 - rem) as nat } else { (119 - rem) as nat };
    let bit_len: nat = ((msg.len() as nat) % 0x2000_0000_0000_0000nat) * 8;
    let hi: u32 = (bit_len / 0x1_0000_0000nat) as u32;
    let lo: u32 = (bit_len % 0x1_0000_0000nat) as u32;
    msg + seq![0x80u8] + spec_zeros(zero_len)
        + spec_u32_be_bytes(hi) + spec_u32_be_bytes(lo)
}

pub open spec fn spec_sha256_words_to_bytes(st: Seq<u32>) -> Seq<u8> {
    spec_u32_be_bytes(st[0]) + spec_u32_be_bytes(st[1])
        + spec_u32_be_bytes(st[2]) + spec_u32_be_bytes(st[3])
        + spec_u32_be_bytes(st[4]) + spec_u32_be_bytes(st[5])
        + spec_u32_be_bytes(st[6]) + spec_u32_be_bytes(st[7])
}

/// FIPS 180-4 §5.1.1 / §6.2.2 SHA-256 digest over `data`.
#[verifier::opaque]
pub open spec fn spec_sha256(data: Seq<u8>) -> Seq<u8> {
    spec_sha256_words_to_bytes(spec_sha256_blocks(spec_sha256_iv(), spec_sha256_pad(data)))
}

pub proof fn lemma_spec_sha256_len(data: Seq<u8>)
    ensures
        spec_sha256(data).len() == 32,
{
    reveal(spec_sha256);
    lemma_sha256_blocks_len(spec_sha256_iv(), spec_sha256_pad(data));
}

pub proof fn lemma_u32_be_bytes_unique(b: Seq<u8>, off: int, v: u32)
    requires
        0 <= off && off + 4 <= b.len(),
        (b[off] as nat) * 0x100_0000
            + (b[off + 1] as nat) * 0x1_0000
            + (b[off + 2] as nat) * 0x100
            + (b[off + 3] as nat) == (v as nat),
    ensures
        b.subrange(off, off + 4) == spec_u32_be_bytes(v),
{
    let b0 = b[off] as nat;
    let b1 = b[off + 1] as nat;
    let b2 = b[off + 2] as nat;
    let b3 = b[off + 3] as nat;
    let vn = v as nat;
    assert(b0 == vn / 0x100_0000 && b1 == (vn / 0x1_0000) % 0x100
        && b2 == (vn / 0x100) % 0x100 && b3 == vn % 0x100) by (nonlinear_arith)
        requires
            b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256,
            b0 * 0x100_0000 + b1 * 0x1_0000 + b2 * 0x100 + b3 == vn,
    ;
    assert(b.subrange(off, off + 4) =~= spec_u32_be_bytes(v));
}

proof fn lemma_sha256_w_init(blk: Seq<u8>, full: Seq<u8>, t: nat, v: u32)
    requires
        blk == full.subrange(0, 64),
        full.len() >= 64,
        t < 16,
        (v as nat)
            == (full[(t * 4) as int] as nat) * 0x100_0000
                + (full[(t * 4 + 1) as int] as nat) * 0x1_0000
                + (full[(t * 4 + 2) as int] as nat) * 0x100
                + (full[(t * 4 + 3) as int] as nat),
    ensures
        v == spec_sha256_w(blk, t),
{
    reveal(spec_sha256_w);
    let off = (t * 4) as int;
    assert(blk[off] == full[off] && blk[off + 1] == full[off + 1]
        && blk[off + 2] == full[off + 2] && blk[off + 3] == full[off + 3]);
}

proof fn lemma_sha256_w_step(blk: Seq<u8>, t: nat)
    requires
        t >= 16,
    ensures
        spec_sha256_w(blk, t)
            == spec_sha256_sched_op(
                spec_sha256_w(blk, (t - 16) as nat),
                spec_sha256_w(blk, (t - 15) as nat),
                spec_sha256_w(blk, (t - 7) as nat),
                spec_sha256_w(blk, (t - 2) as nat),
            ),
{
    reveal(spec_sha256_w);
}

proof fn lemma_sha256_round_advance(init: Sha256RegsSpec, blk: Seq<u8>, r: nat)
    requires
        r < 64,
    ensures
        spec_sha256_rounds(init, blk, r + 1)
            == spec_sha256_round1(
                spec_sha256_rounds(init, blk, r),
                spec_u32_wadd(spec_sha256_w(blk, r), SHA256_K@[r as int]),
            ),
        spec_sha256_rounds(init, blk, r + 1)
            == spec_sha256_round1(
                spec_sha256_rounds(init, blk, r),
                spec_sha256_w(blk, r).wrapping_add(SHA256_K@[r as int]),
            ),
{
    reveal(spec_sha256_rounds);
    assert(((r + 1 - 1) as nat) == r);
}

#[inline(always)]
fn sha256_step(
    a: u32,
    b: u32,
    c: u32,
    d: &mut u32,
    e: u32,
    f: u32,
    g: u32,
    h: &mut u32,
    kw: u32,
)
    ensures
        (Sha256RegsSpec { a: *final(h), b: a, c: b, d: c, e: *final(d), f: e, g: f, h: g })
            == spec_sha256_round1(
                Sha256RegsSpec { a, b, c, d: *old(d), e, f, g, h: *old(h) },
                kw,
            ),
{
    let t1 = h
        .wrapping_add(big_sigma1(e))
        .wrapping_add(ch(e, f, g))
        .wrapping_add(kw);
    let t2 = big_sigma0(a).wrapping_add(maj(a, b, c));
    *d = d.wrapping_add(t1);
    *h = t1.wrapping_add(t2);
    proof {
        reveal(spec_sha256_round1);
    }
}

#[inline(always)]
fn sha256_sched(w0: u32, w1: u32, w9: u32, w14: u32) -> (r: u32)
    ensures
        r == spec_sha256_sched_op(w0, w1, w9, w14),
{
    proof {
        reveal(spec_sha256_sched_op);
    }
    w0.wrapping_add(small_sigma0(w1))
        .wrapping_add(w9)
        .wrapping_add(small_sigma1(w14))
}

#[verifier::rlimit(20)]
#[inline(never)]
/// @ct_contract(id = Sha256CompressBlock, pub_alt(block), dae_len(block = 64), secret(block), entry_pub(state), exit_pub(state), nonvol = m3_param)
pub fn compress_block(state: &mut [u32; 8], block: &[u8])
    requires
        block@.len() >= 64,
    ensures
        final(state)@ == spec_sha256_compress(old(state)@, block@),
{
    let mut w0 = read_u32_be(block, 0);
    let mut w1 = read_u32_be(block, 4);
    let mut w2 = read_u32_be(block, 8);
    let mut w3 = read_u32_be(block, 12);
    let mut w4 = read_u32_be(block, 16);
    let mut w5 = read_u32_be(block, 20);
    let mut w6 = read_u32_be(block, 24);
    let mut w7 = read_u32_be(block, 28);
    let mut w8 = read_u32_be(block, 32);
    let mut w9 = read_u32_be(block, 36);
    let mut w10 = read_u32_be(block, 40);
    let mut w11 = read_u32_be(block, 44);
    let mut w12 = read_u32_be(block, 48);
    let mut w13 = read_u32_be(block, 52);
    let mut w14 = read_u32_be(block, 56);
    let mut w15 = read_u32_be(block, 60);

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    proof {
        let blk_seq = block@.subrange(0, 64);
        let init = Sha256RegsSpec {
            a: old(state)@[0], b: old(state)@[1], c: old(state)@[2], d: old(state)@[3],
            e: old(state)@[4], f: old(state)@[5], g: old(state)@[6], h: old(state)@[7],
        };
        reveal(spec_sha256_rounds);
        assert(spec_sha256_rounds(init, blk_seq, 0) == init);
        lemma_sha256_w_init(blk_seq, block@, 0, w0);
        lemma_sha256_w_init(blk_seq, block@, 1, w1);
        lemma_sha256_w_init(blk_seq, block@, 2, w2);
        lemma_sha256_w_init(blk_seq, block@, 3, w3);
        lemma_sha256_w_init(blk_seq, block@, 4, w4);
        lemma_sha256_w_init(blk_seq, block@, 5, w5);
        lemma_sha256_w_init(blk_seq, block@, 6, w6);
        lemma_sha256_w_init(blk_seq, block@, 7, w7);
        lemma_sha256_w_init(blk_seq, block@, 8, w8);
        lemma_sha256_w_init(blk_seq, block@, 9, w9);
        lemma_sha256_w_init(blk_seq, block@, 10, w10);
        lemma_sha256_w_init(blk_seq, block@, 11, w11);
        lemma_sha256_w_init(blk_seq, block@, 12, w12);
        lemma_sha256_w_init(blk_seq, block@, 13, w13);
        lemma_sha256_w_init(blk_seq, block@, 14, w14);
        lemma_sha256_w_init(blk_seq, block@, 15, w15);
    }

    // Rounds 0..15 (direct message words w0..w15)
    sha256_step(a, b, c, &mut d, e, f, g, &mut h, w0.wrapping_add(0x428a2f98));
    sha256_step(h, a, b, &mut c, d, e, f, &mut g, w1.wrapping_add(0x71374491));
    sha256_step(g, h, a, &mut b, c, d, e, &mut f, w2.wrapping_add(0xb5c0fbcf));
    sha256_step(f, g, h, &mut a, b, c, d, &mut e, w3.wrapping_add(0xe9b5dba5));
    sha256_step(e, f, g, &mut h, a, b, c, &mut d, w4.wrapping_add(0x3956c25b));
    sha256_step(d, e, f, &mut g, h, a, b, &mut c, w5.wrapping_add(0x59f111f1));
    sha256_step(c, d, e, &mut f, g, h, a, &mut b, w6.wrapping_add(0x923f82a4));
    sha256_step(b, c, d, &mut e, f, g, h, &mut a, w7.wrapping_add(0xab1c5ed5));

    sha256_step(a, b, c, &mut d, e, f, g, &mut h, w8.wrapping_add(0xd807aa98));
    sha256_step(h, a, b, &mut c, d, e, f, &mut g, w9.wrapping_add(0x12835b01));
    sha256_step(g, h, a, &mut b, c, d, e, &mut f, w10.wrapping_add(0x243185be));
    sha256_step(f, g, h, &mut a, b, c, d, &mut e, w11.wrapping_add(0x550c7dc3));
    sha256_step(e, f, g, &mut h, a, b, c, &mut d, w12.wrapping_add(0x72be5d74));
    sha256_step(d, e, f, &mut g, h, a, b, &mut c, w13.wrapping_add(0x80deb1fe));
    sha256_step(c, d, e, &mut f, g, h, a, &mut b, w14.wrapping_add(0x9bdc06a7));
    sha256_step(b, c, d, &mut e, f, g, h, &mut a, w15.wrapping_add(0xc19bf174));

    proof {
        let init = Sha256RegsSpec {
            a: old(state)@[0], b: old(state)@[1], c: old(state)@[2], d: old(state)@[3],
            e: old(state)@[4], f: old(state)@[5], g: old(state)@[6], h: old(state)@[7],
        };
        let blk_seq = block@.subrange(0, 64);
        lemma_sha256_round_advance(init, blk_seq, 0);
        lemma_sha256_round_advance(init, blk_seq, 1);
        lemma_sha256_round_advance(init, blk_seq, 2);
        lemma_sha256_round_advance(init, blk_seq, 3);
        lemma_sha256_round_advance(init, blk_seq, 4);
        lemma_sha256_round_advance(init, blk_seq, 5);
        lemma_sha256_round_advance(init, blk_seq, 6);
        lemma_sha256_round_advance(init, blk_seq, 7);
        lemma_sha256_round_advance(init, blk_seq, 8);
        lemma_sha256_round_advance(init, blk_seq, 9);
        lemma_sha256_round_advance(init, blk_seq, 10);
        lemma_sha256_round_advance(init, blk_seq, 11);
        lemma_sha256_round_advance(init, blk_seq, 12);
        lemma_sha256_round_advance(init, blk_seq, 13);
        lemma_sha256_round_advance(init, blk_seq, 14);
        lemma_sha256_round_advance(init, blk_seq, 15);
    }

    // Rounds 16..63 (rolling 16-word schedule in registers, 3 iterations of 16 rounds)
    let mut blk: usize = 1;
    while blk < 4
        invariant
            1 <= blk <= 4,
            state@ == old(state)@,
            (Sha256RegsSpec { a, b, c, d, e, f, g, h })
                == spec_sha256_rounds(
                    Sha256RegsSpec {
                        a: old(state)@[0], b: old(state)@[1], c: old(state)@[2], d: old(state)@[3],
                        e: old(state)@[4], f: old(state)@[5], g: old(state)@[6], h: old(state)@[7],
                    },
                    block@.subrange(0, 64),
                    (blk * 16) as nat,
                ),
            w0 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 16) as nat),
            w1 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 15) as nat),
            w2 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 14) as nat),
            w3 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 13) as nat),
            w4 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 12) as nat),
            w5 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 11) as nat),
            w6 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 10) as nat),
            w7 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 9) as nat),
            w8 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 8) as nat),
            w9 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 7) as nat),
            w10 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 6) as nat),
            w11 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 5) as nat),
            w12 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 4) as nat),
            w13 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 3) as nat),
            w14 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 2) as nat),
            w15 == spec_sha256_w(block@.subrange(0, 64), (blk * 16 - 1) as nat),
        decreases 4 - blk,
    {
        let base = blk * 16;
        w0 = sha256_sched(w0, w1, w9, w14);
        sha256_step(a, b, c, &mut d, e, f, g, &mut h, w0.wrapping_add(SHA256_K[base]));
        w1 = sha256_sched(w1, w2, w10, w15);
        sha256_step(h, a, b, &mut c, d, e, f, &mut g, w1.wrapping_add(SHA256_K[base + 1]));
        w2 = sha256_sched(w2, w3, w11, w0);
        sha256_step(g, h, a, &mut b, c, d, e, &mut f, w2.wrapping_add(SHA256_K[base + 2]));
        w3 = sha256_sched(w3, w4, w12, w1);
        sha256_step(f, g, h, &mut a, b, c, d, &mut e, w3.wrapping_add(SHA256_K[base + 3]));
        w4 = sha256_sched(w4, w5, w13, w2);
        sha256_step(e, f, g, &mut h, a, b, c, &mut d, w4.wrapping_add(SHA256_K[base + 4]));
        w5 = sha256_sched(w5, w6, w14, w3);
        sha256_step(d, e, f, &mut g, h, a, b, &mut c, w5.wrapping_add(SHA256_K[base + 5]));
        w6 = sha256_sched(w6, w7, w15, w4);
        sha256_step(c, d, e, &mut f, g, h, a, &mut b, w6.wrapping_add(SHA256_K[base + 6]));
        w7 = sha256_sched(w7, w8, w0, w5);
        sha256_step(b, c, d, &mut e, f, g, h, &mut a, w7.wrapping_add(SHA256_K[base + 7]));

        w8 = sha256_sched(w8, w9, w1, w6);
        sha256_step(a, b, c, &mut d, e, f, g, &mut h, w8.wrapping_add(SHA256_K[base + 8]));
        w9 = sha256_sched(w9, w10, w2, w7);
        sha256_step(h, a, b, &mut c, d, e, f, &mut g, w9.wrapping_add(SHA256_K[base + 9]));
        w10 = sha256_sched(w10, w11, w3, w8);
        sha256_step(g, h, a, &mut b, c, d, e, &mut f, w10.wrapping_add(SHA256_K[base + 10]));
        w11 = sha256_sched(w11, w12, w4, w9);
        sha256_step(f, g, h, &mut a, b, c, d, &mut e, w11.wrapping_add(SHA256_K[base + 11]));
        w12 = sha256_sched(w12, w13, w5, w10);
        sha256_step(e, f, g, &mut h, a, b, c, &mut d, w12.wrapping_add(SHA256_K[base + 12]));
        w13 = sha256_sched(w13, w14, w6, w11);
        sha256_step(d, e, f, &mut g, h, a, b, &mut c, w13.wrapping_add(SHA256_K[base + 13]));
        w14 = sha256_sched(w14, w15, w7, w12);
        sha256_step(c, d, e, &mut f, g, h, a, &mut b, w14.wrapping_add(SHA256_K[base + 14]));
        w15 = sha256_sched(w15, w0, w8, w13);
        sha256_step(b, c, d, &mut e, f, g, h, &mut a, w15.wrapping_add(SHA256_K[base + 15]));

        proof {
            let init = Sha256RegsSpec {
                a: old(state)@[0], b: old(state)@[1], c: old(state)@[2], d: old(state)@[3],
                e: old(state)@[4], f: old(state)@[5], g: old(state)@[6], h: old(state)@[7],
            };
            let blk_seq = block@.subrange(0, 64);
            let b0 = base as nat;
            lemma_sha256_w_step(blk_seq, b0);
            lemma_sha256_w_step(blk_seq, b0 + 1);
            lemma_sha256_w_step(blk_seq, b0 + 2);
            lemma_sha256_w_step(blk_seq, b0 + 3);
            lemma_sha256_w_step(blk_seq, b0 + 4);
            lemma_sha256_w_step(blk_seq, b0 + 5);
            lemma_sha256_w_step(blk_seq, b0 + 6);
            lemma_sha256_w_step(blk_seq, b0 + 7);
            lemma_sha256_w_step(blk_seq, b0 + 8);
            lemma_sha256_w_step(blk_seq, b0 + 9);
            lemma_sha256_w_step(blk_seq, b0 + 10);
            lemma_sha256_w_step(blk_seq, b0 + 11);
            lemma_sha256_w_step(blk_seq, b0 + 12);
            lemma_sha256_w_step(blk_seq, b0 + 13);
            lemma_sha256_w_step(blk_seq, b0 + 14);
            lemma_sha256_w_step(blk_seq, b0 + 15);
            lemma_sha256_round_advance(init, blk_seq, b0);
            lemma_sha256_round_advance(init, blk_seq, b0 + 1);
            lemma_sha256_round_advance(init, blk_seq, b0 + 2);
            lemma_sha256_round_advance(init, blk_seq, b0 + 3);
            lemma_sha256_round_advance(init, blk_seq, b0 + 4);
            lemma_sha256_round_advance(init, blk_seq, b0 + 5);
            lemma_sha256_round_advance(init, blk_seq, b0 + 6);
            lemma_sha256_round_advance(init, blk_seq, b0 + 7);
            lemma_sha256_round_advance(init, blk_seq, b0 + 8);
            lemma_sha256_round_advance(init, blk_seq, b0 + 9);
            lemma_sha256_round_advance(init, blk_seq, b0 + 10);
            lemma_sha256_round_advance(init, blk_seq, b0 + 11);
            lemma_sha256_round_advance(init, blk_seq, b0 + 12);
            lemma_sha256_round_advance(init, blk_seq, b0 + 13);
            lemma_sha256_round_advance(init, blk_seq, b0 + 14);
            lemma_sha256_round_advance(init, blk_seq, b0 + 15);
        }

        blk += 1;
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
    proof {
        reveal(spec_sha256_compress);
        assert(state@ =~= spec_sha256_compress(old(state)@, block@));
    }
}

#[verifier::opaque]
pub open spec fn spec_sha256_ctx_matches(h: &Sha256, msg: Seq<u8>) -> bool {
    let rem = (msg.len() as int) % 64;
    let full = (msg.len() as int) - rem;
    let st = spec_sha256_blocks(spec_sha256_iv(), msg.subrange(0, full));
    h.buf_len == rem as usize
        && (h.total_bytes as nat) == (msg.len() as nat) % 0x1_0000_0000_0000_0000nat
        && st.len() == 8
        && h.state@[0] == st[0] && h.state@[1] == st[1]
        && h.state@[2] == st[2] && h.state@[3] == st[3]
        && h.state@[4] == st[4] && h.state@[5] == st[5]
        && h.state@[6] == st[6] && h.state@[7] == st[7]
        && (forall|k: int| 0 <= k < rem ==> h.buf@[k] == msg[full + k])
}

#[verifier::opaque]
pub open spec fn spec_sha256_finalize_raw(
    st0: Seq<u32>,
    buf: Seq<u8>,
    buf_len: usize,
    total_bytes: u64,
) -> Seq<u8> {
    let rem = buf_len as int;
    let bit_len: nat = ((total_bytes as nat) % 0x2000_0000_0000_0000nat) * 8;
    let hi: u32 = (bit_len / 0x1_0000_0000nat) as u32;
    let lo: u32 = (bit_len % 0x1_0000_0000nat) as u32;
    let tail_len_bytes = spec_u32_be_bytes(hi) + spec_u32_be_bytes(lo);
    let st_final = if rem < 56 {
        let b1 = buf.subrange(0, rem)
            + seq![0x80u8]
            + spec_zeros((55 - rem) as nat)
            + tail_len_bytes;
        spec_sha256_compress(st0, b1)
    } else {
        let b1 = buf.subrange(0, rem)
            + seq![0x80u8]
            + spec_zeros((63 - rem) as nat);
        let b2 = spec_zeros(56) + tail_len_bytes;
        spec_sha256_compress(spec_sha256_compress(st0, b1), b2)
    };
    spec_sha256_words_to_bytes(st_final)
}

proof fn lemma_sha256_blocks_len(state: Seq<u32>, data: Seq<u8>)
    requires
        state.len() == 8,
    ensures
        spec_sha256_blocks(state, data).len() == 8,
    decreases data.len(),
{
    reveal(spec_sha256_blocks);
    reveal(spec_sha256_compress);
    if data.len() >= 64 {
        lemma_sha256_blocks_len(state, data.subrange(0, data.len() - 64));
    }
}

pub proof fn lemma_sha256_blocks_append(st: Seq<u32>, a: Seq<u8>, b: Seq<u8>)
    requires
        st.len() == 8,
        a.len() % 64 == 0,
        b.len() % 64 == 0,
    ensures
        spec_sha256_blocks(st, a + b) == spec_sha256_blocks(spec_sha256_blocks(st, a), b),
    decreases b.len(),
{
    reveal(spec_sha256_blocks);
    if b.len() < 64 {
        assert(b.len() == 0);
        assert(a + b =~= a);
    } else {
        let b_init = b.subrange(0, b.len() - 64);
        let b_last = b.subrange(b.len() - 64, b.len() as int);
        assert(b_init.len() == b.len() - 64);
        vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(b.len() as int, 64);
        assert(b_init.len() % 64 == 0);
        lemma_sha256_blocks_append(st, a, b_init);
        let ab = a + b;
        assert(ab.subrange(0, ab.len() - 64) =~= a + b_init);
        assert(ab.subrange(ab.len() - 64, ab.len() as int) =~= b_last);
    }
}

proof fn lemma_u64_wadd_mod64(old_tb: u64, n: usize, new_tb: u64, prev_len: nat)
    requires
        (old_tb as nat) == prev_len % 0x1_0000_0000_0000_0000nat,
        (new_tb as int) == if (old_tb as int) + ((n as u64) as int) >= 0x1_0000_0000_0000_0000int {
            (old_tb as int) + ((n as u64) as int) - 0x1_0000_0000_0000_0000int
        } else {
            (old_tb as int) + ((n as u64) as int)
        },
    ensures
        (new_tb as nat) == (prev_len + (n as nat)) % 0x1_0000_0000_0000_0000nat,
{
    let m: nat = 0x1_0000_0000_0000_0000nat;
    assert(((n as u64) as nat) == (n as nat));
    let sum: nat = (old_tb as nat) + (n as nat);
    if sum >= m {
        let diff: nat = (sum - m) as nat;
        vstd::arithmetic::div_mod::lemma_small_mod(diff, m);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(diff as int, m as int);
        assert(sum % m == diff);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod(sum, m);
    }
    assert((new_tb as nat) == sum % m);
    vstd::arithmetic::div_mod::lemma_small_mod(n as nat, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(prev_len as int, n as int, m as int);
}

proof fn lemma_sha256_update_short_buf(
    old_h: &Sha256,
    new_h: &Sha256,
    prev: Seq<u8>,
    data: Seq<u8>,
)
    requires
        old_h.wf(),
        spec_sha256_ctx_matches(old_h, prev),
        old_h.buf_len > 0,
        data.len() > 0,
        old_h.buf_len + data.len() < 64,
        new_h.buf_len == (old_h.buf_len + data.len()) as usize,
        (new_h.total_bytes as nat) == ((prev.len() + data.len()) as nat) % 0x1_0000_0000_0000_0000nat,
        new_h.state@ == old_h.state@,
        forall|k: int| 0 <= k < (old_h.buf_len as int) ==> new_h.buf@[k] == old_h.buf@[k],
        forall|k: int| 0 <= k < (data.len() as int) ==> new_h.buf@[(old_h.buf_len as int) + k] == data[k],
    ensures
        spec_sha256_ctx_matches(new_h, prev + data),
{
    reveal(spec_sha256_ctx_matches);
    let rem0 = (prev.len() as int) % 64;
    let full0 = (prev.len() as int) - rem0;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(prev.len() as int, 64);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((prev.len() as int) / 64, 64);
    assert(full0 == 64 * ((prev.len() as int) / 64));
    assert(full0 % 64 == 0);

    let m = prev + data;
    let rem_new = rem0 + (data.len() as int);
    assert(0 <= rem_new < 64);
    vstd::arithmetic::div_mod::lemma_small_mod(rem_new as nat, 64);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(full0, rem_new, 64);
    assert((m.len() as int) == full0 + rem_new);
    assert((m.len() as int) % 64 == rem_new);
    assert((m.len() as int) - rem_new == full0);
    assert(m.subrange(0, full0) =~= prev.subrange(0, full0));

    assert forall|k: int| 0 <= k < rem_new implies new_h.buf@[k] == m[full0 + k] by {
        if k < rem0 {
            assert(new_h.buf@[k] == old_h.buf@[k]);
            assert(old_h.buf@[k] == prev[full0 + k]);
        } else {
            let dk = k - rem0;
            assert(new_h.buf@[k] == new_h.buf@[(old_h.buf_len as int) + dk]);
            assert(new_h.buf@[(old_h.buf_len as int) + dk] == data[dk]);
            assert(m[full0 + k] == data[dk]);
        }
    }
}

proof fn lemma_sha256_update_blocks_tail(
    old_h: &Sha256,
    new_h: &Sha256,
    st_at_pos0: Seq<u32>,
    pos0: usize,
    pos: usize,
    prev: Seq<u8>,
    data: Seq<u8>,
)
    requires
        old_h.wf(),
        spec_sha256_ctx_matches(old_h, prev),
        data.len() > 0,
        0 <= pos0 <= pos <= data.len(),
        (pos - pos0) % 64 == 0,
        data.len() - pos < 64,
        new_h.buf_len == (data.len() - pos) as usize,
        (new_h.total_bytes as nat) == ((prev.len() + data.len()) as nat) % 0x1_0000_0000_0000_0000nat,
        old_h.buf_len == 0 ==> (pos0 == 0 && st_at_pos0 == old_h.state@),
        old_h.buf_len > 0 ==> (
            pos0 == 64 - old_h.buf_len
            && st_at_pos0
                == spec_sha256_compress(
                    old_h.state@,
                    old_h.buf@.subrange(0, old_h.buf_len as int) + data.subrange(0, pos0 as int),
                )
        ),
        new_h.state@ == spec_sha256_blocks(st_at_pos0, data.subrange(pos0 as int, pos as int)),
        forall|k: int| 0 <= k < (new_h.buf_len as int) ==> new_h.buf@[k] == data[(pos as int) + k],
    ensures
        spec_sha256_ctx_matches(new_h, prev + data),
{
    reveal(spec_sha256_ctx_matches);
    let rem0 = (prev.len() as int) % 64;
    let full0 = (prev.len() as int) - rem0;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(prev.len() as int, 64);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((prev.len() as int) / 64, 64);
    assert(full0 == 64 * ((prev.len() as int) / 64));
    assert(full0 % 64 == 0);
    assert(old_h.state@ =~= spec_sha256_blocks(spec_sha256_iv(), prev.subrange(0, full0)));

    let pref0 = prev + data.subrange(0, pos0 as int);
    if old_h.buf_len == 0 {
        assert(rem0 == 0 && pos0 == 0);
        assert(prev.subrange(0, full0) =~= prev);
        assert(pref0 =~= prev);
        assert(pref0.len() % 64 == 0);
        assert(st_at_pos0 == spec_sha256_blocks(spec_sha256_iv(), pref0));
    } else {
        assert((pos0 as int) == 64 - rem0);
        assert((pref0.len() as int) == full0 + 64);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(full0, 64);
        assert(pref0.len() % 64 == 0);
        assert(pref0.subrange(0, full0) =~= prev.subrange(0, full0));
        assert(old_h.buf@.subrange(0, rem0) =~= prev.subrange(full0, prev.len() as int));
        assert(pref0.subrange(full0, full0 + 64)
            =~= old_h.buf@.subrange(0, old_h.buf_len as int) + data.subrange(0, pos0 as int));
        reveal(spec_sha256_blocks);
        assert(st_at_pos0 == spec_sha256_blocks(spec_sha256_iv(), pref0));
    }

    let mid_blocks = data.subrange(pos0 as int, pos as int);
    assert(mid_blocks.len() == (pos - pos0) as nat);
    assert(mid_blocks.len() % 64 == 0);
    lemma_sha256_blocks_append(spec_sha256_iv(), pref0, mid_blocks);
    assert(new_h.state@ == spec_sha256_blocks(spec_sha256_iv(), pref0 + mid_blocks));

    let m = prev + data;
    let full_new = (prev.len() as int) + (pos as int);
    let rem_new = (data.len() - pos) as int;
    assert((pref0 + mid_blocks).len() as int == full_new);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(pref0.len() as int, mid_blocks.len() as int, 64);
    assert(full_new % 64 == 0);
    vstd::arithmetic::div_mod::lemma_small_mod(rem_new as nat, 64);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(full_new, rem_new, 64);
    assert((m.len() as int) == full_new + rem_new);
    assert((m.len() as int) % 64 == rem_new);
    assert((m.len() as int) - rem_new == full_new);
    assert(m.subrange(0, full_new) =~= pref0 + mid_blocks);
    lemma_sha256_blocks_len(spec_sha256_iv(), m.subrange(0, full_new));

    assert forall|k: int| 0 <= k < rem_new implies new_h.buf@[k] == m[full_new + k] by {
        assert(new_h.buf@[k] == data[(pos as int) + k]);
        assert(m[full_new + k] == data[(pos as int) + k]);
    }
}

proof fn lemma_sha256_compress_congr(s1: Seq<u32>, b1: Seq<u8>, b2: Seq<u8>)
    requires
        b1.len() >= 64 && b2.len() >= 64,
        b1.subrange(0, 64) == b2.subrange(0, 64),
    ensures
        spec_sha256_compress(s1, b1) == spec_sha256_compress(s1, b2),
{
    reveal(spec_sha256_compress);
}

proof fn lemma_join_8x4_bytes(out: Seq<u8>, st: Seq<u32>)
    requires
        out.len() == 32,
        st.len() == 8,
        forall|w: int| 0 <= w < 8 ==> #[trigger] out.subrange(w * 4, w * 4 + 4) == spec_u32_be_bytes(st[w]),
    ensures
        out == spec_sha256_words_to_bytes(st),
{
    let s0 = out.subrange(0int * 4, 0int * 4 + 4);
    let s1 = out.subrange(1int * 4, 1int * 4 + 4);
    let s2 = out.subrange(2int * 4, 2int * 4 + 4);
    let s3 = out.subrange(3int * 4, 3int * 4 + 4);
    let s4 = out.subrange(4int * 4, 4int * 4 + 4);
    let s5 = out.subrange(5int * 4, 5int * 4 + 4);
    let s6 = out.subrange(6int * 4, 6int * 4 + 4);
    let s7 = out.subrange(7int * 4, 7int * 4 + 4);
    assert(out =~= s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7);
}

proof fn lemma_sha256_bitlen_u64(tb: u64)
    ensures
        (((tb & 0x1fff_ffff_ffff_ffffu64) << 3u64) as nat)
            == ((tb as nat) % 0x2000_0000_0000_0000nat) * 8,
        (((((tb & 0x1fff_ffff_ffff_ffffu64) << 3u64) >> 32u64) & 0xffff_ffffu64) as u32)
            == ((((tb as nat) % 0x2000_0000_0000_0000nat) * 8) / 0x1_0000_0000nat) as u32,
        ((((tb & 0x1fff_ffff_ffff_ffffu64) << 3u64) & 0xffff_ffffu64) as u32)
            == ((((tb as nat) % 0x2000_0000_0000_0000nat) * 8) % 0x1_0000_0000nat) as u32,
{
    let bl: u64 = (tb & 0x1fff_ffff_ffff_ffffu64) << 3u64;
    let hi: u32 = ((bl >> 32u64) & 0xffff_ffffu64) as u32;
    let lo: u32 = (bl & 0xffff_ffffu64) as u32;
    assert(
        bl == mul(tb % 0x2000_0000_0000_0000u64, 8u64)
            && (hi as u64) == bl / 0x1_0000_0000u64
            && (lo as u64) == bl % 0x1_0000_0000u64
    ) by (bit_vector)
        requires
            bl == ((tb & 0x1fff_ffff_ffff_ffffu64) << 3u64),
            hi == (((bl >> 32u64) & 0xffff_ffffu64) as u32),
            lo == ((bl & 0xffff_ffffu64) as u32),
    ;
}

proof fn lemma_sha256_total_bytes_mod(m_nat: nat, total_bytes: u64)
    requires
        total_bytes as nat == m_nat % 0x1_0000_0000_0000_0000nat,
    ensures
        (total_bytes as nat) % 0x2000_0000_0000_0000nat == m_nat % 0x2000_0000_0000_0000nat,
{
    let q64 = m_nat / 0x1_0000_0000_0000_0000nat;
    let r64 = m_nat % 0x1_0000_0000_0000_0000nat;
    assert(m_nat == q64 * 8 * 0x2000_0000_0000_0000nat + r64) by (nonlinear_arith)
        requires
            q64 == m_nat / 0x1_0000_0000_0000_0000nat,
            r64 == m_nat % 0x1_0000_0000_0000_0000nat,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        (q64 * 8) as int,
        r64 as int,
        0x2000_0000_0000_0000int,
    );
}

proof fn lemma_sha256_blocks_append_one(st: Seq<u32>, full_seq: Seq<u8>, b1: Seq<u8>)
    requires
        st.len() == 8,
        full_seq.len() % 64 == 0,
        b1.len() == 64,
    ensures
        spec_sha256_blocks(st, full_seq + b1)
            == spec_sha256_compress(spec_sha256_blocks(st, full_seq), b1),
{
    lemma_sha256_blocks_append(st, full_seq, b1);
    lemma_sha256_blocks_len(st, full_seq);
    reveal_with_fuel(spec_sha256_blocks, 2);
    assert(b1.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(b1.subrange(0, 64) =~= b1);
}

proof fn lemma_sha256_streaming_short(
    iv: Seq<u32>,
    full_seq: Seq<u8>,
    rem_seq: Seq<u8>,
    tail_len_bytes: Seq<u8>,
)
    requires
        iv.len() == 8,
        full_seq.len() % 64 == 0,
        rem_seq.len() < 56,
        tail_len_bytes.len() == 8,
    ensures
        ({
            let msg = full_seq + rem_seq;
            let rem = rem_seq.len() as int;
            let z = spec_zeros((55 - rem) as nat);
            let b1 = rem_seq + seq![0x80u8] + z + tail_len_bytes;
            spec_sha256_blocks(iv, msg + seq![0x80u8] + z + tail_len_bytes)
                == spec_sha256_compress(spec_sha256_blocks(iv, full_seq), b1)
        }),
{
    let rem = rem_seq.len() as int;
    let z = spec_zeros((55 - rem) as nat);
    lemma_spec_zeros_len((55 - rem) as nat);
    let b1 = rem_seq + seq![0x80u8] + z + tail_len_bytes;
    assert(b1.len() == 64);
    assert((full_seq + rem_seq) + seq![0x80u8] + z + tail_len_bytes =~= full_seq + b1);
    lemma_sha256_blocks_append_one(iv, full_seq, b1);
}

proof fn lemma_sha256_streaming_long(
    iv: Seq<u32>,
    full_seq: Seq<u8>,
    rem_seq: Seq<u8>,
    tail_len_bytes: Seq<u8>,
)
    requires
        iv.len() == 8,
        full_seq.len() % 64 == 0,
        56 <= rem_seq.len() < 64,
        tail_len_bytes.len() == 8,
    ensures
        ({
            let msg = full_seq + rem_seq;
            let rem = rem_seq.len() as int;
            let z_all = spec_zeros((119 - rem) as nat);
            let b1 = rem_seq + seq![0x80u8] + spec_zeros((63 - rem) as nat);
            let b2 = spec_zeros(56) + tail_len_bytes;
            spec_sha256_blocks(iv, msg + seq![0x80u8] + z_all + tail_len_bytes)
                == spec_sha256_compress(
                    spec_sha256_compress(spec_sha256_blocks(iv, full_seq), b1),
                    b2,
                )
        }),
{
    let rem = rem_seq.len() as int;
    let z1 = spec_zeros((63 - rem) as nat);
    let z2 = spec_zeros(56);
    let z_all = spec_zeros((119 - rem) as nat);
    lemma_spec_zeros_len((63 - rem) as nat);
    lemma_spec_zeros_len(56);
    lemma_spec_zeros_add((63 - rem) as nat, 56);
    assert(z_all == z1 + z2);
    let b1 = rem_seq + seq![0x80u8] + z1;
    let b2 = z2 + tail_len_bytes;
    assert(b1.len() == 64 && b2.len() == 64);
    let mid = full_seq + b1;
    assert((full_seq + rem_seq) + seq![0x80u8] + z_all + tail_len_bytes =~= mid + b2);
    lemma_sha256_blocks_append_one(iv, full_seq, b1);
    lemma_sha256_blocks_append_one(iv, mid, b2);
}

proof fn lemma_sha256_streaming_eq_seq(
    st0: Seq<u32>,
    buf: Seq<u8>,
    buf_len: usize,
    total_bytes: u64,
    msg: Seq<u8>,
)
    requires
        buf_len < 64,
        st0.len() == 8,
        msg.len() % 64 == buf_len as int,
        st0 == spec_sha256_blocks(
            spec_sha256_iv(),
            msg.subrange(0, (msg.len() as int) - ((msg.len() as int) % 64)),
        ),
        buf.subrange(0, buf_len as int)
            == msg.subrange((msg.len() as int) - ((msg.len() as int) % 64), msg.len() as int),
        total_bytes as nat == (msg.len() as nat) % 0x1_0000_0000_0000_0000nat,
    ensures
        spec_sha256_finalize_raw(st0, buf, buf_len, total_bytes) == spec_sha256(msg),
{
    let rem = (msg.len() as int) % 64;
    let full = (msg.len() as int) - rem;
    let full_seq = msg.subrange(0, full);
    let rem_seq = msg.subrange(full, msg.len() as int);
    let iv = spec_sha256_iv();
    assert(full_seq.len() % 64 == 0);
    assert(rem_seq.len() == rem);
    assert(msg == full_seq + rem_seq) by {
        assert(msg =~= full_seq + rem_seq);
    };
    lemma_sha256_total_bytes_mod(msg.len() as nat, total_bytes);
    let bit_len: nat = ((msg.len() as nat) % 0x2000_0000_0000_0000nat) * 8;
    let hi: u32 = (bit_len / 0x1_0000_0000nat) as u32;
    let lo: u32 = (bit_len % 0x1_0000_0000nat) as u32;
    let tail_len_bytes = spec_u32_be_bytes(hi) + spec_u32_be_bytes(lo);
    assert(tail_len_bytes.len() == 8);
    let zero_len: nat = if rem < 56 { (55 - rem) as nat } else { (119 - rem) as nat };
    assert(spec_sha256_pad(msg) == msg + seq![0x80u8] + spec_zeros(zero_len) + tail_len_bytes) by {
        assert(spec_sha256_pad(msg) =~= msg + seq![0x80u8] + spec_zeros(zero_len) + tail_len_bytes);
    };
    reveal(spec_sha256_finalize_raw);
    reveal(spec_sha256);
    if rem < 56 {
        lemma_sha256_streaming_short(iv, full_seq, rem_seq, tail_len_bytes);
    } else {
        lemma_sha256_streaming_long(iv, full_seq, rem_seq, tail_len_bytes);
    }
}

proof fn lemma_sha256_streaming_eq(h: &Sha256, msg: Seq<u8>)
    requires
        h.wf(),
        spec_sha256_ctx_matches(h, msg),
    ensures
        spec_sha256_finalize_raw(h.state@, h.buf@, h.buf_len, h.total_bytes) == spec_sha256(msg),
{
    reveal(spec_sha256_ctx_matches);
    let rem = (msg.len() as int) % 64;
    let full = (msg.len() as int) - rem;
    let full_seq = msg.subrange(0, full);
    let rem_seq = msg.subrange(full, msg.len() as int);
    assert(h.state@ == spec_sha256_blocks(spec_sha256_iv(), full_seq)) by {
        assert(h.state@ =~= spec_sha256_blocks(spec_sha256_iv(), full_seq));
    };
    assert(h.buf@.subrange(0, h.buf_len as int) == rem_seq) by {
        assert(h.buf@.subrange(0, h.buf_len as int) =~= rem_seq);
    };
    lemma_sha256_streaming_eq_seq(h.state@, h.buf@, h.buf_len, h.total_bytes, msg);
}

pub use crate::primitives::observe_zeroized_u32_8;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Sha256 {
    pub buf: [u8; 64],
    pub state: [u32; 8],
    pub buf_len: usize,
    pub total_bytes: u64,
}

impl Sha256 {
    pub open spec fn wf(&self) -> bool {
        self.buf_len < 64
    }

    pub fn new() -> (s: Sha256)
        ensures
            s.wf(),
            spec_sha256_ctx_matches(&s, Seq::empty()),
    {
        proof {
            reveal(spec_sha256_ctx_matches);
            reveal(spec_sha256_blocks);
            assert(Seq::<u8>::empty().subrange(0, 0) =~= Seq::<u8>::empty());
        }
        Sha256 {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            spec_sha256_ctx_matches(old(self), Seq::empty())
                ==> spec_sha256_ctx_matches(final(self), data@),
            forall|prev: Seq<u8>|
                #[trigger] spec_sha256_ctx_matches(old(self), prev)
                    ==> spec_sha256_ctx_matches(final(self), prev + data@),
    {
        let n = data.len();
        if n == 0 {
            proof {
                assert forall|prev: Seq<u8>| #[trigger] spec_sha256_ctx_matches(old(self), prev)
                    implies spec_sha256_ctx_matches(self, prev + data@) by {
                    assert(prev + data@ =~= prev);
                }
                if spec_sha256_ctx_matches(old(self), Seq::empty()) {
                    assert(Seq::<u8>::empty() + data@ =~= data@);
                }
            }
            return;
        }
        let ghost old_tb = self.total_bytes;
        self.total_bytes = self.total_bytes.wrapping_add(n as u64);
        let ghost new_tb = self.total_bytes;

        let mut pos: usize = 0;
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if n < need {
                let mut i: usize = 0;
                while i < n
                    invariant
                        0 <= i <= n,
                        n == data@.len(),
                        self.buf_len == old(self).buf_len,
                        self.buf_len + n < 64,
                        self.state@ == old(self).state@,
                        self.total_bytes == new_tb,
                        forall|k: int|
                            0 <= k < (self.buf_len as int) ==> self.buf@[k] == old(self).buf@[k],
                        forall|k: int|
                            0 <= k < (i as int) ==> self.buf@[(self.buf_len as int) + k] == data@[k],
                    decreases n - i,
                {
                    self.buf[self.buf_len + i] = data[i];
                    i += 1;
                }
                self.buf_len = self.buf_len + n;
                proof {
                    assert forall|prev: Seq<u8>| #[trigger] spec_sha256_ctx_matches(old(self), prev)
                        implies spec_sha256_ctx_matches(self, prev + data@) by {
                        reveal(spec_sha256_ctx_matches);
                        lemma_u64_wadd_mod64(old_tb, n, new_tb, prev.len());
                        lemma_sha256_update_short_buf(old(self), self, prev, data@);
                    }
                    if spec_sha256_ctx_matches(old(self), Seq::empty()) {
                        assert(Seq::<u8>::empty() + data@ =~= data@);
                    }
                }
                return;
            }
            let mut i: usize = 0;
            while i < need
                invariant
                    0 <= i <= need,
                    need <= n,
                    n == data@.len(),
                    self.buf_len == old(self).buf_len,
                    self.buf_len + need == 64,
                    self.state@ == old(self).state@,
                    self.total_bytes == new_tb,
                    forall|k: int|
                        0 <= k < (self.buf_len as int) ==> self.buf@[k] == old(self).buf@[k],
                    forall|k: int|
                        0 <= k < (i as int) ==> self.buf@[(self.buf_len as int) + k] == data@[k],
                decreases need - i,
            {
                self.buf[self.buf_len + i] = data[i];
                i += 1;
            }
            let ghost filled_buf = self.buf@;
            compress_block(&mut self.state, &self.buf);
            proof {
                let expected_blk = old(self).buf@.subrange(0, old(self).buf_len as int)
                    + data@.subrange(0, need as int);
                assert(filled_buf.subrange(0, 64) =~= expected_blk.subrange(0, 64));
                lemma_sha256_compress_congr(old(self).state@, filled_buf, expected_blk);
            }
            self.buf_len = 0;
            pos = need;
        }

        let ghost pos0: usize = pos;
        let ghost st_at_pos0: Seq<u32> = self.state@;
        proof {
            reveal(spec_sha256_blocks);
            assert(data@.subrange(pos0 as int, pos0 as int) =~= Seq::<u8>::empty());
            assert(self.state@ == spec_sha256_blocks(st_at_pos0, data@.subrange(pos0 as int, pos0 as int)));
        }

        while n - pos >= 64
            invariant
                0 <= pos0 <= pos <= n,
                (pos - pos0) % 64 == 0,
                n == data@.len(),
                self.buf_len == 0,
                self.total_bytes == new_tb,
                self.state@ == spec_sha256_blocks(st_at_pos0, data@.subrange(pos0 as int, pos as int)),
            decreases n - pos,
        {
            compress_block(&mut self.state, &data[pos..pos + 64]);
            proof {
                reveal(spec_sha256_blocks);
                let next_chunk = data@.subrange(pos0 as int, (pos + 64) as int);
                assert(next_chunk.subrange(0, next_chunk.len() - 64)
                    =~= data@.subrange(pos0 as int, pos as int));
                assert(next_chunk.subrange(next_chunk.len() - 64, next_chunk.len() as int)
                    =~= data@.subrange(pos as int, (pos + 64) as int));
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish((pos - pos0) as int, 64);
            }
            pos = pos + 64;
        }

        let ghost st_after_blocks: Seq<u32> = self.state@;
        let rem = n - pos;
        if rem > 0 {
            let mut j: usize = 0;
            while j < rem
                invariant
                    0 <= j <= rem,
                    rem < 64,
                    pos + rem == n,
                    n == data@.len(),
                    self.state@ == st_after_blocks,
                    self.total_bytes == new_tb,
                    forall|k: int| 0 <= k < j ==> self.buf@[k] == data@[(pos as int) + k],
                decreases rem - j,
            {
                self.buf[j] = data[pos + j];
                j += 1;
            }
        }
        self.buf_len = rem;
        proof {
            assert forall|prev: Seq<u8>| #[trigger] spec_sha256_ctx_matches(old(self), prev)
                implies spec_sha256_ctx_matches(self, prev + data@) by {
                reveal(spec_sha256_ctx_matches);
                lemma_u64_wadd_mod64(old_tb, n, new_tb, prev.len());
                lemma_sha256_update_blocks_tail(
                    old(self),
                    self,
                    st_at_pos0,
                    pos0,
                    pos,
                    prev,
                    data@,
                );
            }
            if spec_sha256_ctx_matches(old(self), Seq::empty()) {
                assert(Seq::<u8>::empty() + data@ =~= data@);
            }
        }
    }

    pub fn finalize(&self) -> (out: [u8; 32])
        requires
            self.wf(),
        ensures
            out@.len() == 32,
            out@ == spec_sha256_finalize_raw(self.state@, self.buf@, self.buf_len, self.total_bytes),
            forall|msg: Seq<u8>|
                #[trigger] spec_sha256_ctx_matches(self, msg) ==> out@ == spec_sha256(msg),
    {
        let mut st = self.state;
        let mut pad = self.buf;
        let mut idx = self.buf_len;

        pad[idx] = 0x80;
        idx += 1;

        if idx > 56 {
            while idx < 64
                invariant
                    self.buf_len < 64,
                    self.buf_len + 1 <= idx <= 64,
                    pad@.subrange(0, self.buf_len as int) == self.buf@.subrange(0, self.buf_len as int),
                    pad@[self.buf_len as int] == 0x80u8,
                    forall|k: int| (self.buf_len as int) < k < (idx as int) ==> pad@[k] == 0u8,
                decreases 64 - idx,
            {
                pad[idx] = 0;
                idx += 1;
            }
            compress_block(&mut st, &pad);
            proof {
                lemma_spec_zeros_eq((63 - (self.buf_len as int)) as nat);
                let b1 = self.buf@.subrange(0, self.buf_len as int)
                    + seq![0x80u8]
                    + Seq::new((63 - (self.buf_len as int)) as nat, |_i: int| 0u8);
                assert(pad@.subrange(0, 64) =~= b1.subrange(0, 64));
                lemma_sha256_compress_congr(self.state@, pad@, b1);
            }
            idx = 0;
        }

        while idx < 56
            invariant
                self.buf_len < 64,
                0 <= idx <= 56,
                self.buf_len < 56 ==> (
                    self.buf_len + 1 <= idx
                    && pad@.subrange(0, self.buf_len as int) == self.buf@.subrange(0, self.buf_len as int)
                    && pad@[self.buf_len as int] == 0x80u8
                    && (forall|k: int| (self.buf_len as int) < k < (idx as int) ==> pad@[k] == 0u8)
                    && st@ == self.state@
                ),
                self.buf_len >= 56 ==> (
                    (forall|k: int| 0 <= k < (idx as int) ==> pad@[k] == 0u8)
                    && st@
                        == spec_sha256_compress(
                            self.state@,
                            self.buf@.subrange(0, self.buf_len as int)
                                + seq![0x80u8]
                                + Seq::new((63 - (self.buf_len as int)) as nat, |_i: int| 0u8),
                        )
                ),
            decreases 56 - idx,
        {
            pad[idx] = 0;
            idx += 1;
        }

        let bit_len: u64 = (self.total_bytes & 0x1fff_ffff_ffff_ffffu64) << 3;
        write_u32_be(&mut pad, 56, ((bit_len >> 32) & 0xffff_ffff) as u32);
        let ghost pad_after_hi = pad@;
        write_u32_be(&mut pad, 60, (bit_len & 0xffff_ffff) as u32);
        let ghost st_before_last = st@;
        compress_block(&mut st, &pad);
        proof {
            lemma_sha256_bitlen_u64(self.total_bytes);
            let bl_nat: nat = ((self.total_bytes as nat) % 0x2000_0000_0000_0000nat) * 8;
            let hi: u32 = (bl_nat / 0x1_0000_0000nat) as u32;
            let lo: u32 = (bl_nat % 0x1_0000_0000nat) as u32;
            lemma_u32_be_bytes_unique(pad_after_hi, 56, hi);
            assert(pad@.subrange(56, 60) =~= pad_after_hi.subrange(56, 60));
            lemma_u32_be_bytes_unique(pad@, 60, lo);
            let tail = spec_u32_be_bytes(hi) + spec_u32_be_bytes(lo);
            if self.buf_len < 56 {
                lemma_spec_zeros_eq((55 - (self.buf_len as int)) as nat);
                let b1 = self.buf@.subrange(0, self.buf_len as int)
                    + seq![0x80u8]
                    + Seq::new((55 - (self.buf_len as int)) as nat, |_i: int| 0u8)
                    + tail;
                assert(pad@.subrange(0, 64) =~= b1.subrange(0, 64));
                lemma_sha256_compress_congr(st_before_last, pad@, b1);
            } else {
                lemma_spec_zeros_eq((63 - (self.buf_len as int)) as nat);
                lemma_spec_zeros_eq(56);
                let b2 = Seq::new(56, |_i: int| 0u8) + tail;
                assert(pad@.subrange(0, 64) =~= b2.subrange(0, 64));
                lemma_sha256_compress_congr(st_before_last, pad@, b2);
            }
        }

        let ghost st_final = st@;
        let mut out = [0u8; 32];
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                st@ == st_final,
                st@.len() == 8,
                out@.len() == 32,
                forall|w: int| 0 <= w < (i as int) ==>
                    #[trigger] out@.subrange(w * 4, w * 4 + 4) == spec_u32_be_bytes(st@[w]),
            decreases 8 - i,
        {
            let ghost prev_out = out@;
            write_u32_be(&mut out, i * 4, st[i]);
            proof {
                lemma_u32_be_bytes_unique(out@, (i * 4) as int, st@[i as int]);
                assert forall|w: int| 0 <= w < (i as int) + 1 implies
                    #[trigger] out@.subrange(w * 4, w * 4 + 4) == spec_u32_be_bytes(st@[w]) by {
                    if w < (i as int) {
                        assert(out@.subrange(w * 4, w * 4 + 4) =~= prev_out.subrange(w * 4, w * 4 + 4));
                    }
                }
            }
            i += 1;
        }
        proof {
            reveal(spec_sha256_finalize_raw);
            lemma_join_8x4_bytes(out@, st@);
            assert forall|msg: Seq<u8>| #[trigger] spec_sha256_ctx_matches(self, msg)
                implies out@ == spec_sha256(msg) by {
                lemma_sha256_streaming_eq(self, msg);
            }
        }
        out
    }

    /// Scrub SHA-256 chaining state and partial-block buffer via DCE-resistant writes.
    #[inline]
    pub fn zeroize(&mut self)
        ensures
            final(self).wf(),
    {
        observe_zeroized_u32_8(&mut self.state);
        crate::aead::zeroize_64(&mut self.buf);
        self.buf_len = 0;
        self.total_bytes = 0;
    }
}

pub proof fn lemma_sha256_two_chunks(
    h0: Sha256,
    h1: Sha256,
    h2: Sha256,
    a: Seq<u8>,
    b: Seq<u8>,
    out: Seq<u8>,
)
    requires
        h2.wf(),
        spec_sha256_ctx_matches(&h0, Seq::empty()),
        spec_sha256_ctx_matches(&h0, Seq::empty()) ==> spec_sha256_ctx_matches(&h1, a),
        forall|prev: Seq<u8>|
            #[trigger] spec_sha256_ctx_matches(&h1, prev) ==> spec_sha256_ctx_matches(&h2, prev + b),
        out == spec_sha256_finalize_raw(h2.state@, h2.buf@, h2.buf_len, h2.total_bytes),
    ensures
        spec_sha256_ctx_matches(&h2, a + b),
        out == spec_sha256(a + b),
{
    assert(spec_sha256_ctx_matches(&h1, a));
    assert(spec_sha256_ctx_matches(&h2, a + b));
    lemma_sha256_streaming_eq(&h2, a + b);
}

pub fn sha256(data: &[u8]) -> (out: [u8; 32])
    ensures
        out@ == spec_sha256(data@),
{
    let mut h = Sha256::new();
    h.update(data);
    proof {
        lemma_sha256_streaming_eq(&h, data@);
    }
    h.finalize()
}

pub open spec fn spec_hmac_key_block(key: Seq<u8>) -> Seq<u8> {
    let raw = if key.len() > 64 { spec_sha256(key) } else { key };
    raw + Seq::new((64 - raw.len()) as nat, |_i: int| 0u8)
}

pub open spec fn spec_hmac_xor_pad(k_block: Seq<u8>, pad_byte: u8) -> Seq<u8> {
    Seq::new(64, |i: int| (k_block[i] ^ pad_byte))
}

pub open spec fn spec_hmac_sha256(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let kb = spec_hmac_key_block(key);
    let ipad = spec_hmac_xor_pad(kb, 0x36u8);
    let opad = spec_hmac_xor_pad(kb, 0x5cu8);
    spec_sha256(opad + spec_sha256(ipad + msg))
}

pub proof fn lemma_spec_hmac_sha256_len(key: Seq<u8>, msg: Seq<u8>)
    ensures
        spec_hmac_sha256(key, msg).len() == 32,
{
    let kb = spec_hmac_key_block(key);
    let ipad = spec_hmac_xor_pad(kb, 0x36u8);
    let opad = spec_hmac_xor_pad(kb, 0x5cu8);
    lemma_spec_sha256_len(opad + spec_sha256(ipad + msg));
}

/// RFC 2104 HMAC-SHA256.
#[inline(never)]
/// @ct_contract(id = Sha256Hmac, rdata_alt(key), rdata_alt(msg, max = 63), dae_len(key = 32), len(msg = 0..=512), secret(key, msg), nonvol = m3_param)
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> (mac: [u8; 32])
    ensures
        mac@.len() == 32,
        mac@ == spec_hmac_sha256(key@, msg@),
{
    let mut k_block = [0u8; 64];
    if key.len() > 64 {
        let mut kh = sha256(key);
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                forall|m: int| 0 <= m < i ==> k_block@[m] == kh@[m],
                forall|m: int| 32 <= m < 64 ==> k_block@[m] == 0u8,
            decreases 32 - i,
        {
            k_block[i] = kh[i];
            i += 1;
        }
        proof {
            lemma_spec_sha256_len(key@);
            assert(k_block@ =~= spec_hmac_key_block(key@));
        }
        crate::aead::zeroize_32(&mut kh);
    } else {
        let mut i: usize = 0;
        while i < key.len()
            invariant
                0 <= i <= key@.len(),
                key@.len() <= 64,
                forall|m: int| 0 <= m < i ==> k_block@[m] == key@[m],
                forall|m: int| (key@.len() as int) <= m < 64 ==> k_block@[m] == 0u8,
            decreases key@.len() - i,
        {
            k_block[i] = key[i];
            i += 1;
        }
        proof {
            assert(k_block@ =~= spec_hmac_key_block(key@));
        }
    }

    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    let mut i: usize = 0;
    while i < 64
        invariant
            0 <= i <= 64,
            k_block@ == spec_hmac_key_block(key@),
            forall|m: int| 0 <= m < i ==> #[trigger] ipad@[m] == (k_block@[m] ^ 0x36u8),
            forall|m: int| 0 <= m < i ==> #[trigger] opad@[m] == (k_block@[m] ^ 0x5cu8),
        decreases 64 - i,
    {
        ipad[i] = k_block[i] ^ 0x36;
        opad[i] = k_block[i] ^ 0x5c;
        i += 1;
    }
    proof {
        assert(ipad@ =~= spec_hmac_xor_pad(spec_hmac_key_block(key@), 0x36u8));
        assert(opad@ =~= spec_hmac_xor_pad(spec_hmac_key_block(key@), 0x5cu8));
    }

    let mut inner = Sha256::new();
    inner.update(&ipad);
    inner.update(msg);
    let mut inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_hash);
    let mac = outer.finalize();

    crate::aead::zeroize_64(&mut k_block);
    crate::aead::zeroize_64(&mut ipad);
    crate::aead::zeroize_64(&mut opad);
    crate::aead::zeroize_32(&mut inner_hash);
    inner.zeroize();
    outer.zeroize();
    mac
}

pub open spec fn spec_hkdf_extract(salt: Seq<u8>, ikm: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256(salt, ikm)
}

/// RFC 5869 `HKDF-Extract(salt, IKM) -> PRK`.
#[inline(never)]
pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> (prk: [u8; 32])
    ensures
        prk@.len() == 32,
        prk@ == spec_hkdf_extract(salt@, ikm@),
{
    if salt.len() == 0 {
        let zeros = [0u8; 32];
        proof {
            assert(spec_hmac_key_block(zeros@) =~= spec_hmac_key_block(salt@));
        }
        hmac_sha256(&zeros, ikm)
    } else {
        hmac_sha256(salt, ikm)
    }
}

pub open spec fn spec_tls13_label_prefix() -> Seq<u8> {
    seq![0x74u8, 0x6c, 0x73, 0x31, 0x33, 0x20] // b"tls13 "
}

pub open spec fn spec_hkdf_label_info(out_len: nat, label: Seq<u8>, context: Seq<u8>) -> Seq<u8> {
    let full_label = spec_tls13_label_prefix() + label;
    seq![((out_len / 256) % 256) as u8, (out_len % 256) as u8, (full_label.len() % 256) as u8]
        + full_label
        + seq![(context.len() % 256) as u8]
        + context
}

pub open spec fn spec_hkdf_expand_label(
    secret: Seq<u8>,
    label: Seq<u8>,
    context: Seq<u8>,
    out_len: nat,
) -> Seq<u8> {
    if out_len == 0 {
        Seq::empty()
    } else {
        // RFC 5869 HKDF-Expand T(1) = HMAC-Hash(PRK, info || 0x01), truncated to out_len <= 32
        spec_hmac_sha256(secret, spec_hkdf_label_info(out_len, label, context) + seq![0x01u8])
            .subrange(0, out_len as int)
    }
}

pub open spec fn spec_derive_secret(
    secret: Seq<u8>,
    label: Seq<u8>,
    transcript_hash: Seq<u8>,
) -> Seq<u8> {
    spec_hkdf_expand_label(secret, label, transcript_hash, 32)
}

pub proof fn lemma_spec_hkdf_expand_label_len(
    secret: Seq<u8>,
    label: Seq<u8>,
    context: Seq<u8>,
    out_len: nat,
)
    requires
        out_len <= 32,
    ensures
        spec_hkdf_expand_label(secret, label, context, out_len).len() == out_len,
{
    if out_len > 0 {
        lemma_spec_hmac_sha256_len(
            secret,
            spec_hkdf_label_info(out_len, label, context) + seq![0x01u8],
        );
    }
}

pub proof fn lemma_spec_derive_secret_len(
    secret: Seq<u8>,
    label: Seq<u8>,
    transcript_hash: Seq<u8>,
)
    ensures
        spec_derive_secret(secret, label, transcript_hash).len() == 32,
{
    lemma_spec_hkdf_expand_label_len(secret, label, transcript_hash, 32);
}

/// RFC 8446 §7.1 `HKDF-Expand-Label(Secret, Label, Context, Length)` for `Length <= 32`.
/// Writes `out.len()` bytes into `out`.
#[inline(never)]
/// @ct_contract(id = Sha256HkdfExpandLabel, rdata_primary(label), secret(secret, context, label), len(label = 1..=32, context = 0..=48, out = 12..=32), nonvol = m3_param)
pub fn hkdf_expand_label(
    secret: &[u8; 32],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
)
    requires
        label@.len() <= 32,
        context@.len() <= 48,
        old(out)@.len() <= 32,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == spec_hkdf_expand_label(secret@, label@, context@, old(out)@.len()),
{
    let out_len = out.len();
    // HkdfLabel structure:
    //   uint16 length = out_len
    //   opaque label<7..255> = "tls13 " + label
    //   opaque context<0..255> = context
    //   uint8 counter = 0x01
    let mut info = [0u8; 96];
    info[0] = ((out_len >> 8) & 0xff) as u8;
    info[1] = (out_len & 0xff) as u8;
    let full_label_len = 6 + label.len();
    info[2] = full_label_len as u8;
    // "tls13 "
    info[3] = 0x74;
    info[4] = 0x6c;
    info[5] = 0x73;
    info[6] = 0x31;
    info[7] = 0x33;
    info[8] = 0x20;
    proof {
        assert((((out_len >> 8usize) & 0xffusize) as u8) == 0u8
            && ((out_len & 0xffusize) as u8) == (out_len as u8)) by (bit_vector)
            requires
                out_len <= 32usize,
        ;
    }

    let mut i: usize = 0;
    while i < label.len()
        invariant
            0 <= i <= label@.len(),
            label@.len() <= 32,
            full_label_len == 6 + label@.len(),
            info@[0] == 0u8,
            info@[1] == (out_len as u8),
            info@[2] == (full_label_len as u8),
            info@[3] == 0x74u8 && info@[4] == 0x6cu8 && info@[5] == 0x73u8,
            info@[6] == 0x31u8 && info@[7] == 0x33u8 && info@[8] == 0x20u8,
            forall|m: int| 0 <= m < i ==> info@[9 + m] == label@[m],
        decreases label@.len() - i,
    {
        info[9 + i] = label[i];
        i += 1;
    }

    let ctx_off = 9 + label.len();
    info[ctx_off] = context.len() as u8;
    let mut j: usize = 0;
    while j < context.len()
        invariant
            0 <= j <= context@.len(),
            context@.len() <= 48,
            ctx_off == 9 + label@.len(),
            label@.len() <= 32,
            full_label_len == 6 + label@.len(),
            info@[0] == 0u8,
            info@[1] == (out_len as u8),
            info@[2] == (full_label_len as u8),
            info@[3] == 0x74u8 && info@[4] == 0x6cu8 && info@[5] == 0x73u8,
            info@[6] == 0x31u8 && info@[7] == 0x33u8 && info@[8] == 0x20u8,
            forall|m: int| 0 <= m < (label@.len() as int) ==> info@[9 + m] == label@[m],
            info@[ctx_off as int] == (context@.len() as u8),
            forall|m: int| 0 <= m < j ==> info@[(ctx_off as int) + 1 + m] == context@[m],
        decreases context@.len() - j,
    {
        info[ctx_off + 1 + j] = context[j];
        j += 1;
    }

    let counter_off = ctx_off + 1 + context.len();
    info[counter_off] = 1;
    let total_info_len = counter_off + 1;
    proof {
        let expected_info = spec_hkdf_label_info(out_len as nat, label@, context@) + seq![0x01u8];
        assert(info@.subrange(0, total_info_len as int) =~= expected_info);
    }

    let mut okm = hmac_sha256(secret, &info[..total_info_len]);
    let mut k: usize = 0;
    while k < out_len
        invariant
            0 <= k <= out_len,
            out_len == out@.len(),
            out@.len() == old(out)@.len(),
            out_len <= 32,
            forall|m: int| 0 <= m < k ==> #[trigger] out@[m] == okm@[m],
        decreases out_len - k,
    {
        out[k] = okm[k];
        k += 1;
    }
    proof {
        if out_len == 0 {
            assert(out@ =~= Seq::<u8>::empty());
        } else {
            assert(out@ =~= okm@.subrange(0, out_len as int));
        }
    }
    crate::aead::zeroize_32(&mut okm);
    crate::aead::zeroize_slice(&mut info);
}

/// RFC 8446 §7.1 `Derive-Secret(Secret, Label, Transcript-Hash) -> [u8; 32]`.
pub fn derive_secret(
    secret: &[u8; 32],
    label: &[u8],
    transcript_hash: &[u8; 32],
) -> (out: [u8; 32])
    requires
        label@.len() <= 32,
    ensures
        out@.len() == 32,
        out@ == spec_derive_secret(secret@, label@, transcript_hash@),
{
    let mut out = [0u8; 32];
    hkdf_expand_label(secret, label, transcript_hash, &mut out);
    out
}

} // verus!
