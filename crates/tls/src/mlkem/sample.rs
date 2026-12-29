//! ML-KEM-768 (FIPS 203) sampling: `SampleNTT` (Algorithm 7, with an explicit, fail-closed
//! iteration cap) and `SamplePolyCBD_2` (Algorithm 8, `eta = 2`).

use vstd::prelude::*;

use crate::keccak::*;
use crate::mlkem::field::*;
use crate::mlkem::hash::*;

verus! {

/// Upper bound on SHAKE128 blocks (168 bytes = 56 three-byte groups each) consumed by one
/// `SampleNTT`: 64 blocks = 3584 loop iterations, far above FIPS 203 Appendix B Table 4's 280.
pub const SAMPLE_NTT_MAX_BLOCKS: usize = 64;

/// FIPS 203 Algorithm 7 over a fixed byte stream (successive 3-byte `XOF.Squeeze` outputs),
/// with the loop bounded by `max_it` iterations. `None` means the cap was reached with fewer
/// than 256 coefficients (fail closed: never a partial polynomial).
pub open spec fn spec_sample_ntt_loop(
    stream: Seq<u8>,
    it: int,
    max_it: int,
    acc: Seq<u16>,
) -> Option<Seq<u16>>
    decreases max_it - it,
{
    if acc.len() >= 256 {
        Some(acc)
    } else if it >= max_it {
        None
    } else {
        let c0 = stream[3 * it] as int;
        let c1 = stream[3 * it + 1] as int;
        let c2 = stream[3 * it + 2] as int;
        let d1 = c0 + 256 * (c1 % 16);
        let d2 = c1 / 16 + 16 * c2;
        let a1 = if d1 < 3329 {
            acc.push(d1 as u16)
        } else {
            acc
        };
        let a2 = if d2 < 3329 && a1.len() < 256 {
            a1.push(d2 as u16)
        } else {
            a1
        };
        spec_sample_ntt_loop(stream, it + 1, max_it, a2)
    }
}

/// `SampleNTT(seed)` with a cap of `mb` SHAKE128 blocks (`seed = rho || b0 || b1`).
pub open spec fn spec_sample_ntt(seed: Seq<u8>, mb: nat) -> Option<Seq<u16>> {
    spec_sample_ntt_loop(spec_shake128(seed, 168 * mb), 0, 56 * mb as int, Seq::empty())
}

/// FIPS 203 Algorithm 8 `SamplePolyCBD_2`: `f[i] = (x - y) mod q` with
/// `x = b[4i] + b[4i + 1]`, `y = b[4i + 2] + b[4i + 3]` (bits of the byte string).
pub open spec fn spec_cbd2(b: Seq<u8>) -> Seq<u16> {
    Seq::new(
        256,
        |i: int|
            spec_sub_q(
                crate::mlkem::encode::spec_bbit(b, 4 * i)
                    + crate::mlkem::encode::spec_bbit(b, 4 * i + 1),
                crate::mlkem::encode::spec_bbit(b, 4 * i + 2)
                    + crate::mlkem::encode::spec_bbit(b, 4 * i + 3),
            ) as u16,
    )
}

/// `SamplePolyCBD_2` of 128 PRF bytes.
#[inline(never)]
pub fn sample_poly_cbd2(b: &[u8; 128], f: &mut Poly)
    ensures
        final(f)@ == spec_cbd2(b@),
        spec_poly_canon(final(f)@),
{
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            forall|k: int| 0 <= k < i ==> #[trigger] f@[k] == spec_cbd2(b@)[k],
            forall|k: int| 0 <= k < i ==> #[trigger] f@[k] < 3329,
        decreases 256 - i,
    {
        let t: usize = 4 * i;
        let by: u8 = b[t / 8];
        let s: u8 = (t % 8) as u8;
        let b0: u32 = ((by >> s) & 1) as u32;
        let b1: u32 = ((by >> (s + 1)) & 1) as u32;
        let b2: u32 = ((by >> (s + 2)) & 1) as u32;
        let b3: u32 = ((by >> (s + 3)) & 1) as u32;
        proof {
            assert(s == 0 || s == 4);
            assert((t + 1) / 8 == t / 8 && (t + 2) / 8 == t / 8 && (t + 3) / 8 == t / 8);
            assert(((by >> s) & 1u8) <= 1u8 && ((by >> (s + 1)) & 1u8) <= 1u8) by (bit_vector)
                requires
                    s == 0u8 || s == 4u8,
            ;
            assert(((by >> (s + 2)) & 1u8) <= 1u8 && ((by >> (s + 3)) & 1u8) <= 1u8) by (bit_vector)
                requires
                    s == 0u8 || s == 4u8,
            ;
            assert((t + 1) % 8 == s + 1 && (t + 2) % 8 == s + 2 && (t + 3) % 8 == s + 3);
        }
        let x: u32 = b0 + b1;
        let y: u32 = b2 + b3;
        let r = sub_mod_q(x, y);
        f[i] = r as u16;
        i += 1;
    }
    proof {
        assert(f@ =~= spec_cbd2(b@));
        assert forall|k: int| 0 <= k < 256 implies f@[k] < 3329 by {}
    }
}

/// `SampleNTT(rho || b0 || b1)` into `out` with a caller-supplied cap of `max_blocks`
/// SHAKE128 blocks (used by tests to exercise the fail-closed cap path).
///
/// Returns `true` and the Algorithm 7 output, or `false` with `out` all zero when the cap is
/// reached. In both cases `hs` is scrubbed.
#[allow(unused_variables)]
pub(crate) fn sample_ntt_capped(
    out: &mut Poly,
    rho: &[u8],
    b0: u8,
    b1: u8,
    hs: &mut SamplerScratch,
    max_blocks: usize,
) -> (ok: bool)
    requires
        rho@.len() == 32,
        old(hs).ready(),
        1 <= max_blocks <= 64,
    ensures
        final(hs).ready(),
        ok == (spec_sample_ntt(rho@.push(b0).push(b1), max_blocks as nat) is Some),
        ok ==> (spec_sample_ntt(rho@.push(b0).push(b1), max_blocks as nat) matches Some(v)
            && final(out)@ == v && spec_poly_canon(final(out)@)),
        !ok ==> forall|k: int| 0 <= k < 256 ==> final(out)@[k] == 0u16,
{
    let mut state: KeccakState = [0u64; 25];
    let mut blk_buf: [u8; 168] = [0u8; 168];
    proof {
        assert(state@ =~= spec_zero_state());
    }
    let ghost seed = rho@.push(b0).push(b1);
    shake128_absorb_34(&mut state, rho, b0, b1);
    let ghost s0 = spec_keccak_absorb_final(seed, 168, 0x1fu8);
    let ghost stream = spec_shake128(seed, 168 * (max_blocks as nat));
    let ghost max_it: int = 56 * (max_blocks as int);
    let ghost target = spec_sample_ntt_loop(stream, 0, max_it, Seq::empty());
    proof {
        assert(spec_keccak_f_iter(s0, 0) == s0);
    }

    let mut count: usize = 0;
    let mut blk: usize = 0;
    proof {
        assert(out@.subrange(0, 0) =~= Seq::<u16>::empty());
    }
    while count < 256 && blk < max_blocks
        invariant
            0 <= count <= 256,
            0 <= blk <= max_blocks,
            1 <= max_blocks <= 64,
            state@ == spec_keccak_f_iter(s0, blk as nat),
            stream == spec_shake128(seed, 168 * (max_blocks as nat)),
            s0 == spec_keccak_absorb_final(seed, 168, 0x1fu8),
            max_it == 56 * (max_blocks as int),
            forall|k: int| 0 <= k < count ==> #[trigger] out@[k] < 3329,
            spec_sample_ntt_loop(stream, 56 * (blk as int), max_it, out@.subrange(0, count as int))
                == target,
        decreases (max_blocks - blk) as int,
    {
        serialize_state(&state, &mut blk_buf, SHAKE128_RATE);
        let ghost blk_bytes = blk_buf@;
        proof {
            assert forall|j: int| 0 <= j < 168 implies #[trigger] blk_bytes[j] == stream[168 * (blk as int) + j] by {
                assert((168 * (blk as int) + j) / 168 == (blk as int));
                assert((168 * (blk as int) + j) % 168 == j);
                assert(blk_bytes[j] == spec_keccak_squeeze_byte(s0, 168, 168 * (blk as int) + j));
                assert(168 * (blk as int) + j < 168 * (max_blocks as int)) by (nonlinear_arith)
                    requires
                        0 <= j < 168,
                        (blk as int) + 1 <= (max_blocks as int),
                ;
            }
        }
        let mut g: usize = 0;
        while g < 56
            invariant
                0 <= g <= 56,
                0 <= count <= 256,
                0 <= blk < max_blocks,
                1 <= max_blocks <= 64,
                stream == spec_shake128(seed, 168 * (max_blocks as nat)),
                max_it == 56 * (max_blocks as int),
                blk_buf@ == blk_bytes,
                forall|j: int| 0 <= j < 168 ==> #[trigger] blk_bytes[j] == stream[168 * (blk as int) + j],
                forall|k: int| 0 <= k < count ==> #[trigger] out@[k] < 3329,
                spec_sample_ntt_loop(
                    stream,
                    56 * (blk as int) + g as int,
                    max_it,
                    out@.subrange(0, count as int),
                ) == target,
            decreases 56 - g,
        {
            if count < 256 {
                let c0: u32 = blk_buf[3 * g] as u32;
                let c1: u32 = blk_buf[3 * g + 1] as u32;
                let c2: u32 = blk_buf[3 * g + 2] as u32;
                proof {
                    assert(c0 <= 255 && c1 <= 255 && c2 <= 255);
                    assert((c1 & 15u32) <= 15u32 && (c1 >> 4u32) <= 15u32) by (bit_vector)
                        requires
                            c1 <= 255u32,
                    ;
                }
                let d1: u32 = c0 + 256 * (c1 & 15);
                let d2: u32 = (c1 >> 4) + 16 * c2;
                let ghost acc0 = out@.subrange(0, count as int);
                let ghost it: int = 56 * (blk as int) + g as int;
                proof {
                    assert(c1 & 15u32 == c1 % 16u32) by (bit_vector);
                    assert((c1 >> 4u32) == c1 / 16u32) by (bit_vector);
                    assert(stream[3 * it] == blk_bytes[3 * g as int]);
                    assert(stream[3 * it + 1] == blk_bytes[3 * g as int + 1]);
                    assert(stream[3 * it + 2] == blk_bytes[3 * g as int + 2]);
                    assert(it < max_it);
                }
                let mut cnt = count;
                if d1 < 3329 {
                    out[cnt] = d1 as u16;
                    cnt += 1;
                }
                if d2 < 3329 && cnt < 256 {
                    out[cnt] = d2 as u16;
                    cnt += 1;
                }
                proof {
                    let a1 = if d1 < 3329 { acc0.push(d1 as u16) } else { acc0 };
                    let a2 = if d2 < 3329 && a1.len() < 256 { a1.push(d2 as u16) } else { a1 };
                    assert(out@.subrange(0, cnt as int) =~= a2);
                    assert(spec_sample_ntt_loop(stream, it, max_it, acc0)
                        == spec_sample_ntt_loop(stream, it + 1, max_it, a2));
                }
                count = cnt;
            } else {
                proof {
                    let acc0 = out@.subrange(0, count as int);
                    assert(acc0.len() == 256);
                }
            }
            g += 1;
        }
        keccak_f1600(&mut state);
        proof {
            lemma_keccak_f_iter_succ(s0, blk as nat);
        }
        blk += 1;
    }
    proof {
        let acc = out@.subrange(0, count as int);
        if count == 256 {
            assert(acc.len() >= 256);
        } else {
            assert(blk == max_blocks);
            assert(56 * (blk as int) == max_it);
        }
    }
    let ok = count == 256;
    if !ok {
        zeroize_poly(out);
    }
    ok
}

/// Squeeze one 168-byte SHAKE128 block and run up to 56 Algorithm 7 rejection steps into `out`.
#[inline(never)]
#[allow(unused_variables)]
fn sample_ntt_squeeze_block(
    out: &mut Poly,
    mut count: usize,
    state: &KeccakState,
    blk_buf: &mut [u8; 168],
    blk: usize,
    max_blocks: usize,
    Ghost(seed): Ghost<Seq<u8>>,
    Ghost(s0): Ghost<Seq<u64>>,
    Ghost(stream): Ghost<Seq<u8>>,
    Ghost(max_it): Ghost<int>,
    Ghost(target): Ghost<Option<Seq<u16>>>,
) -> (new_count: usize)
    requires
        0 <= count <= 256,
        0 <= blk < max_blocks,
        1 <= max_blocks <= 64,
        state@ == spec_keccak_f_iter(s0, blk as nat),
        stream == spec_shake128(seed, 168 * (max_blocks as nat)),
        s0 == spec_keccak_absorb_final(seed, 168, 0x1fu8),
        max_it == 56 * (max_blocks as int),
        forall|k: int| 0 <= k < count ==> #[trigger] old(out)@[k] < 3329,
        spec_sample_ntt_loop(
            stream,
            56 * (blk as int),
            max_it,
            old(out)@.subrange(0, count as int),
        ) == target,
    ensures
        0 <= new_count <= 256,
        new_count >= count,
        forall|k: int| 0 <= k < new_count ==> #[trigger] final(out)@[k] < 3329,
        spec_sample_ntt_loop(
            stream,
            56 * ((blk + 1) as int),
            max_it,
            final(out)@.subrange(0, new_count as int),
        ) == target,
{
    serialize_state(state, blk_buf, SHAKE128_RATE);
    let ghost blk_bytes = blk_buf@;
    proof {
        assert forall|j: int| 0 <= j < 168 implies #[trigger] blk_bytes[j] == stream[168 * (blk as int) + j] by {
            assert((168 * (blk as int) + j) / 168 == (blk as int));
            assert((168 * (blk as int) + j) % 168 == j);
            assert(blk_bytes[j] == spec_keccak_squeeze_byte(s0, 168, 168 * (blk as int) + j));
            assert(168 * (blk as int) + j < 168 * (max_blocks as int)) by (nonlinear_arith)
                requires
                    0 <= j < 168,
                    (blk as int) + 1 <= (max_blocks as int),
            ;
        }
    }
    let ghost init_count = count;
    let mut g: usize = 0;
    while g < 56
        invariant
            0 <= g <= 56,
            init_count <= count <= 256,
            old(out)@.len() == 256,
            0 <= blk < max_blocks,
            1 <= max_blocks <= 64,
            stream == spec_shake128(seed, 168 * (max_blocks as nat)),
            max_it == 56 * (max_blocks as int),
            blk_buf@ == blk_bytes,
            forall|j: int| 0 <= j < 168 ==> #[trigger] blk_bytes[j] == stream[168 * (blk as int) + j],
            forall|k: int| 0 <= k < count ==> #[trigger] out@[k] < 3329,
            spec_sample_ntt_loop(
                stream,
                56 * (blk as int) + g as int,
                max_it,
                out@.subrange(0, count as int),
            ) == target,
        decreases 56 - g,
    {
        if count < 256 {
            let c0: u32 = blk_buf[3 * g] as u32;
            let c1: u32 = blk_buf[3 * g + 1] as u32;
            let c2: u32 = blk_buf[3 * g + 2] as u32;
            proof {
                assert(c0 <= 255 && c1 <= 255 && c2 <= 255);
                assert((c1 & 15u32) <= 15u32 && (c1 >> 4u32) <= 15u32) by (bit_vector)
                    requires
                        c1 <= 255u32,
                ;
            }
            let d1: u32 = c0 + 256 * (c1 & 15);
            let d2: u32 = (c1 >> 4) + 16 * c2;
            let ghost acc0 = out@.subrange(0, count as int);
            let ghost it: int = 56 * (blk as int) + g as int;
            proof {
                assert(c1 & 15u32 == c1 % 16u32) by (bit_vector);
                assert((c1 >> 4u32) == c1 / 16u32) by (bit_vector);
                assert(stream[3 * it] == blk_bytes[3 * g as int]);
                assert(stream[3 * it + 1] == blk_bytes[3 * g as int + 1]);
                assert(stream[3 * it + 2] == blk_bytes[3 * g as int + 2]);
                assert(it < max_it);
            }
            let mut cnt = count;
            if d1 < 3329 {
                out[cnt] = d1 as u16;
                cnt += 1;
            }
            if d2 < 3329 && cnt < 256 {
                out[cnt] = d2 as u16;
                cnt += 1;
            }
            proof {
                let a1 = if d1 < 3329 { acc0.push(d1 as u16) } else { acc0 };
                let a2 = if d2 < 3329 && a1.len() < 256 { a1.push(d2 as u16) } else { a1 };
                assert(out@.subrange(0, cnt as int) =~= a2);
                assert(spec_sample_ntt_loop(stream, it, max_it, acc0)
                    == spec_sample_ntt_loop(stream, it + 1, max_it, a2));
            }
            count = cnt;
        }
        g += 1;
    }
    count
}

/// 4-way parallel `SampleNTT(rho || b0s[l] || b1s[l])` using `keccak_f1600_x4`.
/// Returns `true` iff all four polynomials succeeded under `max_blocks`.
#[allow(unused_variables)]
pub(crate) fn sample_ntt_x4_capped(
    outs: &mut [Poly; 4],
    rho: &[u8; 32],
    b0s: &[u8; 4],
    b1s: &[u8; 4],
    max_blocks: usize,
) -> (ok: bool)
    requires
        1 <= max_blocks <= 64,
    ensures
        ok == (
            spec_sample_ntt(rho@.push(b0s@[0]).push(b1s@[0]), max_blocks as nat) is Some
            && spec_sample_ntt(rho@.push(b0s@[1]).push(b1s@[1]), max_blocks as nat) is Some
            && spec_sample_ntt(rho@.push(b0s@[2]).push(b1s@[2]), max_blocks as nat) is Some
            && spec_sample_ntt(rho@.push(b0s@[3]).push(b1s@[3]), max_blocks as nat) is Some
        ),
        ok ==> (
            (spec_sample_ntt(rho@.push(b0s@[0]).push(b1s@[0]), max_blocks as nat) matches Some(v0)
                && final(outs)@[0]@ == v0 && spec_poly_canon(final(outs)@[0]@))
            && (spec_sample_ntt(rho@.push(b0s@[1]).push(b1s@[1]), max_blocks as nat) matches Some(v1)
                && final(outs)@[1]@ == v1 && spec_poly_canon(final(outs)@[1]@))
            && (spec_sample_ntt(rho@.push(b0s@[2]).push(b1s@[2]), max_blocks as nat) matches Some(v2)
                && final(outs)@[2]@ == v2 && spec_poly_canon(final(outs)@[2]@))
            && (spec_sample_ntt(rho@.push(b0s@[3]).push(b1s@[3]), max_blocks as nat) matches Some(v3)
                && final(outs)@[3]@ == v3 && spec_poly_canon(final(outs)@[3]@))
        ),
        !ok ==> forall|l: int, k: int| 0 <= l < 4 && 0 <= k < 256 ==> final(outs)@[l]@[k] == 0u16,
{
    let mut states: [KeccakState; 4] = [[0u64; 25]; 4];
    let mut ws: [KeccakState; 8] = [[0u64; 25]; 8];
    let mut blk_buf: [u8; 168] = [0u8; 168];
    proof {
        assert forall|l: int| 0 <= l < 4 implies states@[l]@ == spec_zero_state() by {
            assert(states@[l]@ =~= spec_zero_state());
        }
    }
    shake128_absorb_34_x4(&mut states, &mut ws, rho, b0s, b1s);

    let ghost max_it: int = 56 * (max_blocks as int);
    let ghost seeds: Seq<Seq<u8>> = Seq::new(4, |l: int| rho@.push(b0s@[l]).push(b1s@[l]));
    let ghost s0s: Seq<Seq<u64>> = Seq::new(4, |l: int| spec_keccak_absorb_final(seeds[l], 168, 0x1fu8));
    let ghost streams: Seq<Seq<u8>> = Seq::new(4, |l: int| spec_shake128(seeds[l], 168 * (max_blocks as nat)));
    let ghost targets: Seq<Option<Seq<u16>>> = Seq::new(4, |l: int| spec_sample_ntt_loop(streams[l], 0, max_it, Seq::empty()));

    let mut counts: [usize; 4] = [0usize; 4];
    let mut blk: usize = 0;
    proof {
        assert forall|l: int| 0 <= l < 4 implies spec_keccak_f_iter(s0s[l], 0) == s0s[l] by {}
        assert forall|l: int| 0 <= l < 4 implies outs@[l]@.subrange(0, 0) =~= Seq::<u16>::empty() by {}
    }

    while blk < max_blocks && (counts[0] < 256 || counts[1] < 256 || counts[2] < 256 || counts[3] < 256)
        invariant
            0 <= blk <= max_blocks,
            1 <= max_blocks <= 64,
            max_it == 56 * (max_blocks as int),
            seeds.len() == 4 && s0s.len() == 4 && streams.len() == 4 && targets.len() == 4,
            forall|l: int| 0 <= l < 4 ==> seeds[l] == rho@.push(b0s@[l]).push(b1s@[l]),
            forall|l: int| 0 <= l < 4 ==> s0s[l] == spec_keccak_absorb_final(seeds[l], 168, 0x1fu8),
            forall|l: int| 0 <= l < 4 ==> streams[l] == spec_shake128(seeds[l], 168 * (max_blocks as nat)),
            forall|l: int| 0 <= l < 4 ==> targets[l] == spec_sample_ntt_loop(streams[l], 0, max_it, Seq::empty()),
            forall|l: int| 0 <= l < 4 ==> states@[l]@ == spec_keccak_f_iter(s0s[l], blk as nat),
            forall|k: int, j: int| 0 <= k < 8 && 0 <= j < 25 ==> ws@[k]@[j] == 0u64,
            forall|l: int| 0 <= l < 4 ==> 0 <= #[trigger] counts@[l] <= 256,
            forall|l: int, k: int| 0 <= l < 4 && 0 <= k < counts@[l] ==> #[trigger] outs@[l]@[k] < 3329,
            forall|l: int| 0 <= l < 4 ==> spec_sample_ntt_loop(
                streams[l],
                56 * (blk as int),
                max_it,
                outs@[l]@.subrange(0, counts@[l] as int),
            ) == targets[l],
        decreases (max_blocks - blk) as int,
    {
        if counts[0] < 256 {
            counts[0] = sample_ntt_squeeze_block(
                &mut outs[0], counts[0], &states[0], &mut blk_buf, blk, max_blocks,
                Ghost(seeds[0]), Ghost(s0s[0]), Ghost(streams[0]), Ghost(max_it), Ghost(targets[0]),
            );
        } else {
            proof {
                assert(outs@[0]@.subrange(0, 256).len() == 256);
                assert(spec_sample_ntt_loop(streams[0], 56 * ((blk + 1) as int), max_it, outs@[0]@.subrange(0, 256))
                    == Some(outs@[0]@.subrange(0, 256)));
            }
        }
        if counts[1] < 256 {
            counts[1] = sample_ntt_squeeze_block(
                &mut outs[1], counts[1], &states[1], &mut blk_buf, blk, max_blocks,
                Ghost(seeds[1]), Ghost(s0s[1]), Ghost(streams[1]), Ghost(max_it), Ghost(targets[1]),
            );
        } else {
            proof {
                assert(outs@[1]@.subrange(0, 256).len() == 256);
                assert(spec_sample_ntt_loop(streams[1], 56 * ((blk + 1) as int), max_it, outs@[1]@.subrange(0, 256))
                    == Some(outs@[1]@.subrange(0, 256)));
            }
        }
        if counts[2] < 256 {
            counts[2] = sample_ntt_squeeze_block(
                &mut outs[2], counts[2], &states[2], &mut blk_buf, blk, max_blocks,
                Ghost(seeds[2]), Ghost(s0s[2]), Ghost(streams[2]), Ghost(max_it), Ghost(targets[2]),
            );
        } else {
            proof {
                assert(outs@[2]@.subrange(0, 256).len() == 256);
                assert(spec_sample_ntt_loop(streams[2], 56 * ((blk + 1) as int), max_it, outs@[2]@.subrange(0, 256))
                    == Some(outs@[2]@.subrange(0, 256)));
            }
        }
        if counts[3] < 256 {
            counts[3] = sample_ntt_squeeze_block(
                &mut outs[3], counts[3], &states[3], &mut blk_buf, blk, max_blocks,
                Ghost(seeds[3]), Ghost(s0s[3]), Ghost(streams[3]), Ghost(max_it), Ghost(targets[3]),
            );
        } else {
            proof {
                assert(outs@[3]@.subrange(0, 256).len() == 256);
                assert(spec_sample_ntt_loop(streams[3], 56 * ((blk + 1) as int), max_it, outs@[3]@.subrange(0, 256))
                    == Some(outs@[3]@.subrange(0, 256)));
            }
        }
        keccak_f1600_x4(&mut states, &mut ws);
        proof {
            assert forall|l: int| 0 <= l < 4 implies states@[l]@ == spec_keccak_f_iter(s0s[l], (blk + 1) as nat) by {
                lemma_keccak_f_iter_succ(s0s[l], blk as nat);
            }
        }
        blk += 1;
    }

    let ok = counts[0] == 256 && counts[1] == 256 && counts[2] == 256 && counts[3] == 256;
    proof {
        assert forall|l: int| 0 <= l < 4 implies (counts@[l] == 256) == (targets[l] is Some) by {
            let acc = outs@[l]@.subrange(0, counts@[l] as int);
            if counts@[l] == 256 {
                assert(acc.len() == 256);
                assert(acc =~= outs@[l]@);
            } else {
                assert(blk == max_blocks);
                assert(56 * (blk as int) == max_it);
            }
        }
        assert forall|l: int| 0 <= l < 4 && targets[l] is Some implies outs@[l]@ == targets[l]->Some_0 by {
            assert(counts@[l] == 256);
            assert(outs@[l]@.subrange(0, 256) =~= outs@[l]@);
        }
    }
    if !ok {
        zeroize_poly(&mut outs[0]);
        zeroize_poly(&mut outs[1]);
        zeroize_poly(&mut outs[2]);
        zeroize_poly(&mut outs[3]);
    }
    ok
}

impl SamplerScratch {
    /// Configure the sponge for SHAKE128.
    #[inline(always)]
    pub fn start_shake128(&mut self)
        requires
            old(self).ready(),
        ensures
            final(self).is_zero(),
            final(self).sponge.rate == 168,
            final(self).sponge.ds == 0x1fu8,
            final(self).sponge.wf(),
            final(self).xof.rate == old(self).xof.rate,
            spec_valid_rate(final(self).xof.rate as int),
            spec_sponge_matches(&final(self).sponge, Seq::empty()),
    {
        self.start(SHAKE128_RATE, SHAKE_DS);
    }
}

/// FIPS 203 Algorithm 7 `SampleNTT(rho || b0 || b1)` into `out` using [`SAMPLE_NTT_MAX_BLOCKS`].
///
/// Returns `true` and the Algorithm 7 output, or `false` with `out` all zero if the cap is
/// reached. In both cases `hs` is scrubbed.
pub fn sample_ntt(out: &mut Poly, rho: &[u8], b0: u8, b1: u8, hs: &mut SamplerScratch) -> (ok: bool)
    requires
        rho@.len() == 32,
        old(hs).ready(),
    ensures
        final(hs).ready(),
        ok == (spec_sample_ntt(rho@.push(b0).push(b1), SAMPLE_NTT_MAX_BLOCKS as nat) is Some),
        ok ==> (spec_sample_ntt(rho@.push(b0).push(b1), SAMPLE_NTT_MAX_BLOCKS as nat) matches Some(v)
            && final(out)@ == v && spec_poly_canon(final(out)@)),
        !ok ==> forall|k: int| 0 <= k < 256 ==> final(out)@[k] == 0u16,
{
    sample_ntt_capped(out, rho, b0, b1, hs, SAMPLE_NTT_MAX_BLOCKS)
}

} // verus!
