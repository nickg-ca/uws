//! ML-KEM-768 K-PKE (FIPS 203 Algorithms 13-15): key generation, encryption, decryption.
//!
//! All secret intermediates (`s_hat`, `y_hat`, `e`, `e1`, `e2`, PRF output, sponge state, ...)
//! live in the caller-visible [`PkeScratch`], which is all-zero again on every return path
//! (success or cap failure). The matrix `A_hat` is never stored: each entry is generated on the
//! fly by `SampleNTT` into one scratch polynomial.

use vstd::prelude::*;

use crate::aead::zeroize_slice;
use crate::mlkem::encode::*;
use crate::mlkem::field::*;
use crate::mlkem::hash::*;
use crate::mlkem::ntt::*;
use crate::mlkem::sample::*;

verus! {

pub open spec fn spec_all_zero(s: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> s[k] == 0u8
}

/// `SamplePolyCBD_2(PRF_2(seed, n))`.
pub open spec fn spec_prf_cbd(seed: Seq<u8>, n: int) -> Seq<u16> {
    spec_cbd2(crate::keccak::spec_shake256(seed.push(n as u8), 128))
}

/// `NTT(SamplePolyCBD_2(PRF_2(seed, n)))`.
pub open spec fn spec_noise_ntt(seed: Seq<u8>, n: int) -> Seq<u16> {
    spec_ntt(spec_prf_cbd(seed, n))
}

/// `SampleNTT(rho || a || b)` with a cap of `mb` blocks.
pub open spec fn spec_entry(rho: Seq<u8>, a: int, b: int, mb: nat) -> Option<Seq<u16>> {
    spec_sample_ntt(rho.push(a as u8).push(b as u8), mb)
}

/// The sampled polynomial, or the zero polynomial when sampling failed (never used then).
pub open spec fn spec_entry_poly(rho: Seq<u8>, a: int, b: int, mb: nat) -> Seq<u16> {
    match spec_entry(rho, a, b, mb) {
        Some(v) => v,
        None => spec_zero_poly(),
    }
}

/// Entry `j` of row `i` of `A_hat` (`tr == false`: `A_hat[i, j] = SampleNTT(rho || j || i)`) or of
/// `A_hat^T` (`tr == true`: `A_hat[j, i] = SampleNTT(rho || i || j)`).
pub open spec fn spec_row_entry(rho: Seq<u8>, tr: bool, i: int, j: int, mb: nat) -> Option<Seq<u16>> {
    if tr {
        spec_entry(rho, i, j, mb)
    } else {
        spec_entry(rho, j, i, mb)
    }
}

pub open spec fn spec_row_entry_poly(rho: Seq<u8>, tr: bool, i: int, j: int, mb: nat) -> Seq<u16> {
    match spec_row_entry(rho, tr, i, j, mb) {
        Some(v) => v,
        None => spec_zero_poly(),
    }
}

/// Every entry of `A_hat` is sampled successfully under the cap.
pub open spec fn spec_matrix_ok(rho: Seq<u8>, mb: nat) -> bool {
    forall|a: int, b: int| 0 <= a < 3 && 0 <= b < 3 ==> #[trigger] spec_entry(rho, a, b, mb) is Some
}

/// All three entries of one row succeed.
pub open spec fn spec_row_ok(rho: Seq<u8>, tr: bool, i: int, mb: nat) -> bool {
    spec_row_entry(rho, tr, i, 0, mb) is Some && spec_row_entry(rho, tr, i, 1, mb) is Some
        && spec_row_entry(rho, tr, i, 2, mb) is Some
}

/// `sum_j x_j o y_j` over `T_q`, accumulated left to right starting from zero.
#[verifier::opaque]
pub open spec fn spec_dot3(
    x0: Seq<u16>,
    x1: Seq<u16>,
    x2: Seq<u16>,
    y0: Seq<u16>,
    y1: Seq<u16>,
    y2: Seq<u16>,
) -> Seq<u16> {
    spec_poly_add(
        spec_poly_add(
            spec_poly_add(spec_zero_poly(), spec_multiply_ntts(x0, y0)),
            spec_multiply_ntts(x1, y1),
        ),
        spec_multiply_ntts(x2, y2),
    )
}

/// `sum_j A[i][j] o v_j` for one (possibly transposed) row.
#[verifier::opaque]
pub open spec fn spec_row_dot(
    rho: Seq<u8>,
    tr: bool,
    i: int,
    mb: nat,
    v0: Seq<u16>,
    v1: Seq<u16>,
    v2: Seq<u16>,
) -> Seq<u16> {
    spec_dot3(
        spec_row_entry_poly(rho, tr, i, 0, mb),
        spec_row_entry_poly(rho, tr, i, 1, mb),
        spec_row_entry_poly(rho, tr, i, 2, mb),
        v0,
        v1,
        v2,
    )
}

/// `t_hat[i] = (A_hat o s_hat)[i] + e_hat[i]`.
#[verifier::opaque]
pub open spec fn spec_t_hat(rho: Seq<u8>, sigma: Seq<u8>, i: int, mb: nat) -> Seq<u16> {
    spec_poly_add(
        spec_row_dot(
            rho,
            false,
            i,
            mb,
            spec_noise_ntt(sigma, 0),
            spec_noise_ntt(sigma, 1),
            spec_noise_ntt(sigma, 2),
        ),
        spec_noise_ntt(sigma, 3 + i),
    )
}

/// FIPS 203 Algorithm 13 `K-PKE.KeyGen(d)`: `(ek_PKE, dk_PKE)`, or `None` if `SampleNTT` hits the
/// cap.
pub open spec fn spec_k_pke_keygen(d: Seq<u8>, mb: nat) -> Option<(Seq<u8>, Seq<u8>)> {
    let g = crate::keccak::spec_sha3_512(d.push(3u8));
    let rho = g.subrange(0, 32);
    let sigma = g.subrange(32, 64);
    if !spec_matrix_ok(rho, mb) {
        None
    } else {
        Some(
            (
                spec_byte_encode(12, spec_t_hat(rho, sigma, 0, mb)) + spec_byte_encode(
                    12,
                    spec_t_hat(rho, sigma, 1, mb),
                ) + spec_byte_encode(12, spec_t_hat(rho, sigma, 2, mb)) + rho,
                spec_byte_encode(12, spec_noise_ntt(sigma, 0)) + spec_byte_encode(
                    12,
                    spec_noise_ntt(sigma, 1),
                ) + spec_byte_encode(12, spec_noise_ntt(sigma, 2)),
            ),
        )
    }
}

/// `u[i] = NTT^-1(A_hat^T o y_hat)[i] + e1[i]`.
#[verifier::opaque]
pub open spec fn spec_u_poly(rho: Seq<u8>, r: Seq<u8>, i: int, mb: nat) -> Seq<u16> {
    spec_poly_add(
        spec_inv_ntt(
            spec_row_dot(
                rho,
                true,
                i,
                mb,
                spec_noise_ntt(r, 0),
                spec_noise_ntt(r, 1),
                spec_noise_ntt(r, 2),
            ),
        ),
        spec_prf_cbd(r, 3 + i),
    )
}

/// `v = NTT^-1(t_hat^T o y_hat) + e2 + mu`.
#[verifier::opaque]
pub open spec fn spec_v_poly(ek: Seq<u8>, m: Seq<u8>, r: Seq<u8>) -> Seq<u16> {
    let t0 = spec_byte_decode(12, 3329, ek.subrange(0, 384));
    let t1 = spec_byte_decode(12, 3329, ek.subrange(384, 768));
    let t2 = spec_byte_decode(12, 3329, ek.subrange(768, 1152));
    let mu = spec_poly_decompress(2, spec_byte_decode(1, 2, m));
    spec_poly_add(
        spec_poly_add(
            spec_inv_ntt(
                spec_dot3(
                    t0,
                    t1,
                    t2,
                    spec_noise_ntt(r, 0),
                    spec_noise_ntt(r, 1),
                    spec_noise_ntt(r, 2),
                ),
            ),
            spec_prf_cbd(r, 6),
        ),
        mu,
    )
}

/// FIPS 203 Algorithm 14 `K-PKE.Encrypt(ek, m, r)`; `None` if `SampleNTT` hits the cap.
pub open spec fn spec_k_pke_encrypt(ek: Seq<u8>, m: Seq<u8>, r: Seq<u8>, mb: nat) -> Option<
    Seq<u8>,
> {
    let rho = ek.subrange(1152, 1184);
    if !spec_matrix_ok(rho, mb) {
        None
    } else {
        Some(
            spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho, r, 0, mb)))
                + spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho, r, 1, mb)))
                + spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho, r, 2, mb)))
                + spec_byte_encode(4, spec_poly_compress(16, spec_v_poly(ek, m, r))),
        )
    }
}

/// `Decompress_10(ByteDecode_10(c1[i]))`.
pub open spec fn spec_u_prime(c: Seq<u8>, i: int) -> Seq<u16> {
    spec_poly_decompress(1024, spec_byte_decode(10, 1024, c.subrange(320 * i, 320 * i + 320)))
}

/// FIPS 203 Algorithm 15 `K-PKE.Decrypt(dk, c)`.
pub open spec fn spec_k_pke_decrypt(dkp: Seq<u8>, c: Seq<u8>) -> Seq<u8> {
    let s0 = spec_byte_decode(12, 3329, dkp.subrange(0, 384));
    let s1 = spec_byte_decode(12, 3329, dkp.subrange(384, 768));
    let s2 = spec_byte_decode(12, 3329, dkp.subrange(768, 1152));
    let vp = spec_poly_decompress(16, spec_byte_decode(4, 16, c.subrange(960, 1088)));
    let w = spec_poly_sub(
        vp,
        spec_inv_ntt(
            spec_dot3(
                s0,
                s1,
                s2,
                spec_ntt(spec_u_prime(c, 0)),
                spec_ntt(spec_u_prime(c, 1)),
                spec_ntt(spec_u_prime(c, 2)),
            ),
        ),
    );
    spec_byte_encode(1, spec_poly_compress(2, w))
}

// ---------------------------------------------------------------------------
// Scratch
// ---------------------------------------------------------------------------

/// Working storage for the three K-PKE algorithms (no `Clone`/`Copy`).
pub struct PkeScratch {
    /// `s_hat` (KeyGen, Decrypt) or `y_hat` (Encrypt).
    pub vec: [Poly; 3],
    pub acc: Poly,
    pub tmp: Poly,
    /// `seed || N` for `PRF_2`.
    pub prf_in: [u8; 33],
    pub prf_out: [u8; 128],
    pub hs: SamplerScratch,
}

impl PkeScratch {
    pub open spec fn is_zero(&self) -> bool {
        &&& forall|i: int, k: int| 0 <= i < 3 && 0 <= k < 256 ==> self.vec@[i]@[k] == 0u16
        &&& forall|k: int| 0 <= k < 256 ==> self.acc@[k] == 0u16
        &&& forall|k: int| 0 <= k < 256 ==> self.tmp@[k] == 0u16
        &&& forall|k: int| 0 <= k < 33 ==> self.prf_in@[k] == 0u8
        &&& forall|k: int| 0 <= k < 128 ==> self.prf_out@[k] == 0u8
        &&& self.hs.is_zero()
    }

    pub open spec fn ready(&self) -> bool {
        self.is_zero() && self.hs.rates_ok()
    }

    pub fn new() -> (s: PkeScratch)
        ensures
            s.ready(),
    {
        let s = PkeScratch {
            vec: [[0u16; 256]; 3],
            acc: [0u16; 256],
            tmp: [0u16; 256],
            prf_in: [0u8; 33],
            prf_out: [0u8; 128],
            hs: SamplerScratch::new(),
        };
        s
    }

    /// Scrub everything.
    #[inline(never)]
    pub fn zeroize(&mut self)
        requires
            old(self).hs.rates_ok(),
        ensures
            final(self).ready(),
    {
        let mut i: usize = 0;
        while i < 3
            invariant
                0 <= i <= 3,
                forall|j: int, k: int| 0 <= j < i && 0 <= k < 256 ==> self.vec@[j]@[k] == 0u16,
            decreases 3 - i,
        {
            zeroize_poly(&mut self.vec[i]);
            i += 1;
        }
        zeroize_poly(&mut self.acc);
        zeroize_poly(&mut self.tmp);
        zeroize_slice(&mut self.prf_in);
        zeroize_slice(&mut self.prf_out);
        self.hs.zeroize();
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// `dst[doff + k] = src[soff + k]` for `k < n`.
#[inline]
pub fn copy_into(dst: &mut [u8], doff: usize, src: &[u8], soff: usize, n: usize)
    requires
        doff + n <= old(dst)@.len(),
        soff + n <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| doff <= k < doff + n ==> #[trigger] final(dst)@[k] == src@[soff + (k - doff)],
        forall|k: int| 0 <= k < final(dst)@.len() && (k < doff || k >= doff + n) ==> final(dst)@[k] == old(dst)@[k],
{
    let _dl: usize = dst.len();
    let _sl: usize = src.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            doff + n <= old(dst)@.len(),
            soff + n <= src@.len(),
            _dl == dst@.len(),
            _sl == src@.len(),
            dst@.len() == old(dst)@.len(),
            forall|k: int| doff <= k < doff + i ==> #[trigger] dst@[k] == src@[soff + (k - doff)],
            forall|k: int| 0 <= k < dst@.len() && (k < doff || k >= doff + i) ==> dst@[k] == old(dst)@[k],
        decreases n - i,
    {
        dst[doff + i] = src[soff + i];
        i += 1;
    }
}

/// `dst <- NTT?(SamplePolyCBD_2(PRF_2(seed, n)))` where `prf_in[0..32] == seed`.
#[inline(never)]
fn noise_poly(
    prf_in: &mut [u8; 33],
    prf_out: &mut [u8; 128],
    hs: &mut SamplerScratch,
    dst: &mut Poly,
    n: u8,
    do_ntt: bool,
    Ghost(seed): Ghost<Seq<u8>>,
)
    requires
        old(hs).ready(),
        seed.len() == 32,
        old(prf_in)@.subrange(0, 32) == seed,
    ensures
        final(hs).ready(),
        final(prf_in)@.subrange(0, 32) == seed,
        final(dst)@ == (if do_ntt {
            spec_noise_ntt(seed, n as int)
        } else {
            spec_prf_cbd(seed, n as int)
        }),
        spec_poly_canon(final(dst)@),
{
    prf_in[32] = n;
    proof {
        assert(prf_in@ =~= seed.push(n));
        assert(prf_in@.subrange(0, 32) =~= seed);
    }
    prf2(prf_in, prf_out, hs);
    sample_poly_cbd2(prf_out, dst);
    if do_ntt {
        ntt(dst);
    }
}

/// `acc <- sum_j Entry_j o vec[j]` for one row of `A_hat` (or `A_hat^T` when `tr`).
#[inline(never)]
fn dot_row(ps: &mut PkeScratch, rho: &[u8], i: u8, tr: bool, mb: usize) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        rho@.len() == 32,
        1 <= mb <= 64,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
    ensures
        final(ps).hs.ready(),
        final(ps).vec@ == old(ps).vec@,
        final(ps).prf_in == old(ps).prf_in,
        ok == spec_row_ok(rho@, tr, i as int, mb as nat),
        ok ==> (final(ps).acc@ == spec_row_dot(
            rho@,
            tr,
            i as int,
            mb as nat,
            old(ps).vec@[0]@,
            old(ps).vec@[1]@,
            old(ps).vec@[2]@,
        ) && spec_poly_canon(final(ps).acc@)),
{
    zeroize_poly(&mut ps.acc);
    proof {
        reveal(spec_row_dot);
        reveal(spec_dot3);
        assert(spec_poly_canon(ps.acc@));
    }
    let a0: u8 = if tr { i } else { 0 };
    let b0: u8 = if tr { 0 } else { i };
    let ok0 = sample_ntt_capped(&mut ps.tmp, rho, a0, b0, &mut ps.hs, mb);
    if !ok0 {
        return false;
    }
    let ghost e0 = ps.tmp@;
    proof {
    }
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[0]);
    let a1: u8 = if tr { i } else { 1 };
    let b1: u8 = if tr { 1 } else { i };
    let ok1 = sample_ntt_capped(&mut ps.tmp, rho, a1, b1, &mut ps.hs, mb);
    if !ok1 {
        return false;
    }
    let ghost e1 = ps.tmp@;
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[1]);
    let a2: u8 = if tr { i } else { 2 };
    let b2: u8 = if tr { 2 } else { i };
    let ok2 = sample_ntt_capped(&mut ps.tmp, rho, a2, b2, &mut ps.hs, mb);
    if !ok2 {
        return false;
    }
    let ghost e2 = ps.tmp@;
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[2]);
    proof {
        assert(e0 == spec_row_entry_poly(rho@, tr, i as int, 0, mb as nat));
        assert(e1 == spec_row_entry_poly(rho@, tr, i as int, 1, mb as nat));
        assert(e2 == spec_row_entry_poly(rho@, tr, i as int, 2, mb as nat));
    }
    true
}

proof fn lemma_zero_is_spec(p: Seq<u16>)
    requires
        p.len() == 256,
        forall|k: int| 0 <= k < 256 ==> p[k] == 0u16,
    ensures
        p == spec_zero_poly(),
        spec_poly_canon(p),
{
    assert(p =~= spec_zero_poly());
}

proof fn lemma_concat3(e: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        e.len() == a.len() + b.len() + c.len(),
        e.subrange(0, a.len() as int) == a,
        e.subrange(a.len() as int, (a.len() + b.len()) as int) == b,
        e.subrange((a.len() + b.len()) as int, e.len() as int) == c,
    ensures
        e == a + b + c,
{
    assert(e =~= a + b + c);
}

proof fn lemma_concat4(e: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        e.len() == a.len() + b.len() + c.len() + d.len(),
        e.subrange(0, a.len() as int) == a,
        e.subrange(a.len() as int, (a.len() + b.len()) as int) == b,
        e.subrange((a.len() + b.len()) as int, (a.len() + b.len() + c.len()) as int) == c,
        e.subrange((a.len() + b.len() + c.len()) as int, e.len() as int) == d,
    ensures
        e == a + b + c + d,
{
    assert(e =~= a + b + c + d);
}

/// `A_hat` is fully sampled iff all three (possibly transposed) rows are.
proof fn lemma_matrix_ok_rows(rho: Seq<u8>, mb: nat, tr: bool)
    ensures
        spec_matrix_ok(rho, mb) == (spec_row_ok(rho, tr, 0, mb) && spec_row_ok(rho, tr, 1, mb)
            && spec_row_ok(rho, tr, 2, mb)),
{
    if spec_row_ok(rho, tr, 0, mb) && spec_row_ok(rho, tr, 1, mb) && spec_row_ok(rho, tr, 2, mb) {
        assert forall|a: int, b: int| 0 <= a < 3 && 0 <= b < 3 implies spec_entry(
            rho,
            a,
            b,
            mb,
        ) is Some by {
            if tr {
                if a == 0 {
                    if b == 0 {} else if b == 1 {} else {}
                } else if a == 1 {
                    if b == 0 {} else if b == 1 {} else {}
                } else {
                    if b == 0 {} else if b == 1 {} else {}
                }
            } else {
                if b == 0 {
                    if a == 0 {} else if a == 1 {} else {}
                } else if b == 1 {
                    if a == 0 {} else if a == 1 {} else {}
                } else {
                    if a == 0 {} else if a == 1 {} else {}
                }
            }
        }
    }
    if spec_matrix_ok(rho, mb) {
        assert(spec_entry(rho, 0, 0, mb) is Some);
        assert(spec_entry(rho, 0, 1, mb) is Some);
        assert(spec_entry(rho, 0, 2, mb) is Some);
        assert(spec_entry(rho, 1, 0, mb) is Some);
        assert(spec_entry(rho, 1, 1, mb) is Some);
        assert(spec_entry(rho, 1, 2, mb) is Some);
        assert(spec_entry(rho, 2, 0, mb) is Some);
        assert(spec_entry(rho, 2, 1, mb) is Some);
        assert(spec_entry(rho, 2, 2, mb) is Some);
    }
}

// ---------------------------------------------------------------------------
// Algorithm 13: K-PKE.KeyGen
// ---------------------------------------------------------------------------

/// One row of `K-PKE.KeyGen`: `t_hat[i] = (A_hat o s_hat)[i] + e_hat[i]`, encoded to `ek[384*i..]`.
#[inline(never)]
fn keygen_row(
    ps: &mut PkeScratch,
    rho: &[u8; 32],
    ek: &mut [u8; 1184],
    i: usize,
    mb: usize,
    Ghost(sigma): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        sigma.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == sigma,
        i < 3,
        1 <= mb <= 64,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
        old(ps).vec@[0]@ == spec_noise_ntt(sigma, 0),
        old(ps).vec@[1]@ == spec_noise_ntt(sigma, 1),
        old(ps).vec@[2]@ == spec_noise_ntt(sigma, 2),
    ensures
        final(ps).hs.ready(),
        final(ps).vec@ == old(ps).vec@,
        final(ps).prf_in@.subrange(0, 32) == sigma,
        ok == spec_row_ok(rho@, false, i as int, mb as nat),
        ok ==> final(ek)@.subrange(384 * i as int, 384 * i as int + 384) == spec_byte_encode(
            12,
            spec_t_hat(rho@, sigma, i as int, mb as nat),
        ),
        forall|m: int|
            0 <= m < 1184 && (m < 384 * i as int || m >= 384 * i as int + 384) ==> final(ek)@[m]
                == old(ek)@[m],
{
    let ok = dot_row(ps, rho, i as u8, false, mb);
    if !ok {
        return false;
    }
    noise_poly(
        &mut ps.prf_in,
        &mut ps.prf_out,
        &mut ps.hs,
        &mut ps.tmp,
        3 + (i as u8),
        true,
        Ghost(sigma),
    );
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        reveal(spec_t_hat);
    }
    let off: usize = 384 * i;
    byte_encode_12(&ps.acc, ek, off);
    true
}

/// Single explicit Phase-2 declassification boundary for `rho = G(d || 3)[0..32]` in ML-KEM
/// key generation (`PHASE2-RELEASE(rho)`): copies `src[0..32]` into `dst[0..32]` so M1 harnesses
/// can hook this call site to transition ONLY those 32 bytes from `Secret` to `Public`.
#[inline(never)]
pub(crate) fn phase2_release_rho(dst: &mut [u8; 32], src: &[u8; 64])
    ensures
        final(dst)@ == src@.subrange(0, 32),
{
    copy_into(dst, 0, src, 0, 32);
    crate::aead::ct_release_slice(dst);
    // CT: prevent secret-dependent branch or compiler folding.
    let _ = crate::aead::ct_barrier_u64(0);
}

proof fn lemma_row_dot_3(
    rho: Seq<u8>,
    tr: bool,
    i: int,
    mb: nat,
    e0: Seq<u16>,
    e1: Seq<u16>,
    e2: Seq<u16>,
    v0: Seq<u16>,
    v1: Seq<u16>,
    v2: Seq<u16>,
    z: Seq<u16>,
)
    requires
        spec_row_ok(rho, tr, i, mb),
        e0 == spec_row_entry_poly(rho, tr, i, 0, mb),
        e1 == spec_row_entry_poly(rho, tr, i, 1, mb),
        e2 == spec_row_entry_poly(rho, tr, i, 2, mb),
        z == spec_zero_poly(),
    ensures
        spec_poly_add(
            spec_poly_add(
                spec_poly_add(z, spec_multiply_ntts(e0, v0)),
                spec_multiply_ntts(e1, v1),
            ),
            spec_multiply_ntts(e2, v2),
        ) == spec_row_dot(rho, tr, i, mb, v0, v1, v2),
{
    assert(spec_poly_add(
        spec_poly_add(
            spec_poly_add(z, spec_multiply_ntts(e0, v0)),
            spec_multiply_ntts(e1, v1),
        ),
        spec_multiply_ntts(e2, v2),
    ) == spec_row_dot(rho, tr, i, mb, v0, v1, v2)) by {
        reveal(spec_row_dot);
        reveal(spec_dot3);
    }
}

proof fn lemma_t_hat_from_row(
    rho: Seq<u8>,
    sigma: Seq<u8>,
    i: int,
    mb: nat,
    dot: Seq<u16>,
    err: Seq<u16>,
)
    requires
        spec_row_ok(rho, false, i, mb),
        dot == spec_row_dot(rho, false, i, mb, spec_noise_ntt(sigma, 0), spec_noise_ntt(sigma, 1), spec_noise_ntt(sigma, 2)),
        err == spec_noise_ntt(sigma, 3 + i),
    ensures
        spec_poly_add(dot, err) == spec_t_hat(rho, sigma, i, mb),
{
    assert(spec_poly_add(dot, err) == spec_t_hat(rho, sigma, i, mb)) by {
        reveal(spec_t_hat);
    }
}

proof fn lemma_u_poly_from_row(
    rho: Seq<u8>,
    rseed: Seq<u8>,
    i: int,
    mb: nat,
    dot: Seq<u16>,
    err: Seq<u16>,
)
    requires
        spec_row_ok(rho, true, i, mb),
        dot == spec_row_dot(rho, true, i, mb, spec_noise_ntt(rseed, 0), spec_noise_ntt(rseed, 1), spec_noise_ntt(rseed, 2)),
        err == spec_prf_cbd(rseed, 3 + i),
    ensures
        spec_poly_add(spec_inv_ntt(dot), err) == spec_u_poly(rho, rseed, i, mb),
{
    assert(spec_poly_add(spec_inv_ntt(dot), err) == spec_u_poly(rho, rseed, i, mb)) by {
        reveal(spec_u_poly);
    }
}

/// Generate all 3 rows of `K-PKE.KeyGen` using 4-way parallel `SHAKE128` matrix `A_hat` sampling.
#[inline(never)]
fn keygen_rows_x4(
    ps: &mut PkeScratch,
    rho: &[u8; 32],
    ek: &mut [u8; 1184],
    mb: usize,
    Ghost(sigma): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        sigma.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == sigma,
        1 <= mb <= 64,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
        old(ps).vec@[0]@ == spec_noise_ntt(sigma, 0),
        old(ps).vec@[1]@ == spec_noise_ntt(sigma, 1),
        old(ps).vec@[2]@ == spec_noise_ntt(sigma, 2),
    ensures
        final(ps).ready(),
        ok == spec_matrix_ok(rho@, mb as nat),
        ok ==> (
            final(ek)@.subrange(0, 384) == spec_byte_encode(12, spec_t_hat(rho@, sigma, 0, mb as nat))
            && final(ek)@.subrange(384, 768) == spec_byte_encode(12, spec_t_hat(rho@, sigma, 1, mb as nat))
            && final(ek)@.subrange(768, 1152) == spec_byte_encode(12, spec_t_hat(rho@, sigma, 2, mb as nat))
        ),
{
    let ghost rho_s = rho@;
    let ghost v0 = ps.vec@[0]@;
    let ghost v1 = ps.vec@[1]@;
    let ghost v2 = ps.vec@[2]@;
    let mut batch: [Poly; 4] = [[0u16; 256]; 4];
    let mut row_acc: Poly = [0u16; 256];

    // Batch 1: (0,0), (1,0), (2,0), (0,1)
    let b0_1: [u8; 4] = [0, 1, 2, 0];
    let b1_1: [u8; 4] = [0, 0, 0, 1];
    let ok1 = sample_ntt_x4_capped(&mut batch, rho, &b0_1, &b1_1, mb);
    if !ok1 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, false);
        }
        ps.zeroize();
        return false;
    }
    let ghost b1_e0 = batch@[0]@;
    let ghost b1_e1 = batch@[1]@;
    let ghost b1_e2 = batch@[2]@;
    let ghost b1_e3 = batch@[3]@;
    proof {
        assert(b1_e0 == spec_row_entry_poly(rho_s, false, 0, 0, mb as nat));
        assert(b1_e1 == spec_row_entry_poly(rho_s, false, 0, 1, mb as nat));
        assert(b1_e2 == spec_row_entry_poly(rho_s, false, 0, 2, mb as nat));
        assert(b1_e3 == spec_row_entry_poly(rho_s, false, 1, 0, mb as nat));
    }

    // Row 0
    zeroize_poly(&mut ps.acc);
    let ghost z0 = ps.acc@;
    multiply_ntts_acc(&mut ps.acc, &batch[0], &ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &batch[1], &ps.vec[1]);
    multiply_ntts_acc(&mut ps.acc, &batch[2], &ps.vec[2]);
    let ghost dot0 = ps.acc@;
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 3, true, Ghost(sigma));
    let ghost err0 = ps.tmp@;
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        lemma_zero_is_spec(z0);
        lemma_row_dot_3(rho_s, false, 0, mb as nat, b1_e0, b1_e1, b1_e2, v0, v1, v2, z0);
        lemma_t_hat_from_row(rho_s, sigma, 0, mb as nat, dot0, err0);
    }
    byte_encode_12(&ps.acc, ek, 0);
    let ghost e0 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 0, mb as nat));
    proof {
        assert(ek@.subrange(0, 384) == e0);
    }

    // Start Row 1 with (0,1)
    zeroize_poly(&mut row_acc);
    let ghost z1 = row_acc@;
    multiply_ntts_acc(&mut row_acc, &batch[3], &ps.vec[0]);

    // Batch 2: (1,1), (2,1), (0,2), (1,2)
    let b0_2: [u8; 4] = [1, 2, 0, 1];
    let b1_2: [u8; 4] = [1, 1, 2, 2];
    let ok2 = sample_ntt_x4_capped(&mut batch, rho, &b0_2, &b1_2, mb);
    if !ok2 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, false);
        }
        zeroize_poly(&mut row_acc);
        ps.zeroize();
        return false;
    }
    let ghost b2_e0 = batch@[0]@;
    let ghost b2_e1 = batch@[1]@;
    let ghost b2_e2 = batch@[2]@;
    let ghost b2_e3 = batch@[3]@;
    proof {
        assert(b2_e0 == spec_row_entry_poly(rho_s, false, 1, 1, mb as nat));
        assert(b2_e1 == spec_row_entry_poly(rho_s, false, 1, 2, mb as nat));
        assert(b2_e2 == spec_row_entry_poly(rho_s, false, 2, 0, mb as nat));
        assert(b2_e3 == spec_row_entry_poly(rho_s, false, 2, 1, mb as nat));
    }

    // Finish Row 1
    multiply_ntts_acc(&mut row_acc, &batch[0], &ps.vec[1]);
    multiply_ntts_acc(&mut row_acc, &batch[1], &ps.vec[2]);
    let ghost dot1 = row_acc@;
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 4, true, Ghost(sigma));
    let ghost err1 = ps.tmp@;
    poly_add(&mut row_acc, &ps.tmp);
    proof {
        lemma_zero_is_spec(z1);
        lemma_row_dot_3(rho_s, false, 1, mb as nat, b1_e3, b2_e0, b2_e1, v0, v1, v2, z1);
        lemma_t_hat_from_row(rho_s, sigma, 1, mb as nat, dot1, err1);
    }
    byte_encode_12(&row_acc, ek, 384);
    let ghost e1 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 1, mb as nat));
    proof {
        assert(ek@.subrange(0, 384) =~= e0);
        assert(ek@.subrange(384, 768) == e1);
    }

    // Start Row 2 with (0,2), (1,2)
    zeroize_poly(&mut ps.acc);
    let ghost z2 = ps.acc@;
    multiply_ntts_acc(&mut ps.acc, &batch[2], &ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &batch[3], &ps.vec[1]);

    // Entry 9: (2,2)
    let ok3 = sample_ntt_capped(&mut ps.tmp, rho, 2, 2, &mut ps.hs, mb);
    if !ok3 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, false);
        }
        zeroize_poly(&mut row_acc);
        zeroize_poly(&mut batch[0]);
        zeroize_poly(&mut batch[1]);
        zeroize_poly(&mut batch[2]);
        zeroize_poly(&mut batch[3]);
        ps.zeroize();
        return false;
    }
    let ghost e22 = ps.tmp@;
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[2]);
    let ghost dot2 = ps.acc@;
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 5, true, Ghost(sigma));
    let ghost err2 = ps.tmp@;
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        lemma_matrix_ok_rows(rho_s, mb as nat, false);
        assert(e22 == spec_row_entry_poly(rho_s, false, 2, 2, mb as nat));
        lemma_zero_is_spec(z2);
        lemma_row_dot_3(rho_s, false, 2, mb as nat, b2_e2, b2_e3, e22, v0, v1, v2, z2);
        lemma_t_hat_from_row(rho_s, sigma, 2, mb as nat, dot2, err2);
    }
    byte_encode_12(&ps.acc, ek, 768);
    proof {
        assert(ek@.subrange(0, 384) =~= e0);
        assert(ek@.subrange(384, 768) =~= e1);
        assert(ek@.subrange(768, 1152) == spec_byte_encode(12, spec_t_hat(rho_s, sigma, 2, mb as nat)));
        assert(spec_matrix_ok(rho_s, mb as nat));
    }
    zeroize_poly(&mut row_acc);
    zeroize_poly(&mut batch[0]);
    zeroize_poly(&mut batch[1]);
    zeroize_poly(&mut batch[2]);
    zeroize_poly(&mut batch[3]);
    ps.zeroize();
    true
}

/// Generate all 3 `u[i]` rows of `K-PKE.Encrypt` using 4-way parallel `SHAKE128` matrix `A_hat^T` sampling.
#[inline(never)]
fn encrypt_u_rows_x4(
    ps: &mut PkeScratch,
    rho: &[u8; 32],
    ct: &mut [u8],
    mb: usize,
    Ghost(rseed): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        rseed.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == rseed,
        1 <= mb <= 64,
        old(ct)@.len() == 1088,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
        old(ps).vec@[0]@ == spec_noise_ntt(rseed, 0),
        old(ps).vec@[1]@ == spec_noise_ntt(rseed, 1),
        old(ps).vec@[2]@ == spec_noise_ntt(rseed, 2),
    ensures
        final(ps).hs.ready(),
        final(ps).vec@ == old(ps).vec@,
        final(ps).prf_in@.subrange(0, 32) == rseed,
        final(ct)@.len() == 1088,
        ok == spec_matrix_ok(rho@, mb as nat),
        ok ==> (
            final(ct)@.subrange(0, 320) == spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho@, rseed, 0, mb as nat)))
            && final(ct)@.subrange(320, 640) == spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho@, rseed, 1, mb as nat)))
            && final(ct)@.subrange(640, 960) == spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho@, rseed, 2, mb as nat)))
        ),
{
    let ghost rho_s = rho@;
    let ghost v0 = ps.vec@[0]@;
    let ghost v1 = ps.vec@[1]@;
    let ghost v2 = ps.vec@[2]@;
    let mut batch: [Poly; 4] = [[0u16; 256]; 4];
    let mut row_acc: Poly = [0u16; 256];

    // Batch 1 (tr = true): (0,0), (0,1), (0,2), (1,0)
    let b0_1: [u8; 4] = [0, 0, 0, 1];
    let b1_1: [u8; 4] = [0, 1, 2, 0];
    let ok1 = sample_ntt_x4_capped(&mut batch, rho, &b0_1, &b1_1, mb);
    if !ok1 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, true);
        }
        return false;
    }
    let ghost b1_e0 = batch@[0]@;
    let ghost b1_e1 = batch@[1]@;
    let ghost b1_e2 = batch@[2]@;
    let ghost b1_e3 = batch@[3]@;
    proof {
        assert(b1_e0 == spec_row_entry_poly(rho_s, true, 0, 0, mb as nat));
        assert(b1_e1 == spec_row_entry_poly(rho_s, true, 0, 1, mb as nat));
        assert(b1_e2 == spec_row_entry_poly(rho_s, true, 0, 2, mb as nat));
        assert(b1_e3 == spec_row_entry_poly(rho_s, true, 1, 0, mb as nat));
    }

    // Row 0
    zeroize_poly(&mut ps.acc);
    let ghost z0 = ps.acc@;
    multiply_ntts_acc(&mut ps.acc, &batch[0], &ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &batch[1], &ps.vec[1]);
    multiply_ntts_acc(&mut ps.acc, &batch[2], &ps.vec[2]);
    let ghost dot0 = ps.acc@;
    inv_ntt(&mut ps.acc);
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 3, false, Ghost(rseed));
    let ghost err0 = ps.tmp@;
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        lemma_zero_is_spec(z0);
        lemma_row_dot_3(rho_s, true, 0, mb as nat, b1_e0, b1_e1, b1_e2, v0, v1, v2, z0);
        lemma_u_poly_from_row(rho_s, rseed, 0, mb as nat, dot0, err0);
    }
    poly_compress_10(&mut ps.acc);
    byte_encode_10(&ps.acc, ct, 0);
    let ghost c0 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 0, mb as nat)));
    proof {
        assert(ct@.subrange(0, 320) == c0);
    }

    // Start Row 1
    zeroize_poly(&mut row_acc);
    let ghost z1 = row_acc@;
    multiply_ntts_acc(&mut row_acc, &batch[3], &ps.vec[0]);

    // Batch 2 (tr = true): (1,1), (1,2), (2,0), (2,1)
    let b0_2: [u8; 4] = [1, 1, 2, 2];
    let b1_2: [u8; 4] = [1, 2, 0, 1];
    let ok2 = sample_ntt_x4_capped(&mut batch, rho, &b0_2, &b1_2, mb);
    if !ok2 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, true);
        }
        zeroize_poly(&mut row_acc);
        return false;
    }
    let ghost b2_e0 = batch@[0]@;
    let ghost b2_e1 = batch@[1]@;
    let ghost b2_e2 = batch@[2]@;
    let ghost b2_e3 = batch@[3]@;
    proof {
        assert(b2_e0 == spec_row_entry_poly(rho_s, true, 1, 1, mb as nat));
        assert(b2_e1 == spec_row_entry_poly(rho_s, true, 1, 2, mb as nat));
        assert(b2_e2 == spec_row_entry_poly(rho_s, true, 2, 0, mb as nat));
        assert(b2_e3 == spec_row_entry_poly(rho_s, true, 2, 1, mb as nat));
    }

    // Finish Row 1
    multiply_ntts_acc(&mut row_acc, &batch[0], &ps.vec[1]);
    multiply_ntts_acc(&mut row_acc, &batch[1], &ps.vec[2]);
    let ghost dot1 = row_acc@;
    inv_ntt(&mut row_acc);
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 4, false, Ghost(rseed));
    let ghost err1 = ps.tmp@;
    poly_add(&mut row_acc, &ps.tmp);
    proof {
        lemma_zero_is_spec(z1);
        lemma_row_dot_3(rho_s, true, 1, mb as nat, b1_e3, b2_e0, b2_e1, v0, v1, v2, z1);
        lemma_u_poly_from_row(rho_s, rseed, 1, mb as nat, dot1, err1);
    }
    poly_compress_10(&mut row_acc);
    byte_encode_10(&row_acc, ct, 320);
    let ghost c1 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 1, mb as nat)));
    proof {
        assert(ct@.subrange(0, 320) =~= c0);
        assert(ct@.subrange(320, 640) == c1);
    }

    // Start Row 2
    zeroize_poly(&mut ps.acc);
    let ghost z2 = ps.acc@;
    multiply_ntts_acc(&mut ps.acc, &batch[2], &ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &batch[3], &ps.vec[1]);

    // Entry 9: (2,2)
    let ok3 = sample_ntt_capped(&mut ps.tmp, rho, 2, 2, &mut ps.hs, mb);
    if !ok3 {
        proof {
            lemma_matrix_ok_rows(rho_s, mb as nat, true);
        }
        zeroize_poly(&mut row_acc);
        zeroize_poly(&mut batch[0]);
        zeroize_poly(&mut batch[1]);
        zeroize_poly(&mut batch[2]);
        zeroize_poly(&mut batch[3]);
        return false;
    }
    let ghost e22 = ps.tmp@;
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[2]);
    let ghost dot2 = ps.acc@;
    inv_ntt(&mut ps.acc);
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 5, false, Ghost(rseed));
    let ghost err2 = ps.tmp@;
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        lemma_matrix_ok_rows(rho_s, mb as nat, true);
        assert(e22 == spec_row_entry_poly(rho_s, true, 2, 2, mb as nat));
        lemma_zero_is_spec(z2);
        lemma_row_dot_3(rho_s, true, 2, mb as nat, b2_e2, b2_e3, e22, v0, v1, v2, z2);
        lemma_u_poly_from_row(rho_s, rseed, 2, mb as nat, dot2, err2);
    }
    poly_compress_10(&mut ps.acc);
    byte_encode_10(&ps.acc, ct, 640);
    proof {
        assert(ct@.subrange(0, 320) =~= c0);
        assert(ct@.subrange(320, 640) =~= c1);
        assert(ct@.subrange(640, 960) == spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 2, mb as nat))));
        assert(spec_matrix_ok(rho_s, mb as nat));
    }
    zeroize_poly(&mut row_acc);
    zeroize_poly(&mut batch[0]);
    zeroize_poly(&mut batch[1]);
    zeroize_poly(&mut batch[2]);
    zeroize_poly(&mut batch[3]);
    true
}

/// Post-`PHASE2-RELEASE(rho)` body of `K-PKE.KeyGen`: `ps.prf_in[0..32]` holds secret `sigma`,
/// while `rho` is public. Zeroizes `ps` (and `ek`, `dk` on failure) before returning.
#[verifier::rlimit(100)]
#[inline(never)]
pub(crate) fn k_pke_keygen_after_rho(
    rho: &[u8; 32],
    ek: &mut [u8; 1184],
    dk: &mut [u8; 2400],
    ps: &mut PkeScratch,
    mb: usize,
    Ghost(sigma): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        forall|i: int, k: int| 0 <= i < 3 && 0 <= k < 256 ==> old(ps).vec@[i]@[k] == 0u16,
        forall|k: int| 0 <= k < 256 ==> old(ps).acc@[k] == 0u16 && old(ps).tmp@[k] == 0u16,
        forall|k: int| 0 <= k < 128 ==> old(ps).prf_out@[k] == 0u8,
        sigma.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == sigma,
        1 <= mb <= 64,
    ensures
        final(ps).ready(),
        ok == spec_matrix_ok(rho@, mb as nat),
        ok ==> (final(ek)@ == spec_byte_encode(12, spec_t_hat(rho@, sigma, 0, mb as nat))
            .add(spec_byte_encode(12, spec_t_hat(rho@, sigma, 1, mb as nat)))
            .add(spec_byte_encode(12, spec_t_hat(rho@, sigma, 2, mb as nat)))
            .add(rho@)
            && final(dk)@.subrange(0, 1152) == spec_byte_encode(12, spec_noise_ntt(sigma, 0))
                .add(spec_byte_encode(12, spec_noise_ntt(sigma, 1)))
                .add(spec_byte_encode(12, spec_noise_ntt(sigma, 2)))),
        !ok ==> (spec_all_zero(final(ek)@) && spec_all_zero(final(dk)@)),
{
    let ghost rho_s = rho@;
    proof {
        lemma_matrix_ok_rows(rho_s, mb as nat, false);
    }
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[0], 0, true, Ghost(sigma));
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[1], 1, true, Ghost(sigma));
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[2], 2, true, Ghost(sigma));
    let ghost s0 = ps.vec@[0]@;
    let ghost s1 = ps.vec@[1]@;
    let ghost s2 = ps.vec@[2]@;
    proof {
        assert(s0 == spec_noise_ntt(sigma, 0));
        assert(s1 == spec_noise_ntt(sigma, 1));
        assert(s2 == spec_noise_ntt(sigma, 2));
    }

    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        let ghost d0 = spec_byte_encode(12, s0);
        let ghost d1 = spec_byte_encode(12, s1);
        let ghost d2 = spec_byte_encode(12, s2);
        byte_encode_12(&ps.vec[0], dk, 0);
        byte_encode_12(&ps.vec[1], dk, 384);
        byte_encode_12(&ps.vec[2], dk, 768);
        let ok = keygen_rows_x4(ps, rho, ek, mb, Ghost(sigma));
        if !ok {
            zeroize_slice(ek);
            zeroize_slice(dk);
            return false;
        }
        copy_into(ek, 1152, rho, 0, 32);
        proof {
            let e0 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 0, mb as nat));
            let e1 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 1, mb as nat));
            let e2 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 2, mb as nat));
            assert(ek@.subrange(0, 384) =~= e0);
            assert(ek@.subrange(384, 768) =~= e1);
            assert(ek@.subrange(768, 1152) =~= e2);
            assert(ek@.subrange(1152, 1184) =~= rho_s);
            assert(dk@.subrange(0, 1152).subrange(0, 384) =~= d0);
            assert(dk@.subrange(0, 1152).subrange(384, 768) =~= d1);
            assert(dk@.subrange(0, 1152).subrange(768, 1152) =~= d2);
            lemma_concat4(ek@, e0, e1, e2, rho_s);
            lemma_concat3(dk@.subrange(0, 1152), d0, d1, d2);
        }
        return true;
    }

    if !keygen_row(ps, rho, ek, 0, mb, Ghost(sigma)) {
        zeroize_slice(ek);
        zeroize_slice(dk);
        ps.zeroize();
        return false;
    }
    let ghost e0 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 0, mb as nat));
    proof {
        assert(ek@.subrange(0, 384) == e0);
    }
    if !keygen_row(ps, rho, ek, 1, mb, Ghost(sigma)) {
        zeroize_slice(ek);
        zeroize_slice(dk);
        ps.zeroize();
        return false;
    }
    let ghost e1 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 1, mb as nat));
    proof {
        assert(ek@.subrange(0, 384) =~= e0);
        assert(ek@.subrange(384, 768) == e1);
    }
    if !keygen_row(ps, rho, ek, 2, mb, Ghost(sigma)) {
        zeroize_slice(ek);
        zeroize_slice(dk);
        ps.zeroize();
        return false;
    }
    let ghost e2 = spec_byte_encode(12, spec_t_hat(rho_s, sigma, 2, mb as nat));
    proof {
        assert(ek@.subrange(0, 384) =~= e0);
        assert(ek@.subrange(384, 768) =~= e1);
        assert(ek@.subrange(768, 1152) == e2);
    }

    copy_into(ek, 1152, rho, 0, 32);
    proof {
        assert(ek@.subrange(0, 384) =~= e0);
        assert(ek@.subrange(384, 768) =~= e1);
        assert(ek@.subrange(768, 1152) =~= e2);
        assert(ek@.subrange(1152, 1184) =~= rho_s);
    }
    byte_encode_12(&ps.vec[0], dk, 0);
    let ghost d0 = spec_byte_encode(12, s0);
    proof {
        assert(dk@.subrange(0, 384) == d0);
    }
    byte_encode_12(&ps.vec[1], dk, 384);
    let ghost d1 = spec_byte_encode(12, s1);
    proof {
        assert(dk@.subrange(0, 384) =~= d0);
        assert(dk@.subrange(384, 768) == d1);
    }
    byte_encode_12(&ps.vec[2], dk, 768);
    let ghost d2 = spec_byte_encode(12, s2);
    proof {
        assert(dk@.subrange(0, 384) =~= d0);
        assert(dk@.subrange(384, 768) =~= d1);
        assert(dk@.subrange(768, 1152) == d2);
        assert(dk@.subrange(0, 1152).subrange(0, 384) =~= d0);
        assert(dk@.subrange(0, 1152).subrange(384, 768) =~= d1);
        assert(dk@.subrange(0, 1152).subrange(768, 1152) =~= d2);
        assert(spec_matrix_ok(rho_s, mb as nat));
        lemma_concat4(ek@, e0, e1, e2, rho_s);
        lemma_concat3(dk@.subrange(0, 1152), d0, d1, d2);
    }
    ps.zeroize();
    true
}

/// FIPS 203 Algorithm 13 `K-PKE.KeyGen(d)` with a caller-supplied `SampleNTT` block cap `mb`
/// (used by tests to exercise the fail-closed cap path).
#[verifier::rlimit(100)]
#[inline(never)]
pub(crate) fn k_pke_keygen_into_capped(
    d: &[u8; 32],
    ek: &mut [u8; 1184],
    dk: &mut [u8; 2400],
    g_in: &mut [u8; 64],
    g_out: &mut [u8; 64],
    ps: &mut PkeScratch,
    mb: usize,
) -> (ok: u64)
    requires
        old(ps).ready(),
        1 <= mb <= 64,
    ensures
        final(ps).ready(),
        spec_all_zero(final(g_in)@),
        spec_all_zero(final(g_out)@),
        ok <= 1,
        (ok == 1) == (spec_k_pke_keygen(d@, mb as nat) is Some),
        (ok == 1) ==> (spec_k_pke_keygen(d@, mb as nat) matches Some(r) && final(ek)@ == r.0
            && final(dk)@.subrange(0, 1152) == r.1),
        (ok == 0) ==> (spec_all_zero(final(ek)@) && spec_all_zero(final(dk)@)),
{
    let ghost dseq = d@;
    copy_into(g_in, 0, d, 0, 32);
    g_in[32] = 3;
    proof {
        assert(g_in@.subrange(0, 33) =~= dseq.push(3u8));
    }
    hash_g(&g_in[..33], g_out, &mut ps.hs);
    let ghost g = g_out@;
    let ghost rho_s = g.subrange(0, 32);
    let ghost sigma = g.subrange(32, 64);
    let mut rho = [0u8; 32];
    // PHASE2-RELEASE(rho): `rho = G(d || k)[0..32]` is published verbatim in `ek[1152..1184]`;
    // this is the single point where Phase 2 declassifies it. Everything after this line reads
    // the matrix seed from the public local `rho`, never from `g_out`.
    phase2_release_rho(&mut rho, g_out);
    copy_into(&mut ps.prf_in, 0, g_out, 32, 32);
    zeroize_slice(g_in);
    zeroize_slice(g_out);
    proof {
        assert(rho@ =~= rho_s);
        assert(ps.prf_in@.subrange(0, 32) =~= sigma);
    }
    if k_pke_keygen_after_rho(&rho, ek, dk, ps, mb, Ghost(sigma)) {
        1u64
    } else {
        0u64
    }
}

/// FIPS 203 Algorithm 13 `K-PKE.KeyGen(d)`. Writes `ek_PKE` into `ek` and `dk_PKE` into
/// `dk[0..1152]`. Returns `false` (all outputs and scratch zeroized) if `SampleNTT` reaches
/// [`SAMPLE_NTT_MAX_BLOCKS`].
#[inline(never)]
pub fn k_pke_keygen_into(
    d: &[u8; 32],
    ek: &mut [u8; 1184],
    dk: &mut [u8; 2400],
    g_in: &mut [u8; 64],
    g_out: &mut [u8; 64],
    ps: &mut PkeScratch,
) -> (ok: bool)
    requires
        old(ps).ready(),
    ensures
        final(ps).ready(),
        spec_all_zero(final(g_in)@),
        spec_all_zero(final(g_out)@),
        ok == (spec_k_pke_keygen(d@, SAMPLE_NTT_MAX_BLOCKS as nat) is Some),
        ok ==> (spec_k_pke_keygen(d@, SAMPLE_NTT_MAX_BLOCKS as nat) matches Some(r)
            && final(ek)@ == r.0 && final(dk)@.subrange(0, 1152) == r.1),
        !ok ==> (spec_all_zero(final(ek)@) && spec_all_zero(final(dk)@)),
{
    k_pke_keygen_into_capped(d, ek, dk, g_in, g_out, ps, SAMPLE_NTT_MAX_BLOCKS) != 0
}

// ---------------------------------------------------------------------------
// Algorithm 14: K-PKE.Encrypt
// ---------------------------------------------------------------------------

/// Failure path of `k_pke_encrypt_into`.
#[inline(never)]
fn encrypt_fail(ct: &mut [u8], ps: &mut PkeScratch)
    requires
        old(ps).hs.rates_ok(),
    ensures
        final(ps).ready(),
        final(ct)@.len() == old(ct)@.len(),
        spec_all_zero(final(ct)@),
{
    zeroize_slice(ct);
    ps.zeroize();
}

/// One `u[i]` component of `K-PKE.Encrypt`: `Compress_10(NTT^-1(A_hat^T o y_hat)[i] + e1[i])`,
/// encoded into `ct[320*i..320*i+320]`.
#[inline(never)]
fn encrypt_u_row(
    ps: &mut PkeScratch,
    rho: &[u8; 32],
    ct: &mut [u8],
    i: usize,
    mb: usize,
    Ghost(rseed): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        old(ps).hs.ready(),
        rseed.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == rseed,
        i < 3,
        1 <= mb <= 64,
        old(ct)@.len() == 1088,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
        old(ps).vec@[0]@ == spec_noise_ntt(rseed, 0),
        old(ps).vec@[1]@ == spec_noise_ntt(rseed, 1),
        old(ps).vec@[2]@ == spec_noise_ntt(rseed, 2),
    ensures
        final(ps).hs.ready(),
        final(ps).vec@ == old(ps).vec@,
        final(ps).prf_in@.subrange(0, 32) == rseed,
        final(ct)@.len() == 1088,
        ok == spec_row_ok(rho@, true, i as int, mb as nat),
        ok ==> final(ct)@.subrange(320 * i as int, 320 * i as int + 320) == spec_byte_encode(
            10,
            spec_poly_compress(1024, spec_u_poly(rho@, rseed, i as int, mb as nat)),
        ),
        forall|m: int|
            0 <= m < 1088 && (m < 320 * i as int || m >= 320 * i as int + 320) ==> final(ct)@[m]
                == old(ct)@[m],
{
    let ok = dot_row(ps, rho, i as u8, true, mb);
    if !ok {
        return false;
    }
    inv_ntt(&mut ps.acc);
    noise_poly(
        &mut ps.prf_in,
        &mut ps.prf_out,
        &mut ps.hs,
        &mut ps.tmp,
        3 + (i as u8),
        false,
        Ghost(rseed),
    );
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        reveal(spec_u_poly);
    }
    poly_compress_10(&mut ps.acc);
    let off: usize = 320 * i;
    byte_encode_10(&ps.acc, ct, off);
    true
}

/// `acc <- sum_j ByteDecode_12(ek[384*j..]) o vec[j]`.
#[inline(never)]
fn dot_t_y(ek: &[u8], ps: &mut PkeScratch)
    requires
        old(ps).hs.ready(),
        ek@.len() == 1184,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
    ensures
        final(ps).hs.ready(),
        final(ps).vec@ == old(ps).vec@,
        final(ps).prf_in == old(ps).prf_in,
        spec_poly_canon(final(ps).acc@),
        final(ps).acc@ == spec_dot3(
            spec_byte_decode(12, 3329, ek@.subrange(0, 384)),
            spec_byte_decode(12, 3329, ek@.subrange(384, 768)),
            spec_byte_decode(12, 3329, ek@.subrange(768, 1152)),
            old(ps).vec@[0]@,
            old(ps).vec@[1]@,
            old(ps).vec@[2]@,
        ),
{
    zeroize_poly(&mut ps.acc);
    proof {
        reveal(spec_dot3);
        lemma_zero_is_spec(ps.acc@);
    }
    byte_decode_12(ek, 0, &mut ps.tmp);
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[0]);
    let ghost t0 = ps.tmp@;
    let ghost a1 = ps.acc@;
    proof {
        assert(t0 == spec_byte_decode(12, 3329, ek@.subrange(0, 384)));
        assert(a1 == spec_poly_add(spec_zero_poly(), spec_multiply_ntts(t0, ps.vec@[0]@)));
    }
    byte_decode_12(ek, 384, &mut ps.tmp);
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[1]);
    let ghost t1 = ps.tmp@;
    let ghost a2 = ps.acc@;
    proof {
        assert(t1 == spec_byte_decode(12, 3329, ek@.subrange(384, 768)));
        assert(a2 == spec_poly_add(a1, spec_multiply_ntts(t1, ps.vec@[1]@)));
    }
    byte_decode_12(ek, 768, &mut ps.tmp);
    multiply_ntts_acc(&mut ps.acc, &ps.tmp, &ps.vec[2]);
    let ghost t2 = ps.tmp@;
    proof {
        assert(t2 == spec_byte_decode(12, 3329, ek@.subrange(768, 1152)));
    }
}

/// `v = Compress_4(NTT^-1(t_hat^T o y_hat) + e2 + mu)`, encoded into `ct[960..1088]`.
#[verifier::rlimit(30)]
#[inline(never)]
fn encrypt_v_into(
    ek: &[u8],
    m: &[u8],
    ct: &mut [u8],
    ps: &mut PkeScratch,
    Ghost(rseed): Ghost<Seq<u8>>,
)
    requires
        old(ps).hs.ready(),
        ek@.len() == 1184,
        m@.len() == 32,
        rseed.len() == 32,
        old(ps).prf_in@.subrange(0, 32) == rseed,
        old(ct)@.len() == 1088,
        spec_poly_canon(old(ps).vec@[0]@),
        spec_poly_canon(old(ps).vec@[1]@),
        spec_poly_canon(old(ps).vec@[2]@),
        old(ps).vec@[0]@ == spec_noise_ntt(rseed, 0),
        old(ps).vec@[1]@ == spec_noise_ntt(rseed, 1),
        old(ps).vec@[2]@ == spec_noise_ntt(rseed, 2),
    ensures
        final(ps).hs.ready(),
        final(ct)@.len() == 1088,
        final(ct)@.subrange(960, 1088) == spec_byte_encode(
            4,
            spec_poly_compress(16, spec_v_poly(ek@, m@, rseed)),
        ),
        forall|k: int| 0 <= k < 960 ==> final(ct)@[k] == old(ct)@[k],
{
    dot_t_y(ek, ps);
    inv_ntt(&mut ps.acc);
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.tmp, 6, false, Ghost(rseed));
    poly_add(&mut ps.acc, &ps.tmp);
    byte_decode_1(m, 0, &mut ps.tmp);
    poly_decompress_1(&mut ps.tmp);
    poly_add(&mut ps.acc, &ps.tmp);
    proof {
        reveal(spec_v_poly);
        assert(m@.subrange(0, 32) =~= m@);
        assert(ps.acc@ == spec_v_poly(ek@, m@, rseed));
    }
    poly_compress_4(&mut ps.acc);
    byte_encode_4(&ps.acc, ct, 960);
}

/// FIPS 203 Algorithm 14 `K-PKE.Encrypt(ek, m, r)` into `ct[0..1088]` with a caller-supplied
/// `SampleNTT` block cap `mb` (used by tests to exercise the fail-closed cap path).
#[verifier::rlimit(60)]
#[inline(never)]
pub(crate) fn k_pke_encrypt_into_capped(
    ek: &[u8],
    m: &[u8],
    r: &[u8],
    ct: &mut [u8],
    ps: &mut PkeScratch,
    mb: usize,
) -> (ok: u64)
    requires
        old(ps).ready(),
        ek@.len() == 1184,
        m@.len() == 32,
        r@.len() == 32,
        old(ct)@.len() == 1088,
        1 <= mb <= 64,
    ensures
        final(ps).ready(),
        final(ct)@.len() == 1088,
        ok <= 1,
        (ok == 1) == (spec_k_pke_encrypt(ek@, m@, r@, mb as nat) is Some),
        (ok == 1) ==> (spec_k_pke_encrypt(ek@, m@, r@, mb as nat) matches Some(c)
            && final(ct)@ == c),
        (ok == 0) ==> spec_all_zero(final(ct)@),
{
    let ghost rho_s = ek@.subrange(1152, 1184);
    let ghost rseed = r@;
    let mut rho_src = [0u8; 64];
    copy_into(&mut rho_src, 0, ek, 1152, 32);
    let mut rho = [0u8; 32];
    phase2_release_rho(&mut rho, &rho_src);
    copy_into(&mut ps.prf_in, 0, r, 0, 32);
    proof {
        assert(rho_src@.subrange(0, 32) =~= rho_s);
        assert(rho@ =~= rho_s);
        assert(ps.prf_in@.subrange(0, 32) =~= rseed);
        lemma_matrix_ok_rows(rho_s, mb as nat, true);
    }
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[0], 0, true, Ghost(rseed));
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[1], 1, true, Ghost(rseed));
    noise_poly(&mut ps.prf_in, &mut ps.prf_out, &mut ps.hs, &mut ps.vec[2], 2, true, Ghost(rseed));

    if (crate::simd_hs::hs_simd_caps() & crate::simd_hs::SIMD_CAP_AVX2) != 0 {
        if !encrypt_u_rows_x4(ps, &rho, ct, mb, Ghost(rseed)) {
            encrypt_fail(ct, ps);
            return 0u64;
        }
    } else {
        if !encrypt_u_row(ps, &rho, ct, 0, mb, Ghost(rseed)) {
            encrypt_fail(ct, ps);
            return 0u64;
        }
        let ghost c0 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 0, mb as nat)));
        proof {
            assert(ct@.subrange(0, 320) == c0);
        }
        if !encrypt_u_row(ps, &rho, ct, 1, mb, Ghost(rseed)) {
            encrypt_fail(ct, ps);
            return 0u64;
        }
        let ghost c1 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 1, mb as nat)));
        proof {
            assert(ct@.subrange(0, 320) =~= c0);
            assert(ct@.subrange(320, 640) == c1);
        }
        if !encrypt_u_row(ps, &rho, ct, 2, mb, Ghost(rseed)) {
            encrypt_fail(ct, ps);
            return 0u64;
        }
    }
    let ghost c0 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 0, mb as nat)));
    let ghost c1 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 1, mb as nat)));
    let ghost c2 = spec_byte_encode(10, spec_poly_compress(1024, spec_u_poly(rho_s, rseed, 2, mb as nat)));
    proof {
        assert(ct@.subrange(0, 320) =~= c0);
        assert(ct@.subrange(320, 640) =~= c1);
        assert(ct@.subrange(640, 960) =~= c2);
    }

    encrypt_v_into(ek, m, ct, ps, Ghost(rseed));
    let ghost c3 = spec_byte_encode(4, spec_poly_compress(16, spec_v_poly(ek@, m@, rseed)));
    proof {
        assert(ct@.subrange(0, 320) =~= c0);
        assert(ct@.subrange(320, 640) =~= c1);
        assert(ct@.subrange(640, 960) =~= c2);
        assert(ct@.subrange(960, 1088) == c3);
        assert(spec_matrix_ok(rho_s, mb as nat));
        lemma_concat4(ct@, c0, c1, c2, c3);
    }
    ps.zeroize();
    1u64
}

/// FIPS 203 Algorithm 14 `K-PKE.Encrypt(ek, m, r)` into `ct[0..1088]`. Returns `false`
/// (ciphertext and scratch zeroized) if `SampleNTT` reaches [`SAMPLE_NTT_MAX_BLOCKS`].
#[inline(never)]
pub fn k_pke_encrypt_into(
    ek: &[u8],
    m: &[u8],
    r: &[u8],
    ct: &mut [u8],
    ps: &mut PkeScratch,
) -> (ok: bool)
    requires
        old(ps).ready(),
        ek@.len() == 1184,
        m@.len() == 32,
        r@.len() == 32,
        old(ct)@.len() == 1088,
    ensures
        final(ps).ready(),
        final(ct)@.len() == 1088,
        ok == (spec_k_pke_encrypt(ek@, m@, r@, SAMPLE_NTT_MAX_BLOCKS as nat) is Some),
        ok ==> (spec_k_pke_encrypt(ek@, m@, r@, SAMPLE_NTT_MAX_BLOCKS as nat) matches Some(c)
            && final(ct)@ == c),
        !ok ==> spec_all_zero(final(ct)@),
{
    k_pke_encrypt_into_capped(ek, m, r, ct, ps, SAMPLE_NTT_MAX_BLOCKS) != 0
}

// ---------------------------------------------------------------------------
// Algorithm 15: K-PKE.Decrypt
// ---------------------------------------------------------------------------

/// FIPS 203 Algorithm 15 `K-PKE.Decrypt(dk_PKE, c)`: the 32-byte message.
#[verifier::rlimit(30)]
#[inline(never)]
pub fn k_pke_decrypt_into(dkp: &[u8], ct: &[u8], m_out: &mut [u8; 32], ps: &mut PkeScratch)
    requires
        old(ps).ready(),
        dkp@.len() == 1152,
        ct@.len() == 1088,
    ensures
        final(ps).ready(),
        final(m_out)@ == spec_k_pke_decrypt(dkp@, ct@),
{
    proof {
        reveal(spec_dot3);
        lemma_zero_is_spec(ps.acc@);
    }
    byte_decode_10(ct, 0, &mut ps.tmp);
    poly_decompress_10(&mut ps.tmp);
    ntt(&mut ps.tmp);
    byte_decode_12(dkp, 0, &mut ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &ps.vec[0], &ps.tmp);
    let ghost s0 = ps.vec@[0]@;
    let ghost u0 = ps.tmp@;
    proof {
        assert(u0 == spec_ntt(spec_u_prime(ct@, 0)));
    }
    byte_decode_10(ct, 320, &mut ps.tmp);
    poly_decompress_10(&mut ps.tmp);
    ntt(&mut ps.tmp);
    byte_decode_12(dkp, 384, &mut ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &ps.vec[0], &ps.tmp);
    let ghost s1 = ps.vec@[0]@;
    let ghost u1 = ps.tmp@;
    proof {
        assert(u1 == spec_ntt(spec_u_prime(ct@, 1)));
    }
    byte_decode_10(ct, 640, &mut ps.tmp);
    poly_decompress_10(&mut ps.tmp);
    ntt(&mut ps.tmp);
    byte_decode_12(dkp, 768, &mut ps.vec[0]);
    multiply_ntts_acc(&mut ps.acc, &ps.vec[0], &ps.tmp);
    let ghost s2 = ps.vec@[0]@;
    let ghost u2 = ps.tmp@;
    proof {
        assert(u2 == spec_ntt(spec_u_prime(ct@, 2)));
    }
    inv_ntt(&mut ps.acc);
    byte_decode_4(ct, 960, &mut ps.tmp);
    poly_decompress_4(&mut ps.tmp);
    poly_sub(&mut ps.tmp, &ps.acc);
    poly_compress_1(&mut ps.tmp);
    byte_encode_1(&ps.tmp, m_out, 0);
    proof {
        assert(m_out@.subrange(0, 32) =~= m_out@);
    }
    ps.zeroize();
}

} // verus!
