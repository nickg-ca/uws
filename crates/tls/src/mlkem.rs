//! ML-KEM-768 (FIPS 203, August 2024) key encapsulation: `KeyGen_internal`, `Encaps_internal`,
//! `Decaps_internal` (Algorithms 16-18) and the input checks of FIPS 203 §7.2 and §7.3.
//!
//! All randomness is a parameter (no RNG in this module). Parameters: `k = 3`, `eta1 = eta2 = 2`,
//! `du = 10`, `dv = 4`, `q = 3329`.
//!
//! `SampleNTT` is bounded (FIPS 203 Appendix B); hitting the bound is a fail-closed failure:
//! `keygen_internal`, `encaps_internal` and `decaps` return `None` (the `*_into` functions return
//! `false`), every secret intermediate and output is zeroized first, and the failure value is
//! the same for every execution that reaches the cap. A ciphertext mismatch in `decaps` is *not*
//! a failure: it yields the implicit-rejection key `J(z || c)`.

pub mod encode;
pub mod field;
pub mod hash;
pub mod ntt;
pub mod pke;
pub mod sample;

use vstd::prelude::*;

use crate::aead::{ct_barrier_u8, ct_eq_32, ct_select_u8, zeroize_slice};
use crate::mlkem::encode::*;
use crate::mlkem::hash::*;
use crate::mlkem::pke::*;
use crate::mlkem::sample::SAMPLE_NTT_MAX_BLOCKS;

verus! {

/// Encapsulation key length (`384 k + 32`).
pub const EK_LEN: usize = 1184;
/// Decapsulation key length (`768 k + 96`).
pub const DK_LEN: usize = 2400;
/// Ciphertext length (`32 (du k + dv)`).
pub const CT_LEN: usize = 1088;
/// Shared secret length.
pub const SS_LEN: usize = 32;

// ---------------------------------------------------------------------------
// Specs (FIPS 203 Algorithms 16, 17, 18 and §7.2, §7.3)
// ---------------------------------------------------------------------------

/// Algorithm 16 `ML-KEM.KeyGen_internal(d, z)`: `(ek, dk)`, `dk = dk_PKE || ek || H(ek) || z`.
pub open spec fn spec_keygen_internal(d: Seq<u8>, z: Seq<u8>, mb: nat) -> Option<(Seq<u8>, Seq<u8>)> {
    match spec_k_pke_keygen(d, mb) {
        Some((ek, dkp)) => Some((ek, dkp + ek + crate::keccak::spec_sha3_256(ek) + z)),
        None => None,
    }
}

/// Algorithm 17 `ML-KEM.Encaps_internal(ek, m)`: `(ct, ss)` (the spec returns `(K, c)`; this
/// module returns `(c, K)`).
pub open spec fn spec_encaps_internal(ek: Seq<u8>, m: Seq<u8>, mb: nat) -> Option<(Seq<u8>, Seq<u8>)> {
    let g = crate::keccak::spec_sha3_512(m + crate::keccak::spec_sha3_256(ek));
    match spec_k_pke_encrypt(ek, m, g.subrange(32, 64), mb) {
        Some(c) => Some((c, g.subrange(0, 32))),
        None => None,
    }
}

/// Algorithm 18 `ML-KEM.Decaps_internal(dk, c)` with implicit rejection; `None` only if the
/// re-encryption's `SampleNTT` hits the cap.
pub open spec fn spec_decaps(dk: Seq<u8>, c: Seq<u8>, mb: nat) -> Option<Seq<u8>> {
    let dkp = dk.subrange(0, 1152);
    let ek = dk.subrange(1152, 2336);
    let h = dk.subrange(2336, 2368);
    let z = dk.subrange(2368, 2400);
    let mp = spec_k_pke_decrypt(dkp, c);
    let g = crate::keccak::spec_sha3_512(mp + h);
    let kbar = crate::keccak::spec_shake256(z + c, 32);
    match spec_k_pke_encrypt(ek, mp, g.subrange(32, 64), mb) {
        Some(c2) => Some(if c2 == c { g.subrange(0, 32) } else { kbar }),
        None => None,
    }
}

/// One polynomial of `ek` survives `ByteEncode_12(ByteDecode_12(.))` unchanged.
pub open spec fn spec_ek_poly_ok(ek: Seq<u8>, i: int) -> bool {
    let b = ek.subrange(384 * i, 384 * i + 384);
    spec_byte_encode(12, spec_byte_decode(12, 3329, b)) == b
}

/// FIPS 203 §7.2 encapsulation key check: type check (length) and modulus check.
pub open spec fn spec_check_encapsulation_key(ek: Seq<u8>) -> bool {
    ek.len() == 1184 && spec_ek_poly_ok(ek, 0) && spec_ek_poly_ok(ek, 1) && spec_ek_poly_ok(ek, 2)
}

/// FIPS 203 §7.3 decapsulation key check: length and hash check.
pub open spec fn spec_check_decapsulation_key(dk: Seq<u8>) -> bool {
    dk.len() == 2400 && crate::keccak::spec_sha3_256(dk.subrange(1152, 2336)) == dk.subrange(2336, 2368)
}

/// FIPS 203 §7.3 input check: ciphertext length and decapsulation key check.
pub open spec fn spec_check_decaps_inputs(dk: Seq<u8>, c: Seq<u8>) -> bool {
    c.len() == 1088 && spec_check_decapsulation_key(dk)
}

// ---------------------------------------------------------------------------
// Scratch
// ---------------------------------------------------------------------------

/// All working storage of the three KEM operations (no `Clone`/`Copy`).
pub struct MlKemScratch {
    pub pke: PkeScratch,
    pub g_in: [u8; 64],
    pub g_out: [u8; 64],
    pub m_prime: [u8; 32],
    pub kbar: [u8; 32],
    pub ct_prime: [u8; 1088],
}

impl MlKemScratch {
    pub open spec fn is_zero(&self) -> bool {
        &&& self.pke.is_zero()
        &&& spec_all_zero(self.g_in@)
        &&& spec_all_zero(self.g_out@)
        &&& spec_all_zero(self.m_prime@)
        &&& spec_all_zero(self.kbar@)
        &&& spec_all_zero(self.ct_prime@)
    }

    pub open spec fn ready(&self) -> bool {
        self.is_zero() && self.pke.hs.rates_ok()
    }

    pub fn new() -> (s: MlKemScratch)
        ensures
            s.ready(),
    {
        MlKemScratch {
            pke: PkeScratch::new(),
            g_in: [0u8; 64],
            g_out: [0u8; 64],
            m_prime: [0u8; 32],
            kbar: [0u8; 32],
            ct_prime: [0u8; 1088],
        }
    }

    /// Scrub everything.
    #[inline(never)]
    pub fn zeroize(&mut self)
        requires
            old(self).pke.hs.rates_ok(),
        ensures
            final(self).ready(),
    {
        self.pke.zeroize();
        zeroize_slice(&mut self.g_in);
        zeroize_slice(&mut self.g_out);
        zeroize_slice(&mut self.m_prime);
        zeroize_slice(&mut self.kbar);
        zeroize_slice(&mut self.ct_prime);
    }
}

proof fn lemma_concat4_u8(e: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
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

// ---------------------------------------------------------------------------
// Algorithm 16: KeyGen_internal
// ---------------------------------------------------------------------------

/// `KeyGen_internal(d, z)` into caller buffers with a caller-supplied `SampleNTT` block cap `mb`
/// (used by tests to exercise the fail-closed cap path).
#[verifier::rlimit(30)]
#[inline(never)]
pub(crate) fn keygen_into_capped(
    d: &[u8; 32],
    z: &[u8; 32],
    ek: &mut [u8; 1184],
    dk: &mut [u8; 2400],
    s: &mut MlKemScratch,
    mb: usize,
) -> (ok: bool)
    requires
        old(s).ready(),
        1 <= mb <= 64,
    ensures
        final(s).ready(),
        ok == (spec_keygen_internal(d@, z@, mb as nat) is Some),
        ok ==> (spec_keygen_internal(d@, z@, mb as nat) matches Some(r) && final(ek)@ == r.0
            && final(dk)@ == r.1),
        !ok ==> (spec_all_zero(final(ek)@) && spec_all_zero(final(dk)@)),
{
    let ok = k_pke_keygen_into_capped(d, ek, dk, &mut s.g_in, &mut s.g_out, &mut s.pke, mb);
    if ok == 0 {
        s.zeroize();
        return false;
    }
    let ghost ek_s = ek@;
    let ghost dkp = dk@.subrange(0, 1152);
    copy_into(dk, 1152, ek, 0, 1184);
    proof {
        assert(dk@.subrange(0, 1152) =~= dkp);
        assert(dk@.subrange(1152, 2336) =~= ek_s);
    }
    hash_h(ek, &mut s.m_prime, &mut s.pke.hs);
    let ghost h_s = crate::keccak::spec_sha3_256(ek_s);
    copy_into(dk, 2336, &s.m_prime, 0, 32);
    proof {
        assert(dk@.subrange(0, 1152) =~= dkp);
        assert(dk@.subrange(1152, 2336) =~= ek_s);
        assert(dk@.subrange(2336, 2368) =~= h_s);
    }
    copy_into(dk, 2368, z, 0, 32);
    proof {
        assert(dk@.subrange(0, 1152) =~= dkp);
        assert(dk@.subrange(1152, 2336) =~= ek_s);
        assert(dk@.subrange(2336, 2368) =~= h_s);
        assert(dk@.subrange(2368, 2400) =~= z@);
        lemma_concat4_u8(dk@, dkp, ek_s, h_s, z@);
    }
    s.zeroize();
    // Prevent LLVM from reusing `k_pke_keygen_into_capped`'s unannotated `u64` return register
    // for `return true`, keeping `MlKemKeygenInto`'s `ret = bool` (`rax <= 1`) check direct.
    crate::aead::ct_barrier_u8(1u8) != 0u8
}

/// FIPS 203 Algorithm 16 `ML-KEM.KeyGen_internal(d, z)` into caller buffers using
/// [`SAMPLE_NTT_MAX_BLOCKS`]. On `false` (cap reached): `ek` and `dk` are all zero. In both
/// cases `s` is all zero again.
/// @ct_contract(id = MlKemKeygenInto, m3_secret(d, z), ret = bool)
#[inline(never)]
pub fn keygen_into(
    d: &[u8; 32],
    z: &[u8; 32],
    ek: &mut [u8; 1184],
    dk: &mut [u8; 2400],
    s: &mut MlKemScratch,
) -> (ok: bool)
    requires
        old(s).ready(),
    ensures
        final(s).ready(),
        ok == (spec_keygen_internal(d@, z@, 64) is Some),
        ok ==> (spec_keygen_internal(d@, z@, 64) matches Some(r) && final(ek)@ == r.0
            && final(dk)@ == r.1),
        !ok ==> (spec_all_zero(final(ek)@) && spec_all_zero(final(dk)@)),
{
    keygen_into_capped(d, z, ek, dk, s, SAMPLE_NTT_MAX_BLOCKS)
}

/// FIPS 203 Algorithm 16 `ML-KEM.KeyGen_internal(d, z)` -> `(ek, dk)`; `None` if `SampleNTT` hits
/// the cap (fail closed; all intermediates zeroized).
pub fn keygen_internal(d: &[u8; 32], z: &[u8; 32]) -> (r: Option<([u8; 1184], [u8; 2400])>)
    ensures
        match spec_keygen_internal(d@, z@, 64) {
            Some((e, k)) => r is Some && r->Some_0.0@ == e && r->Some_0.1@ == k,
            None => r is None,
        },
{
    let mut ek = [0u8; 1184];
    let mut dk = [0u8; 2400];
    let mut s = MlKemScratch::new();
    let ok = keygen_into(d, z, &mut ek, &mut dk, &mut s);
    if ok {
        Some((ek, dk))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Algorithm 17: Encaps_internal
// ---------------------------------------------------------------------------

/// `Encaps_internal(ek, m)` into caller buffers with a caller-supplied `SampleNTT` block cap `mb`
/// (used by tests to exercise the fail-closed cap path).
#[verifier::rlimit(30)]
#[inline(never)]
pub(crate) fn encaps_into_capped(
    ek: &[u8; 1184],
    m: &[u8; 32],
    ct: &mut [u8; 1088],
    ss: &mut [u8; 32],
    s: &mut MlKemScratch,
    mb: usize,
) -> (ok: bool)
    requires
        old(s).ready(),
        1 <= mb <= 64,
    ensures
        final(s).ready(),
        ok == (spec_encaps_internal(ek@, m@, mb as nat) is Some),
        ok ==> (spec_encaps_internal(ek@, m@, mb as nat) matches Some(r) && final(ct)@ == r.0
            && final(ss)@ == r.1),
        !ok ==> (spec_all_zero(final(ct)@) && spec_all_zero(final(ss)@)),
{
    copy_into(&mut s.g_in, 0, m, 0, 32);
    proof {
        assert(s.g_in@.subrange(0, 32) =~= m@);
    }
    let mut h = [0u8; 32];
    hash_h(ek, &mut h, &mut s.pke.hs);
    copy_into(&mut s.g_in, 32, &h, 0, 32);
    proof {
        assert(s.g_in@.subrange(0, 32) =~= m@);
        assert(s.g_in@.subrange(32, 64) =~= crate::keccak::spec_sha3_256(ek@));
        assert(s.g_in@ =~= m@ + crate::keccak::spec_sha3_256(ek@));
    }
    hash_g(&s.g_in, &mut s.g_out, &mut s.pke.hs);
    let ok = k_pke_encrypt_into_capped(ek, m, &s.g_out[32..64], ct, &mut s.pke, mb);
    if ok == 0 {
        zeroize_slice(&mut h);
        zeroize_slice(ss);
        s.zeroize();
        return false;
    }
    copy_into(ss, 0, &s.g_out, 0, 32);
    proof {
        let g = crate::keccak::spec_sha3_512(m@ + crate::keccak::spec_sha3_256(ek@));
        assert(ss@ =~= g.subrange(0, 32));
    }
    zeroize_slice(&mut h);
    s.zeroize();
    true
}

/// FIPS 203 Algorithm 17 `ML-KEM.Encaps_internal(ek, m)` into caller buffers using
/// [`SAMPLE_NTT_MAX_BLOCKS`]. On `false` (cap reached): `ct` and `ss` are all zero. In both
/// cases `s` is all zero again.
/// @ct_contract(m3, layer = L0, secret(m), ret = bool)
#[inline(never)]
pub fn encaps_into(
    ek: &[u8; 1184],
    m: &[u8; 32],
    ct: &mut [u8; 1088],
    ss: &mut [u8; 32],
    s: &mut MlKemScratch,
) -> (ok: bool)
    requires
        old(s).ready(),
    ensures
        final(s).ready(),
        ok == (spec_encaps_internal(ek@, m@, 64) is Some),
        ok ==> (spec_encaps_internal(ek@, m@, 64) matches Some(r) && final(ct)@ == r.0
            && final(ss)@ == r.1),
        !ok ==> (spec_all_zero(final(ct)@) && spec_all_zero(final(ss)@)),
{
    encaps_into_capped(ek, m, ct, ss, s, SAMPLE_NTT_MAX_BLOCKS)
}

/// FIPS 203 Algorithm 17 `ML-KEM.Encaps_internal(ek, m)` -> `(ct, ss)`; `None` if `SampleNTT`
/// hits the cap. Does not check `ek` (see [`check_encapsulation_key`]).
pub fn encaps_internal(ek: &[u8; 1184], m: &[u8; 32]) -> (r: Option<([u8; 1088], [u8; 32])>)
    ensures
        match spec_encaps_internal(ek@, m@, 64) {
            Some((c, k)) => r is Some && r->Some_0.0@ == c && r->Some_0.1@ == k,
            None => r is None,
        },
{
    let mut ct = [0u8; 1088];
    let mut ss = [0u8; 32];
    let mut s = MlKemScratch::new();
    let ok = encaps_into(ek, m, &mut ct, &mut ss, &mut s);
    if ok {
        Some((ct, ss))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Algorithm 18: Decaps_internal
// ---------------------------------------------------------------------------

proof fn lemma_or_xor_zero(d: u8, a: u8, b: u8)
    ensures
        ((d | (a ^ b)) == 0u8) <==> (d == 0u8 && a == b),
{
    assert(((d | (a ^ b)) == 0u8) <==> (d == 0u8 && a == b)) by (bit_vector);
}

/// Constant-time ciphertext comparison: `1` if `a != b`, else `0`.
#[inline(never)]
pub fn ct_neq_1088(a: &[u8; 1088], b: &[u8; 1088]) -> (r: u8)
    ensures
        r <= 1,
        (r == 0) <==> (a@ == b@),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 1088
        invariant
            0 <= i <= 1088,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases 1088 - i,
    {
        let prev = diff;
        let ai = a[i];
        let bi = b[i];
        proof {
            lemma_or_xor_zero(prev, ai, bi);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u8(prev | (ai ^ bi));
        i += 1;
    }
    proof {
        if diff == 0u8 {
            assert(a@ =~= b@);
        }
    }
    let wide: u16 = (diff as u16 + 255u16) >> 8;
    proof {
        assert((diff == 0u8 ==> (add(diff as u16, 255u16) >> 8u16) == 0u16) && (diff != 0u8 ==> (add(
            diff as u16,
            255u16,
        ) >> 8u16) == 1u16)) by (bit_vector);
    }
    // CT: prevent secret-dependent branch or compiler folding.
    let r = ct_barrier_u8(wide as u8);
    r
}

/// `Decaps_internal(dk, c)` into a caller buffer with a caller-supplied `SampleNTT` block cap `mb`
/// (used by tests to exercise the fail-closed cap path).
#[verifier::rlimit(30)]
#[inline(never)]
pub(crate) fn decaps_into_capped(
    dk: &[u8; 2400],
    ct: &[u8; 1088],
    ss: &mut [u8; 32],
    s: &mut MlKemScratch,
    mb: usize,
) -> (ok: bool)
    requires
        old(s).ready(),
        1 <= mb <= 64,
    ensures
        final(s).ready(),
        ok == (spec_decaps(dk@, ct@, mb as nat) is Some),
        ok ==> (spec_decaps(dk@, ct@, mb as nat) matches Some(k) && final(ss)@ == k),
        !ok ==> spec_all_zero(final(ss)@),
{
    let ghost dkp = dk@.subrange(0, 1152);
    let ghost ek_s = dk@.subrange(1152, 2336);
    let ghost h_s = dk@.subrange(2336, 2368);
    let ghost z_s = dk@.subrange(2368, 2400);
    k_pke_decrypt_into(&dk[0..1152], ct, &mut s.m_prime, &mut s.pke);
    let ghost mp = s.m_prime@;
    copy_into(&mut s.g_in, 0, &s.m_prime, 0, 32);
    proof {
        assert(s.g_in@.subrange(0, 32) =~= mp);
    }
    copy_into(&mut s.g_in, 32, dk, 2336, 32);
    proof {
        assert(s.g_in@.subrange(0, 32) =~= mp);
        assert(s.g_in@.subrange(32, 64) =~= h_s);
        assert(s.g_in@ =~= mp + h_s);
    }
    hash_g(&s.g_in, &mut s.g_out, &mut s.pke.hs);
    hash_j(&dk[2368..2400], ct, &mut s.kbar, &mut s.pke.hs);
    let ok = k_pke_encrypt_into_capped(&dk[1152..2336], &s.m_prime, &s.g_out[32..64], &mut s.ct_prime, &mut s.pke, mb);
    if ok == 0 {
        zeroize_slice(ss);
        s.zeroize();
        return false;
    }
    let neq = ct_neq_1088(ct, &s.ct_prime);
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            neq <= 1,
            (neq == 0) <==> (ct@ == s.ct_prime@),
            forall|k: int| 0 <= k < i ==> ss@[k] == (if neq == 0 { s.g_out@[k] } else { s.kbar@[k] }),
        decreases 32 - i,
    {
        ss[i] = ct_select_u8(s.g_out[i], s.kbar[i], neq);
        i += 1;
    }
    proof {
        let g = crate::keccak::spec_sha3_512(mp + h_s);
        let kbar = crate::keccak::spec_shake256(z_s + ct@, 32);
        assert(s.g_out@ =~= g);
        assert(s.kbar@ =~= kbar);
        if neq == 0 {
            assert(ss@ =~= g.subrange(0, 32));
        } else {
            assert(ss@ =~= kbar);
        }
    }
    s.zeroize();
    true
}

/// FIPS 203 Algorithm 18 `ML-KEM.Decaps_internal(dk, c)` into a caller buffer using
/// [`SAMPLE_NTT_MAX_BLOCKS`]. On `false` (cap reached in the re-encryption): `ss` is all zero
/// (the same value for every cap-exceeding execution). In both cases `s` is all zero again. A
/// ciphertext mismatch returns `true` with `ss = J(z || c)`.
#[inline(never)]
/// @ct_contract(id = MlKemDecapsInto, m3_secret(dk), ret = bool)
pub fn decaps_into(
    dk: &[u8; 2400],
    ct: &[u8; 1088],
    ss: &mut [u8; 32],
    s: &mut MlKemScratch,
) -> (ok: bool)
    requires
        old(s).ready(),
    ensures
        final(s).ready(),
        ok == (spec_decaps(dk@, ct@, 64) is Some),
        ok ==> (spec_decaps(dk@, ct@, 64) matches Some(k) && final(ss)@ == k),
        !ok ==> spec_all_zero(final(ss)@),
{
    decaps_into_capped(dk, ct, ss, s, SAMPLE_NTT_MAX_BLOCKS)
}

/// FIPS 203 Algorithm 18 `ML-KEM.Decaps_internal(dk, c)` with implicit rejection: `Some(K')` when
/// the re-encryption matches, `Some(J(z || c))` when it does not, `None` only if `SampleNTT` hits
/// the cap (FIPS 203 Appendix B: the failure result is then identical for every such execution).
pub fn decaps(dk: &[u8; 2400], ct: &[u8; 1088]) -> (r: Option<[u8; 32]>)
    ensures
        match spec_decaps(dk@, ct@, 64) {
            Some(k) => r is Some && r->Some_0@ == k,
            None => r is None,
        },
{
    let mut ss = [0u8; 32];
    let mut s = MlKemScratch::new();
    let ok = decaps_into(dk, ct, &mut ss, &mut s);
    if ok {
        Some(ss)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// FIPS 203 §7.2 / §7.3 input checks
// ---------------------------------------------------------------------------

/// FIPS 203 §7.2 encapsulation key check: `ek.len() == 1184` and the modulus check
/// `ByteEncode_12(ByteDecode_12(ek[384 i..384 i + 384])) == ek[384 i..384 i + 384]` for `i < 3`.
/// `ek` is public, so this branches freely.
/// @ct_contract(m3, layer = L0, public_only, dae_len(ek = 1184), ret = bool)
#[inline(never)]
pub fn check_encapsulation_key(ek: &[u8]) -> (b: bool)
    ensures
        b == spec_check_encapsulation_key(ek@),
{
    if ek.len() != 1184 {
        return false;
    }
    let mut p = [0u16; 256];
    let mut buf = [0u8; 384];
    let mut i: usize = 0;
    while i < 3
        invariant
            0 <= i <= 3,
            ek@.len() == 1184,
            forall|j: int| 0 <= j < i ==> spec_ek_poly_ok(ek@, j),
        decreases 3 - i,
    {
        let off: usize = 384 * i;
        byte_decode_12(ek, off, &mut p);
        byte_encode_12(&p, &mut buf, 0);
        let ghost expected_buf = buf@;
        let mut k: usize = 0;
        while k < 384
            invariant
                0 <= k <= 384,
                off == 384 * i,
                off + 384 <= ek@.len(),
                ek@.len() == 1184,
                buf@.len() == 384,
                buf@ == expected_buf,
                expected_buf == spec_byte_encode(
                    12,
                    spec_byte_decode(12, 3329, ek@.subrange(off as int, (off + 384) as int)),
                ),
                forall|m: int| 0 <= m < k ==> buf@[m] == ek@[off + m],
            decreases 384 - k,
        {
            if buf[k] != ek[off + k] {
                proof {
                    let b = ek@.subrange(384 * (i as int), 384 * (i as int) + 384);
                    assert(b[k as int] == ek@[(off + k) as int]);
                    assert(buf@ != b);
                    assert(!spec_ek_poly_ok(ek@, i as int));
                }
                return false;
            }
            k += 1;
        }
        proof {
            let b = ek@.subrange(384 * (i as int), 384 * (i as int) + 384);
            assert(buf@ =~= b);
            assert(spec_ek_poly_ok(ek@, i as int));
        }
        i += 1;
    }
    true
}

/// FIPS 203 §7.3 decapsulation key check: `dk.len() == 2400` and `H(dk[1152..2336]) ==
/// dk[2336..2368]`.
#[inline(never)]
pub fn check_decapsulation_key(dk: &[u8]) -> (b: bool)
    ensures
        b == spec_check_decapsulation_key(dk@),
{
    if dk.len() != 2400 {
        return false;
    }
    let mut hs = SamplerScratch::new();
    let mut h = [0u8; 32];
    hash_h(&dk[1152..2336], &mut h, &mut hs);
    let mut expected = [0u8; 32];
    copy_into(&mut expected, 0, dk, 2336, 32);
    proof {
        assert(expected@ =~= dk@.subrange(2336, 2368));
    }
    let eq = ct_eq_32(&h, &expected);
    zeroize_slice(&mut h);
    zeroize_slice(&mut expected);
    eq
}

/// FIPS 203 §7.3 decapsulation input check: `ct.len() == 1088` and the key check.
pub fn check_decaps_inputs(dk: &[u8], ct: &[u8]) -> (b: bool)
    ensures
        b == spec_check_decaps_inputs(dk@, ct@),
{
    if ct.len() != 1088 {
        return false;
    }
    check_decapsulation_key(dk)
}

/// `check_encapsulation_key(ek)` then `encaps_internal`; `None` on a failed check (including a
/// wrong length) or on the `SampleNTT` cap.
pub fn encaps_checked(ek: &[u8], m: &[u8; 32]) -> (r: Option<([u8; 1088], [u8; 32])>)
    ensures
        spec_check_encapsulation_key(ek@) ==> (match spec_encaps_internal(ek@, m@, 64) {
            Some((c, k)) => r is Some && r->Some_0.0@ == c && r->Some_0.1@ == k,
            None => r is None,
        }),
        !spec_check_encapsulation_key(ek@) ==> r is None,
{
    if !check_encapsulation_key(ek) {
        return None;
    }
    let mut eka = [0u8; 1184];
    copy_into(&mut eka, 0, ek, 0, 1184);
    proof {
        assert(eka@ =~= ek@);
    }
    encaps_internal(&eka, m)
}

/// `check_decaps_inputs(dk, ct)` then `decaps`; `None` on a failed check (including wrong lengths)
/// or on the `SampleNTT` cap.
pub fn decaps_checked(dk: &[u8], ct: &[u8]) -> (r: Option<[u8; 32]>)
    ensures
        spec_check_decaps_inputs(dk@, ct@) ==> (match spec_decaps(dk@, ct@, 64) {
            Some(k) => r is Some && r->Some_0@ == k,
            None => r is None,
        }),
        !spec_check_decaps_inputs(dk@, ct@) ==> r is None,
{
    if !check_decaps_inputs(dk, ct) {
        return None;
    }
    let mut dka = [0u8; 2400];
    let mut cta = [0u8; 1088];
    copy_into(&mut dka, 0, dk, 0, 2400);
    copy_into(&mut cta, 0, ct, 0, 1088);
    proof {
        assert(dka@ =~= dk@);
        assert(cta@ =~= ct@);
    }
    let r = decaps(&dka, &cta);
    zeroize_slice(&mut dka);
    r
}

} // verus!

#[cfg(test)]
mod tests;
