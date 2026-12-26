//! ML-KEM-768 (FIPS 203 §4.1) hash and XOF helpers: `G` = SHA3-512, `H` = SHA3-256,
//! `J` = SHAKE256(., 32), `PRF_2` = SHAKE256(., 128).
//!
//! All helpers work on a caller-visible [`SamplerScratch`] so that the zeroization of the
//! sponge state is part of the contract: every helper requires `hs.ready()` and ensures
//! `hs.ready()` again (all sponge and xof state, and the block buffer, are zero).

use vstd::prelude::*;

use crate::aead::zeroize_slice;
use crate::keccak::*;

verus! {

/// Sponge, squeeze state and a 168-byte block buffer shared by all hash helpers and by
/// `SampleNTT`. Deliberately not `Clone`/`Copy`.
pub struct SamplerScratch {
    pub sponge: KeccakSponge,
    pub xof: KeccakXof,
    pub blk: [u8; 168],
}

impl SamplerScratch {
    /// Both rate fields are valid Keccak rates.
    pub open spec fn rates_ok(&self) -> bool {
        spec_valid_rate(self.sponge.rate as int) && spec_valid_rate(self.xof.rate as int)
    }

    /// Every secret-bearing byte of the scratch is zero.
    pub open spec fn is_zero(&self) -> bool {
        &&& forall|k: int| 0 <= k < 25 ==> self.sponge.state@[k] == 0u64
        &&& forall|k: int| 0 <= k < 168 ==> self.sponge.buf@[k] == 0u8
        &&& self.sponge.buf_len == 0
        &&& forall|k: int| 0 <= k < 25 ==> self.xof.state@[k] == 0u64
        &&& forall|k: int| 0 <= k < 168 ==> self.xof.buf@[k] == 0u8
        &&& self.xof.pos == 0
        &&& forall|k: int| 0 <= k < 168 ==> self.blk@[k] == 0u8
    }

    /// Usable by the helpers: valid rates and all zero.
    pub open spec fn ready(&self) -> bool {
        self.rates_ok() && self.is_zero()
    }

    pub fn new() -> (s: SamplerScratch)
        ensures
            s.ready(),
    {
        let s = SamplerScratch {
            sponge: KeccakSponge {
                state: [0u64; 25],
                buf: [0u8; 168],
                buf_len: 0,
                rate: SHAKE128_RATE,
                ds: SHAKE_DS,
            },
            xof: KeccakXof { state: [0u64; 25], buf: [0u8; 168], pos: 0, rate: SHAKE128_RATE },
            blk: [0u8; 168],
        };
        s
    }

    /// Scrub everything.
    #[inline(never)]
    pub fn zeroize(&mut self)
        requires
            old(self).rates_ok(),
        ensures
            final(self).ready(),
    {
        self.sponge.zeroize();
        self.xof.zeroize();
        zeroize_slice(&mut self.blk);
    }

    /// Reconfigure the (all-zero) sponge for a new rate and domain byte.
    #[inline(always)]
    pub fn start(&mut self, rate: usize, ds: u8)
        requires
            old(self).ready(),
            spec_valid_rate(rate as int),
        ensures
            final(self).is_zero(),
            final(self).sponge.rate == rate,
            final(self).sponge.ds == ds,
            final(self).sponge.wf(),
            final(self).xof.rate == old(self).xof.rate,
            spec_valid_rate(final(self).xof.rate as int),
            spec_sponge_matches(&final(self).sponge, Seq::empty()),
    {
        self.sponge.buf_len = 0;
        self.sponge.rate = rate;
        self.sponge.ds = ds;
        proof {
            lemma_sponge_matches_empty(&self.sponge);
        }
    }
}

/// `G(input) = SHA3-512(input)` (FIPS 203 §4.1).
pub fn hash_g(input: &[u8], out: &mut [u8; 64], hs: &mut SamplerScratch)
    requires
        old(hs).ready(),
    ensures
        final(hs).ready(),
        final(out)@ == spec_sha3_512(input@),
{
    hs.start(SHA3_512_RATE, SHA3_DS);
    hs.sponge.update(input);
    proof {
        assert(Seq::<u8>::empty() + input@ =~= input@);
    }
    hs.sponge.finalize_xof_into(&mut hs.xof);
    let ghost x0 = hs.xof;
    hs.xof.squeeze(out);
    proof {
        let s0 = spec_keccak_absorb_final(input@, 72, 0x06u8);
        assert(spec_xof_matches(&x0, s0, 0));
        assert(out@ =~= spec_sha3_512(input@));
    }
    hs.zeroize();
}

/// `H(input) = SHA3-256(input)` (FIPS 203 §4.1).
pub fn hash_h(input: &[u8], out: &mut [u8; 32], hs: &mut SamplerScratch)
    requires
        old(hs).ready(),
    ensures
        final(hs).ready(),
        final(out)@ == spec_sha3_256(input@),
{
    hs.start(SHA3_256_RATE, SHA3_DS);
    hs.sponge.update(input);
    proof {
        assert(Seq::<u8>::empty() + input@ =~= input@);
    }
    hs.sponge.finalize_xof_into(&mut hs.xof);
    let ghost x0 = hs.xof;
    hs.xof.squeeze(out);
    proof {
        let s0 = spec_keccak_absorb_final(input@, 136, 0x06u8);
        assert(spec_xof_matches(&x0, s0, 0));
        assert(out@ =~= spec_sha3_256(input@));
    }
    hs.zeroize();
}

/// `PRF_2(s, b) = SHAKE256(s || b, 128)` where `seed = s || b` (FIPS 203 §4.1, eta = 2).
#[inline(never)]
pub fn prf2(seed: &[u8; 33], out: &mut [u8; 128], hs: &mut SamplerScratch)
    requires
        old(hs).ready(),
    ensures
        final(hs).ready(),
        final(out)@ == spec_shake256(seed@, 128),
{
    hs.start(SHAKE256_RATE, SHAKE_DS);
    hs.sponge.update(seed);
    proof {
        assert(Seq::<u8>::empty() + seed@ =~= seed@);
    }
    hs.sponge.finalize_xof_into(&mut hs.xof);
    let ghost x0 = hs.xof;
    hs.xof.squeeze(out);
    proof {
        let s0 = spec_keccak_absorb_final(seed@, 136, 0x1fu8);
        assert(spec_xof_matches(&x0, s0, 0));
        assert(out@ =~= spec_shake256(seed@, 128));
    }
    hs.zeroize();
}

/// `J(z || c) = SHAKE256(z || c, 32)` (FIPS 203 §4.1).
pub fn hash_j(z: &[u8], c: &[u8], out: &mut [u8; 32], hs: &mut SamplerScratch)
    requires
        old(hs).ready(),
        z@.len() == 32,
        c@.len() == 1088,
    ensures
        final(hs).ready(),
        final(out)@ == spec_shake256(z@ + c@, 32),
{
    hs.start(SHAKE256_RATE, SHAKE_DS);
    hs.sponge.update(z);
    hs.sponge.update(c);
    proof {
        assert(Seq::<u8>::empty() + z@ =~= z@);
    }
    hs.sponge.finalize_xof_into(&mut hs.xof);
    let ghost x0 = hs.xof;
    hs.xof.squeeze(out);
    proof {
        let s0 = spec_keccak_absorb_final(z@ + c@, 136, 0x1fu8);
        assert(spec_xof_matches(&x0, s0, 0));
        assert(out@ =~= spec_shake256(z@ + c@, 32));
    }
    hs.zeroize();
}

} // verus!
