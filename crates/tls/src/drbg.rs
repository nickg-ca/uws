//! Verus-verified, constant-time fast-key-erasure ChaCha20 DRBG.
//!
//! Layout (`#[repr(C)]`, 48 bytes, zero implicit padding):
//! - `key: [u8; 32]` (`+0x00`) — secret 256-bit ChaCha20 DRBG key.
//! - `counter: u64` (`+0x20`) — monotonic public block counter.
//! - `reseed_rem: u32` (`+0x28`) — public remaining draws before mandatory reseed.
//! - `_pad: u32` (`+0x2c`) — explicit zero padding.
//!
//! Each `draw_32` computes one RFC 8439 ChaCha20 block from the secret `key`
//! and public `(counter, tag)`, immediately replaces `key` with bytes `0..32`
//! (fast key erasure for forward secrecy), writes bytes `32..64` to `out`, and
//! zeroizes the 64-byte block buffer on the stack.
//!
//! Each `reseed` hashes `self.key || hw_entropy` with SHA-256, zeroizes all
//! intermediate SHA-256 and scratch state, and resets `reseed_rem` to
//! `DRBG_RESEED_INTERVAL`.

use vstd::prelude::*;

use crate::aead::{chacha20_block, write_u32_le, zeroize_32, zeroize_64};
#[cfg(verus_only)]
use crate::aead::{spec_chacha20_block, spec_u32_le_byte};
#[cfg(verus_only)]
use crate::sha256::spec_sha256;
use crate::sha256::{Sha256, u64_add};

verus! {

/// Number of `draw_32` calls permitted between mandatory hardware reseeds.
pub const DRBG_RESEED_INTERVAL: u32 = 1024;

/// Fast-key-erasure ChaCha20 DRBG state (`#[repr(C)]`, 48 bytes).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct FastKeyErasureDrbg {
    /// Secret 256-bit ChaCha20 DRBG key (offset `0x00`).
    pub key: [u8; 32],
    /// Monotonic public block counter (offset `0x20`).
    pub counter: u64,
    /// Public remaining draws before mandatory hardware reseed (offset `0x28`).
    pub reseed_rem: u32,
    /// Explicit zero padding so `size_of::<FastKeyErasureDrbg>() == 48` (offset `0x2c`).
    pub _pad: u32,
}

/// 12-byte public ChaCha20 nonce for `draw_32`: `tag[0..8] || (counter as u32).to_le_bytes()`.
pub open spec fn spec_drbg_nonce(tag: Seq<u8>, counter: u64) -> Seq<u8> {
    let lo = (counter & 0xffff_ffffu64) as u32;
    seq![
        tag[0],
        tag[1],
        tag[2],
        tag[3],
        tag[4],
        tag[5],
        tag[6],
        tag[7],
        spec_u32_le_byte(lo, 0),
        spec_u32_le_byte(lo, 1),
        spec_u32_le_byte(lo, 2),
        spec_u32_le_byte(lo, 3),
    ]
}

/// 32-bit ChaCha20 block counter for `draw_32`: `(counter >> 32) as u32`.
pub open spec fn spec_drbg_block_ctr(counter: u64) -> u32 {
    (counter >> 32u64) as u32
}

/// Wrapping 64-bit counter increment performed on each `draw_32`.
pub open spec fn spec_drbg_next_counter(counter: u64) -> u64 {
    (((counter as int) + 1) % 0x1_0000_0000_0000_0000) as u64
}

/// Raw 64-byte ChaCha20 block produced by `draw_32`:
/// bytes `0..32` become the next key; bytes `32..64` become the output.
pub open spec fn spec_drbg_block(key: Seq<u8>, counter: u64, tag: Seq<u8>) -> Seq<u8> {
    spec_chacha20_block(key, spec_drbg_block_ctr(counter), spec_drbg_nonce(tag, counter))
}

impl FastKeyErasureDrbg {
    /// Returns an all-zero, unseeded DRBG suitable for `.bss` static initialization.
    #[inline(always)]
    pub const fn zeroed() -> (d: Self)
        ensures
            forall|k: int| 0 <= k < 32 ==> d.key@[k] == 0u8,
            d.counter == 0,
            d.reseed_rem == 0,
            d._pad == 0,
    {
        FastKeyErasureDrbg {
            key: [0u8; 32],
            counter: 0,
            reseed_rem: 0,
            _pad: 0,
        }
    }

    /// Returns `true` if draws remain before the next mandatory hardware reseed.
    #[inline(always)]
    pub fn is_seeded(&self) -> (seeded: bool)
        ensures
            seeded == (self.reseed_rem > 0),
    {
        self.reseed_rem > 0
    }

    /// Mixes `self.key || hw_entropy` via SHA-256 into the new DRBG key,
    /// zeroizes scratch/hash state, preserves the monotonic `counter`, and
    /// resets `reseed_rem` to `DRBG_RESEED_INTERVAL`.
    #[inline(never)]
    pub fn reseed(&mut self, hw_entropy: &[u8; 32])
        ensures
            final(self).key@ == spec_sha256(old(self).key@ + hw_entropy@),
            final(self).counter == old(self).counter,
            final(self).reseed_rem == DRBG_RESEED_INTERVAL,
            final(self)._pad == old(self)._pad,
    {
        let mut mix = [0u8; 64];
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                forall|k: int| 0 <= k < i ==> #[trigger] mix@[k] == self.key@[k],
                forall|k: int| 0 <= k < i ==> mix@[32 + k] == hw_entropy@[k],
            decreases 32 - i,
        {
            mix[i] = self.key[i];
            mix[32 + i] = hw_entropy[i];
            i += 1;
        }
        proof {
            assert(mix@ =~= old(self).key@ + hw_entropy@);
        }

        let mut h = Sha256::new();
        h.update(&mix);
        let mut next_key = h.finalize();
        h.zeroize();
        zeroize_64(&mut mix);

        self.key = next_key;
        zeroize_32(&mut next_key);
        self.reseed_rem = DRBG_RESEED_INTERVAL;
    }

    /// Generates 32 pseudorandom bytes under domain-separation `tag` using
    /// constant-time ChaCha20 fast key erasure.
    ///
    /// Overwrites `self.key` with block bytes `0..32`, writes block bytes
    /// `32..64` into `out`, zeroizes the stack block buffer, increments
    /// `self.counter` (wrapping mod 2^64), and saturating-decrements
    /// `self.reseed_rem`. Returns `true` when `reseed_rem` reaches `0`.
    #[inline(never)]
    pub fn draw_32(&mut self, tag: &[u8; 8], out: &mut [u8; 32]) -> (needs_reseed: bool)
        ensures
            ({
                let blk = spec_drbg_block(old(self).key@, old(self).counter, tag@);
                final(self).key@ == blk.subrange(0, 32)
                    && final(out)@ == blk.subrange(32, 64)
                    && final(self).counter == spec_drbg_next_counter(old(self).counter)
                    && final(self).reseed_rem == (if old(self).reseed_rem > 0 {
                        (old(self).reseed_rem - 1) as u32
                    } else {
                        0u32
                    })
                    && final(self)._pad == old(self)._pad
                    && needs_reseed == (final(self).reseed_rem == 0)
            }),
    {
        let ctr = self.counter;
        let lo = (ctr & 0xffff_ffffu64) as u32;
        let block_ctr = (ctr >> 32u64) as u32;

        let mut nonce = [0u8; 12];
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8,
                forall|k: int| 0 <= k < i ==> nonce@[k] == tag@[k],
            decreases 8 - i,
        {
            nonce[i] = tag[i];
            i += 1;
        }
        write_u32_le(&mut nonce, 8, lo);
        proof {
            assert(nonce@ =~= spec_drbg_nonce(tag@, ctr));
        }

        self.counter = u64_add(ctr, 1);

        let mut block = chacha20_block(&self.key, block_ctr, &nonce);

        let mut j: usize = 0;
        while j < 32
            invariant
                0 <= j <= 32,
                block@ == spec_drbg_block(old(self).key@, old(self).counter, tag@),
                forall|k: int| 0 <= k < j ==> #[trigger] self.key@[k] == block@[k],
            decreases 32 - j,
        {
            self.key[j] = block[j];
            j += 1;
        }

        let mut m: usize = 0;
        while m < 32
            invariant
                0 <= m <= 32,
                block@ == spec_drbg_block(old(self).key@, old(self).counter, tag@),
                forall|k: int| 0 <= k < 32 ==> #[trigger] self.key@[k] == block@[k],
                forall|k: int| 0 <= k < m ==> out@[k] == block@[32 + k],
            decreases 32 - m,
        {
            out[m] = block[32 + m];
            m += 1;
        }

        zeroize_64(&mut block);

        let new_rem = if self.reseed_rem > 0 {
            self.reseed_rem - 1
        } else {
            0
        };
        self.reseed_rem = new_rem;

        proof {
            let blk = spec_drbg_block(old(self).key@, old(self).counter, tag@);
            assert(final(self).key@ =~= blk.subrange(0, 32));
            assert(final(out)@ =~= blk.subrange(32, 64));
        }

        new_rem == 0
    }

    /// Zeroizes the secret DRBG key via volatile writes and resets all metadata.
    #[inline(never)]
    pub fn zeroize(&mut self)
        ensures
            forall|k: int| 0 <= k < 32 ==> final(self).key@[k] == 0u8,
            final(self).counter == 0,
            final(self).reseed_rem == 0,
            final(self)._pad == 0,
    {
        zeroize_32(&mut self.key);
        self.counter = 0;
        self.reseed_rem = 0;
        self._pad = 0;
    }
}

} // verus!

#[cfg(not(verus_only))]
const _: () = {
    assert!(core::mem::size_of::<FastKeyErasureDrbg>() == 48);
    assert!(core::mem::offset_of!(FastKeyErasureDrbg, key) == 0x00);
    assert!(core::mem::offset_of!(FastKeyErasureDrbg, counter) == 0x20);
    assert!(core::mem::offset_of!(FastKeyErasureDrbg, reseed_rem) == 0x28);
    assert!(core::mem::offset_of!(FastKeyErasureDrbg, _pad) == 0x2c);
};
