//! Branchless constant-time primitives and slice copy helper.

use vstd::prelude::*;

verus! {

// ===========================================================================
// 0. Branchless Constant-Time Primitives
// ===========================================================================

#[inline]
pub fn ct_eq_u8(a: u8, b: u8) -> (r: u8)
    ensures
        r == if a == b { 1u8 } else { 0u8 },
{
    let x: u16 = (a ^ b) as u16;
    let diff: u16 = 0x100u16 - x;
    #[cfg_attr(verus_only, verifier::truncate)]
    let out = (diff >> 8u16) as u8;
    assert(out == if a == b { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            x == ((a ^ b) as u16),
            diff == (0x100u16 - x) as u16,
            out == ((diff >> 8u16) as u8),
    ;
    out
}

#[inline]
pub fn ct_lt_u8(a: u8, b: u8) -> (r: u8)
    ensures
        r == if a < b { 1u8 } else { 0u8 },
{
    let d: u16 = 0x100u16 + (a as u16) - (b as u16);
    #[cfg_attr(verus_only, verifier::truncate)]
    let hi = (d >> 8u16) as u8;
    assert((hi == 0u8 && a < b) || (hi == 1u8 && a >= b)) by (bit_vector)
        requires
            d == ((0x100u16 + (a as u16) - (b as u16)) as u16),
            hi == ((d >> 8u16) as u8),
    ;
    1u8 - hi
}

#[inline]
pub fn ct_eq_u16(a: u16, b: u16) -> (r: u8)
    ensures
        r == if a == b { 1u8 } else { 0u8 },
{
    let x: u32 = (a ^ b) as u32;
    let diff: u32 = 0x1_0000u32 - x;
    #[cfg_attr(verus_only, verifier::truncate)]
    let out = (diff >> 16u32) as u8;
    assert(out == if a == b { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            x == ((a ^ b) as u32),
            diff == ((0x1_0000u32 - x) as u32),
            out == ((diff >> 16u32) as u8),
    ;
    out
}

#[inline]
pub fn ct_lt_u16(a: u16, b: u16) -> (r: u8)
    ensures
        r == if a < b { 1u8 } else { 0u8 },
{
    let d: u32 = 0x1_0000u32 + (a as u32) - (b as u32);
    #[cfg_attr(verus_only, verifier::truncate)]
    let hi = (d >> 16u32) as u8;
    assert((hi == 0u8 && a < b) || (hi == 1u8 && a >= b)) by (bit_vector)
        requires
            d == ((0x1_0000u32 + (a as u32) - (b as u32)) as u32),
            hi == ((d >> 16u32) as u8),
    ;
    1u8 - hi
}

#[inline]
pub fn ct_eq_usize(a: usize, b: usize) -> (r: u8)
    requires
        a <= 0x00ff_ffffusize,
        b <= 0x00ff_ffffusize,
    ensures
        r == if a == b { 1u8 } else { 0u8 },
{
    let a32 = a as u32;
    let b32 = b as u32;
    let x: u32 = a32 ^ b32;
    assert(x <= 0x00ff_ffffu32) by (bit_vector)
        requires
            a32 <= 0x00ff_ffffu32,
            b32 <= 0x00ff_ffffu32,
            x == (a32 ^ b32),
    ;
    let diff: u32 = 0x0100_0000u32 - x;
    #[cfg_attr(verus_only, verifier::truncate)]
    let out = (diff >> 24u32) as u8;
    assert(out == if a32 == b32 { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            a32 <= 0x00ff_ffffu32,
            b32 <= 0x00ff_ffffu32,
            x == (a32 ^ b32),
            diff == ((0x0100_0000u32 - x) as u32),
            out == ((diff >> 24u32) as u8),
    ;
    out
}

#[inline]
pub fn ct_lt_usize(a: usize, b: usize) -> (r: u8)
    requires
        a <= 0xffff_ffffusize,
        b <= 0xffff_ffffusize,
    ensures
        r == if a < b { 1u8 } else { 0u8 },
{
    let a64 = a as u64;
    let b64 = b as u64;
    let d: u64 = 0x1_0000_0000u64 + a64 - b64;
    #[cfg_attr(verus_only, verifier::truncate)]
    let hi = (d >> 32u64) as u8;
    assert((hi == 0u8 && a64 < b64) || (hi == 1u8 && a64 >= b64)) by (bit_vector)
        requires
            a64 <= 0xffff_ffffu64,
            b64 <= 0xffff_ffffu64,
            d == ((0x1_0000_0000u64 + a64 - b64) as u64),
            hi == ((d >> 32u64) as u8),
    ;
    1u8 - hi
}

#[inline]
pub fn ct_select_u8(a: u8, b: u8, sel: u8) -> (r: u8)
    requires
        sel <= 1u8,
    ensures
        r == if sel == 1u8 { b } else { a },
{
    // CT: prevent branch on secret mask/selection.
    let mask: u8 = uws_tls::aead::ct_barrier_u8(0xffu8 * sel);
    let out: u8 = a ^ (mask & (a ^ b));
    assert(out == if sel == 1u8 { b } else { a }) by (bit_vector)
        requires
            sel <= 1u8,
            mask == (0xffu8 * sel) as u8,
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

#[inline]
pub fn ct_select_u16(a: u16, b: u16, sel: u8) -> (r: u16)
    requires
        sel <= 1u8,
    ensures
        r == if sel == 1u8 { b } else { a },
{
    // CT: prevent branch on secret mask/selection.
    let mask64: u64 = uws_tls::aead::ct_barrier_u64(0xffffu64 * (sel as u64));
    #[cfg_attr(verus_only, verifier::truncate)]
    let mask: u16 = mask64 as u16;
    let out: u16 = a ^ (mask & (a ^ b));
    assert(out == if sel == 1u8 { b } else { a }) by (bit_vector)
        requires
            sel <= 1u8,
            mask64 == (0xffffu64 * (sel as u64)) as u64,
            mask == (mask64 as u16),
            out == (a ^ (mask & (a ^ b))),
    ;
    out
}

#[inline]
pub fn ct_select_usize(a: usize, b: usize, sel: u8) -> (r: usize)
    requires
        sel <= 1u8,
        a <= 0xffff_ffffusize,
        b <= 0xffff_ffffusize,
    ensures
        r == if sel == 1u8 { b } else { a },
{
    let a64 = a as u64;
    let b64 = b as u64;
    // CT: prevent branch on secret mask/selection.
    let mask: u64 = uws_tls::aead::ct_barrier_u64(0xffff_ffff_ffff_ffffu64 * (sel as u64));
    let out_u64: u64 = a64 ^ (mask & (a64 ^ b64));
    assert(out_u64 == if sel == 1u8 { b64 } else { a64 }) by (bit_vector)
        requires
            sel <= 1u8,
            mask == (0xffff_ffff_ffff_ffffu64 * (sel as u64)) as u64,
            out_u64 == (a64 ^ (mask & (a64 ^ b64))),
    ;
    out_u64 as usize
}

/// Branchless conjunction of 0/1 flags without short-circuit branching.
#[inline]
pub fn ct_and_bool(a: bool, b: bool) -> (r: bool)
    ensures
        r == (a && b),
{
    let au: u8 = a as u8;
    let bu: u8 = b as u8;
    let prod = (au & bu) as u8;
    assert(prod == if a && b { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            au == if a { 1u8 } else { 0u8 },
            bu == if b { 1u8 } else { 0u8 },
            prod == (au & bu),
    ;
    prod != 0
}

#[inline]
pub fn ct_and1(a: u8, b: u8) -> (r: u8)
    requires
        a <= 1u8,
        b <= 1u8,
    ensures
        r <= 1u8,
        r == if a == 1u8 && b == 1u8 { 1u8 } else { 0u8 },
{
    let out = a & b;
    assert(out <= 1u8 && out == if a == 1u8 && b == 1u8 { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            a <= 1u8,
            b <= 1u8,
            out == (a & b),
    ;
    out
}

#[inline]
pub fn ct_or1(a: u8, b: u8) -> (r: u8)
    requires
        a <= 1u8,
        b <= 1u8,
    ensures
        r <= 1u8,
        r == if a == 1u8 || b == 1u8 { 1u8 } else { 0u8 },
{
    let out = a | b;
    assert(out <= 1u8 && out == if a == 1u8 || b == 1u8 { 1u8 } else { 0u8 }) by (bit_vector)
        requires
            a <= 1u8,
            b <= 1u8,
            out == (a | b),
    ;
    out
}

#[inline]
pub fn ct_not1(a: u8) -> (r: u8)
    requires
        a <= 1u8,
    ensures
        r <= 1u8,
        r == 1u8 - a,
{
    1u8 - a
}

#[inline]
pub fn ct_in_range_u8(ch: u8, lo: u8, hi_incl: u8) -> (r: u8)
    ensures
        r <= 1u8,
        r == if lo <= ch && ch <= hi_incl { 1u8 } else { 0u8 },
{
    let ge_lo = 1u8 - ct_lt_u8(ch, lo);
    if hi_incl == 255u8 {
        ge_lo
    } else {
        ct_and1(ge_lo, ct_lt_u8(ch, hi_incl + 1u8))
    }
}

#[inline(never)]
pub(crate) fn copy_slice(dst: &mut [u8], pos: usize, src: &[u8]) -> (next: usize)
    requires
        pos + src@.len() <= old(dst)@.len(),
        old(dst)@.len() <= 16384,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        next == pos + src@.len(),
        forall|k: int| 0 <= k < pos ==> (#[trigger] final(dst)@[k]) == old(dst)@[k],
        forall|k: int| pos <= k < next ==> (#[trigger] final(dst)@[k]) == src@[k - (pos as int)],
        forall|k: int| next <= k < final(dst)@.len() ==> (#[trigger] final(dst)@[k]) == old(dst)@[k],
{
    let slen = src.len();
    let mut i: usize = 0;
    while i < slen
        invariant
            0 <= i <= slen,
            slen == src@.len(),
            pos + slen <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            dst@.len() <= 16384,
            forall|k: int| 0 <= k < pos ==> (#[trigger] dst@[k]) == old(dst)@[k],
            forall|k: int| pos <= k < pos + i ==> (#[trigger] dst@[k]) == src@[k - (pos as int)],
            forall|k: int| pos + slen <= k < dst@.len() ==> (#[trigger] dst@[k]) == old(dst)@[k],
        decreases slen - i,
    {
        dst[pos + i] = src[i];
        i += 1;
    }
    pos + slen
}

} // verus!
