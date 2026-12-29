//! Consolidated TCB primitive wrappers for `uws-tls`.
//!
//! All 20 core `#[verifier::external_body]` primitive wrappers in `uws-tls` live in this
//! single auditable module:
//! - 6 `core::hint::black_box` compiler barriers (`ct_barrier_*`, `ct_release_*`).
//! - 13 `core::ptr::write_volatile` zeroization barriers (`observe_zeroized_*`,
//!   `zeroize_opt_secret_*`).
//! - 1 boot-probed public SIMD capability read (`tls_simd_caps`).
//!
//! Hardware SIMD/wide-MUL `#[verifier::external_body]` leaf kernels live strictly in
//! `crates/tls/src/simd_aead.rs` (5) and `crates/tls/src/simd_hs.rs` (7). Every other
//! module in `crates/tls` has zero `external_body` items and zero `unsafe` code;
//! `#[allow(unsafe_code)]` is scoped strictly to the volatile zeroization loops below
//! while the crate root enforces `#![deny(unsafe_code)]`.

use crate::secret::Secret;
use vstd::prelude::*;

verus! {

/// Opaque compiler value barrier preventing LLVM from turning branchless bitwise
/// masks back into conditional branches (`jcc`) or secret-dependent pointer `cmov`s.
#[verifier::external_body]
#[inline(always)]
pub fn ct_barrier_u8(v: u8) -> (out: u8)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

/// Opaque 32-bit compiler value barrier preventing LLVM from rewriting bitwise
/// value selection (`ct_select_u32`) into conditional branches or pointer `cmov`s.
#[verifier::external_body]
#[inline(always)]
pub fn ct_barrier_u32(v: u32) -> (out: u32)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

/// Opaque 64-bit compiler value barrier.
#[verifier::external_body]
#[inline(always)]
pub fn ct_barrier_u64(v: u64) -> (out: u64)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

/// Hardware-contract release barrier for a boolean validity/control outcome (`RP-*`).
#[verifier::external_body]
#[inline(never)]
pub fn ct_release_bool(v: bool) -> (out: bool)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

/// Hardware-contract release barrier for a length / index value (`RP-*`).
#[verifier::external_body]
#[inline(never)]
pub fn ct_release_usize(v: usize) -> (out: usize)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

/// Hardware-contract release barrier marking an ordinary public slice (`RP-2` / `RP-2s`).
#[verifier::external_body]
#[inline(never)]
pub fn ct_release_slice(s: &[u8]) {
    let _ = core::hint::black_box((s.as_ptr(), s.len()));
}

/// Opaque slice volatile zeroization barrier preventing dead-store elimination.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_slice(buf: &mut [u8])
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < final(buf)@.len() ==> final(buf)@[k] == 0u8,
{
    let len = buf.len();
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < len {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8]` of length `len`, and `i < len`.
        // The empty `asm!` barrier prevents LLVM from unrolling with a `len & 7` / `len & 3`
        // prologue (which breaks `ct-explorer` loop-widening override tracking) while emitting
        // zero extra instructions and preserving volatile scrubbing.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
            core::arch::asm!("/* zeroize */", options(nostack, preserves_flags));
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_12(buf: &mut [u8; 12])
    ensures
        forall|k: int| 0 <= k < 12 ==> final(buf)@[k] == 0u8,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 12 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8; 12]`, and `i < 12`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_16(buf: &mut [u8; 16])
    ensures
        forall|k: int| 0 <= k < 16 ==> final(buf)@[k] == 0u8,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 16 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8; 16]`, and `i < 16`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_32(buf: &mut [u8; 32])
    ensures
        forall|k: int| 0 <= k < 32 ==> final(buf)@[k] == 0u8,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 32 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8; 32]`, and `i < 32`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_64(buf: &mut [u8; 64])
    ensures
        forall|k: int| 0 <= k < 64 ==> final(buf)@[k] == 0u8,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 64 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8; 64]`, and `i < 64`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_176(buf: &mut [u8; 176])
    ensures
        forall|k: int| 0 <= k < 176 ==> final(buf)@[k] == 0u8,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 176 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u8; 176]`, and `i < 176`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_u32_8(buf: &mut [u32; 8])
    ensures
        forall|k: int| 0 <= k < 8 ==> final(buf)@[k] == 0u32,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 8 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u32; 8]`, and `i < 8`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u32);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_u32_16(buf: &mut [u32; 16])
    ensures
        forall|k: int| 0 <= k < 16 ==> final(buf)@[k] == 0u32,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 16 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u32; 16]`, and `i < 16`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u32);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Opaque DCE barrier with volatile zeroization for a Keccak state.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_keccak_state(buf: &mut [u64; 25])
    ensures
        forall|k: int| 0 <= k < 25 ==> final(buf)@[k] == 0u64,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 25 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u64; 25]`, and `i < 25`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u64);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Opaque DCE barrier with volatile zeroization for an ML-KEM polynomial.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_poly(buf: &mut [u16; 256])
    ensures
        forall|k: int| 0 <= k < 256 ==> final(buf)@[k] == 0u16,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 256 {
        // SAFETY: `buf` is a valid, exclusively borrowed `[u16; 256]`, and `i < 256`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u16);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Opaque DCE barrier with volatile zeroization for an X25519 5-limb field element.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn observe_zeroized_fe51(buf: &mut [u64; 5])
    ensures
        forall|k: int| 0 <= k < 5 ==> final(buf)@[k] == 0u64,
{
    let ptr = buf.as_mut_ptr();
    let mut i: usize = 0;
    while i < 5 {
        // SAFETY: `buf` is a valid, exclusively borrowed `Fe51` (`[u64; 5]`), and `i < 5`.
        unsafe {
            core::ptr::write_volatile(ptr.add(i), 0u64);
        }
        i += 1;
    }
    let _ = ptr;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Zeroize an `Option<Secret<[u8; 32]>>` in place before clearing to `None`.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn zeroize_opt_secret_32(opt: &mut Option<Secret<[u8; 32]>>)
    ensures
        *final(opt) is None,
{
    if let Some(s) = opt.as_mut() {
        let ptr = s.0.as_mut_ptr();
        let mut i: usize = 0;
        while i < 32 {
            // SAFETY: `s` is an exclusively borrowed `Secret<[u8; 32]>` and `i < 32`.
            unsafe {
                core::ptr::write_volatile(ptr.add(i), 0u8);
            }
            i += 1;
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
    *opt = None;
}

/// Zeroize an `Option<Secret<[u8; 64]>>` in place before clearing to `None`.
#[verifier::external_body]
#[allow(unsafe_code)]
#[inline(always)]
pub fn zeroize_opt_secret_64(opt: &mut Option<Secret<[u8; 64]>>)
    ensures
        *final(opt) is None,
{
    if let Some(s) = opt.as_mut() {
        let ptr = s.0.as_mut_ptr();
        let mut i: usize = 0;
        while i < 64 {
            // SAFETY: `s` is an exclusively borrowed `Secret<[u8; 64]>` and `i < 64`.
            unsafe {
                core::ptr::write_volatile(ptr.add(i), 0u8);
            }
            i += 1;
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
    *opt = None;
}

/// Shared CPU SIMD/ISA capability bitmask flags (must match `uws-kernel::arch` and `simd_hs`).
pub const SIMD_CAP_PROBED: u64 = 1 << 0;
pub const SIMD_CAP_BMI2_ADX: u64 = 1 << 1;
pub const SIMD_CAP_AESNI_PCLMUL: u64 = 1 << 2;
pub const SIMD_CAP_AVX2: u64 = 1 << 3;

/// Read the boot-probed public CPU SIMD capability bitmask (`TLS_SIMD_CAPS`).
#[verifier::external_body]
#[inline(always)]
pub fn tls_simd_caps() -> (c: u64) {
    TLS_SIMD_CAPS.load(core::sync::atomic::Ordering::Relaxed)
}

} // verus!

/// Cached boot-probed public CPU SIMD capability bitmask mirrored from `uws-kernel::arch`.
/// Defaults to `0` (pure Verus-proved scalar crypto) until boot initialization runs.
#[used]
pub static TLS_SIMD_CAPS: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Install the boot-probed public CPU SIMD capability bitmask.
#[inline]
pub fn set_tls_simd_caps(caps: u64) {
    TLS_SIMD_CAPS.store(caps, core::sync::atomic::Ordering::Relaxed);
}
