//! Transparent `Secret<T>` and `Pub<T>` wrapper types for Verus-verified secrecy boundaries.
//!
//! `Secret<T>` intentionally omits `PartialEq`/`Eq` so non-constant-time `==` cannot be used
//! on secret values. Both types are `#[repr(transparent)]` with zero runtime overhead.

use vstd::prelude::*;

use crate::aead::zeroize_32;
use crate::p384::zeroize_u8_48;

verus! {

/// Secret-typed wrapper. Intentionally omits `PartialEq`/`Eq`.
#[verifier::allow(autoderive_clone_without_spec)]
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Secret<T>(pub(crate) T);

impl<T> Secret<T> {
    #[inline(always)]
    pub const fn new(val: T) -> (s: Self)
        ensures
            s.view() == val,
    {
        Secret(val)
    }

    pub closed spec fn view(&self) -> T {
        self.0
    }

    #[inline(always)]
    pub fn expose(&self) -> (r: &T)
        ensures
            *r == self.view(),
    {
        &self.0
    }

    #[inline(always)]
    pub fn set(&mut self, val: T)
        ensures
            final(self).view() == val,
    {
        self.0 = val;
    }

    #[inline(always)]
    pub fn into_inner(self) -> (v: T)
        ensures
            v == self.view(),
    {
        self.0
    }
}

/// Zeroize a `Secret<[u8; 32]>` in place.
#[inline(always)]
pub fn zeroize_secret_32(s: &mut Secret<[u8; 32]>)
    ensures
        final(s).view()@ == seq![0u8; 32],
{
    zeroize_32(&mut s.0);
}

/// Zeroize a `Secret<[u8; 48]>` in place.
#[inline(always)]
pub fn zeroize_secret_48(s: &mut Secret<[u8; 48]>)
    ensures
        final(s).view()@ == seq![0u8; 48],
{
    zeroize_u8_48(&mut s.0);
}

/// Zeroize a `Secret<[u8; 64]>` in place.
#[inline(always)]
pub fn zeroize_secret_64(s: &mut Secret<[u8; 64]>)
    ensures
        final(s).view()@ == seq![0u8; 64],
{
    crate::aead::zeroize_64(&mut s.0);
    proof {
        assert(final(s).view()@ =~= seq![0u8; 64]);
    }
}

/// Zeroize an `Option<Secret<[u8; 32]>>` or `Option<Secret<[u8; 64]>>` in place before clearing.
pub use crate::primitives::{zeroize_opt_secret_32, zeroize_opt_secret_64};

/// Public-typed wrapper.
#[verifier::allow(autoderive_clone_without_spec)]
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Pub<T>(pub T);

impl<T> Pub<T> {
    #[inline(always)]
    pub const fn new(val: T) -> (p: Self)
        ensures
            p.view() == val,
    {
        Pub(val)
    }

    pub closed spec fn view(&self) -> T {
        self.0
    }

    #[inline(always)]
    pub fn get(&self) -> (r: &T)
        ensures
            *r == self.view(),
    {
        &self.0
    }

    #[inline(always)]
    pub fn into_inner(self) -> (v: T)
        ensures
            v == self.view(),
    {
        self.0
    }
}

} // verus!
