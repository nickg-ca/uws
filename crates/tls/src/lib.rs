//! Verus-verified TLS 1.3 (RFC 8446) server record layer, handshake state machine,
//! and cryptographic primitives (`SHA-256`, `HMAC-SHA256`, `HKDF-SHA256`,
//! `ChaCha20-Poly1305`, `AES-128-GCM`, `X25519`, and `P-256 ECDSA`).
//!
//! Operates in `#![no_std]` with zero heap allocations and `#![deny(unsafe_code)]`.

#![no_std]
#![deny(unsafe_code)]
#![allow(unused_braces)]
#![allow(
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::implicit_saturating_add,
    clippy::len_zero,
    clippy::needless_lifetimes,
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::new_without_default,
    clippy::manual_rotate,
    clippy::int_plus_one,
    clippy::identity_op,
    clippy::erasing_op,
    clippy::needless_range_loop,
    clippy::manual_memcpy,
    clippy::unreadable_literal,
    clippy::manual_is_multiple_of,
    clippy::manual_clamp,
    clippy::let_and_return,
    clippy::manual_map
)]

pub mod aead;
pub mod drbg;
pub mod hmac_sha384;
pub mod keccak;
pub mod key_vault;
pub mod math;
pub mod mlkem;
pub mod p256;
pub mod p384;
pub mod primitives;
pub mod secret;
pub mod sha256;
pub mod sha384;
pub mod simd_aead;
pub mod simd_hs;
pub mod x25519;
pub mod x509;

pub mod client_hello;
pub mod client_hs;
pub mod record;
pub mod server_hs;
pub mod ticket;

pub use drbg::{DRBG_RESEED_INTERVAL, FastKeyErasureDrbg};
pub use key_vault::{LongTermKeyVault, SessionKeyVault};
pub use primitives::{set_tls_simd_caps, tls_simd_caps};
pub use secret::{Pub, Secret};

use vstd::prelude::*;

verus! {

pub const TLS_CONTENT_CHANGE_CIPHER_SPEC: u8 = 0x14;
pub const TLS_CONTENT_ALERT: u8 = 0x15;
pub const TLS_CONTENT_HANDSHAKE: u8 = 0x16;
pub const TLS_CONTENT_APPLICATION_DATA: u8 = 0x17;

pub const TLS_HS_CLIENT_HELLO: u8 = 1;
pub const TLS_HS_SERVER_HELLO: u8 = 2;
pub const TLS_HS_NEW_SESSION_TICKET: u8 = 4;
pub const TLS_HS_ENCRYPTED_EXTENSIONS: u8 = 8;
pub const TLS_HS_CERTIFICATE: u8 = 11;
pub const TLS_HS_CERTIFICATE_VERIFY: u8 = 15;
pub const TLS_HS_FINISHED: u8 = 20;

pub const TLS_EXT_PRE_SHARED_KEY: u16 = 0x0029;
pub const TLS_EXT_SUPPORTED_VERSIONS: u16 = 0x002b;
pub const TLS_EXT_PSK_KEY_EXCHANGE_MODES: u16 = 0x002d;
pub const TLS_EXT_SIGNATURE_ALGORITHMS: u16 = 0x000d;
pub const TLS_EXT_ALPN: u16 = 0x0010;
pub const TLS_EXT_KEY_SHARE: u16 = 0x0033;
pub const TLS_GROUP_X25519: u16 = 0x001d;
pub const TLS_GROUP_X25519MLKEM768: u16 = 0x11ec;
pub const TLS_PSK_DHE_KE: u8 = 0x01;

pub const TLS_SIG_ECDSA_SECP256R1_SHA256: u16 = 0x0403;
pub const TLS_SIG_ECDSA_SECP384R1_SHA384: u16 = 0x0503;

pub const TLS_ALERT_LEVEL_FATAL: u8 = 2;
pub const TLS_ALERT_HANDSHAKE_FAILURE: u8 = 40;
pub const TLS_ALERT_ILLEGAL_PARAMETER: u8 = 47;
pub const TLS_ALERT_DECRYPT_ERROR: u8 = 51;
pub const TLS_ALERT_MISSING_EXTENSION: u8 = 109;

pub const TLS_CERT_KEY_P384: u8 = 1;

pub const STATELESS_TICKET_LEN: usize = 70;
pub const DEFAULT_TICKET_LIFETIME_SECS: u32 = 21_600;
pub const MAX_CERT_CHAIN_BYTES: usize = 6144;

pub open spec fn spec_ticket_aad() -> Seq<u8> {
    seq![
        0x75u8, 0x77, 0x73, 0x2d, 0x74, 0x6c, 0x73, 0x31,
        0x33, 0x2d, 0x6e, 0x73, 0x74, 0x2d, 0x76, 0x31,
    ]
}

/// `"uws-tls13-nst-v1"` domain-separation AAD for stateless TLS 1.3 tickets.
#[inline]
pub fn ticket_aad() -> (aad: [u8; 16])
    ensures
        aad@ == spec_ticket_aad(),
{
    let aad: [u8; 16] = [
        0x75, 0x77, 0x73, 0x2d, 0x74, 0x6c, 0x73, 0x31,
        0x33, 0x2d, 0x6e, 0x73, 0x74, 0x2d, 0x76, 0x31,
    ];
    proof {
        assert(aad@ =~= spec_ticket_aad());
    }
    aad
}

#[inline]
pub fn read_u16_be(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        r == (((b@[off as int] as u16) << 8u16) | (b@[(off + 1) as int] as u16)),
        r as int == (b@[off as int] as int) * 256 + (b@[(off + 1) as int] as int),
{
    proof {
        let hi = b@[off as int];
        let lo = b@[(off + 1) as int];
        assert(((((hi as u16) << 8u16) | (lo as u16)) as int) == (hi as int) * 256 + (lo as int)) by (bit_vector);
    }
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

#[inline]
pub fn write_u16_be(b: &mut [u8], off: usize, v: u16)
    requires
        off + 2 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == (((v >> 8u16) & 0xffu16) as u8),
        final(b)@[(off + 1) as int] == ((v & 0xffu16) as u8),
        forall|k: int|
            0 <= k < final(b)@.len() && (k < off || k >= off + 2)
                ==> final(b)@[k] == old(b)@[k],
{
    b[off] = ((v >> 8) & 0xff) as u8;
    b[off + 1] = (v & 0xff) as u8;
}

#[inline]
pub fn read_u24_be(b: &[u8], off: usize) -> (r: usize)
    requires
        off + 3 <= b@.len(),
    ensures
        r <= 0xff_ffff,
        r as int == (b@[off as int] as int) * 65536 + (b@[(off + 1) as int] as int) * 256 + (b@[(off + 2) as int] as int),
{
    let b0 = b[off] as usize;
    let b1 = b[off + 1] as usize;
    let b2 = b[off + 2] as usize;
    assert(((b0 << 16) | (b1 << 8) | b2) <= 0xff_ffffusize
        && ((b0 << 16) | (b1 << 8) | b2) == add(add(mul(b0, 65536usize), mul(b1, 256usize)), b2)) by (bit_vector)
        requires
            b0 <= 255usize,
            b1 <= 255usize,
            b2 <= 255usize,
    ;
    (b0 << 16) | (b1 << 8) | b2
}


} // verus!

pub use client_hello::*;
pub use client_hs::*;
pub use record::*;
#[cfg(test)]
pub(crate) use server_hs::build_server_certificate_verify;
pub use server_hs::*;
pub use sha384::*;
pub use ticket::*;

#[cfg(test)]
mod tests;
