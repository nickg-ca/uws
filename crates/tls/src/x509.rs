//! Verus-verified RSA-2048..4096 (`e = 65537`) PKCS#1 v1.5 & RSA-PSS verification,
//! strict structural RFC 5280 ASN.1 DER X.509v3 certificate chain & UTC validity verifier,
//! and TLS 1.3 `CertificateVerify` verifier.
//!
//! SHA-384 and NIST P-384 (`secp384r1`) live in [`crate::sha384`] and [`crate::p384`],
//! and are re-exported here for backwards compatibility.

pub mod chain;
pub mod der;
pub mod nonvac;
pub mod rsa;

pub use crate::p384::{verify_arith::*, verify_curve::*, verify_ecdsa::*, verify_group::*};
pub use crate::sha384::*;
pub use chain::*;
pub use der::*;
#[cfg(verus_only)]
pub use nonvac::*;
pub use rsa::*;
