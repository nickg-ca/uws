#![no_std]
#![forbid(unsafe_code)]

//! Verus-verified post-link `x86_64` machine-code functional equivalence proofs
//! for `uws`'s 13 Tier-3 `global_asm!` crypto kernels directly over `uws-x86-ct`.

#[cfg(verus_only)]
pub mod aes_ctr;
#[cfg(verus_only)]
pub mod aes_expand;
#[cfg(verus_only)]
pub mod aes_gcm_stitched;
#[cfg(verus_only)]
pub mod aes_gcm_stitched_frame;
#[cfg(verus_only)]
pub mod aes_gcm_stitched_isa;
#[cfg(verus_only)]
pub mod aes_gcm_stitched_steps;
#[cfg(verus_only)]
pub mod chacha20;
#[cfg(verus_only)]
pub mod decode_lemmas;
#[cfg(verus_only)]
pub mod exec_proof;
#[cfg(verus_only)]
pub mod ghash;
#[cfg(verus_only)]
pub mod keccak_x4;
pub mod kernel_bytes;
#[cfg(verus_only)]
pub mod mlkem_basemul;
#[cfg(verus_only)]
pub mod mlkem_invntt;
#[cfg(verus_only)]
pub mod mlkem_ntt;
#[cfg(verus_only)]
pub mod p384_math;
#[cfg(verus_only)]
pub mod p384_mont;
#[cfg(verus_only)]
pub mod poly1305;
#[cfg(verus_only)]
pub mod poly1305_avx2;
#[cfg(verus_only)]
pub mod poly1305_avx2_math;
#[cfg(verus_only)]
pub mod poly1305_math;
#[cfg(verus_only)]
pub mod simd_exec_aead;
#[cfg(verus_only)]
pub mod simd_exec_hs;
#[cfg(verus_only)]
pub mod x25519_math;
#[cfg(verus_only)]
pub mod x25519_mul;
#[cfg(verus_only)]
pub mod x25519_sq;
