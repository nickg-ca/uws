//! Embeds the content table produced by `uws-content-gen`.
//!
//! `UWS_CONTENT` points at the blob (set by `cargo xtask`). Without it an
//! empty-but-valid table is embedded so the kernel always builds.

use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo::rerun-if-env-changed=UWS_CONTENT");
    println!("cargo::rerun-if-env-changed=UWS_IPV6_PREFIX_LEN");
    if let Ok(raw) = env::var("UWS_IPV6_PREFIX_LEN") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let v: u8 = trimmed.parse().unwrap_or_else(|_| {
                panic!("UWS_IPV6_PREFIX_LEN must be an integer in 64..=128, got {trimmed:?}")
            });
            assert!(
                (64..=128).contains(&v),
                "UWS_IPV6_PREFIX_LEN must be in 64..=128, got {v}"
            );
        }
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("content.bin");
    match env::var_os("UWS_CONTENT") {
        Some(src) => {
            let src = PathBuf::from(src);
            println!("cargo::rerun-if-changed={}", src.display());
            fs::copy(&src, &out).unwrap_or_else(|e| panic!("copy {}: {e}", src.display()));
        }
        None => {
            // magic "UWSC", version 1, 0 entries, reserved 0
            let mut empty = Vec::new();
            empty.extend_from_slice(b"UWSC");
            empty.extend_from_slice(&1u32.to_le_bytes());
            empty.extend_from_slice(&0u32.to_le_bytes());
            empty.extend_from_slice(&0u32.to_le_bytes());
            fs::write(&out, empty).unwrap();
        }
    }
}
