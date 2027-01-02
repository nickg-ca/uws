use std::path::PathBuf;
use std::{env, fs};

use crate::authenticode::sign_and_verify_pe_authenticode;
use crate::config::{
    ACME_STAGING_HOST, cfg_var, content, resolve_origin_verify_token, validate_acme_secret_safety,
};
use crate::ct_concrete::verify_bootx64_machine_code_ct;
use crate::disk::{write_gpt_fat16_disk, write_oldgnu_tar_gz};
use crate::util::{build_dir, cargo, git_revision, run, target_dir};
use crate::verify::{verify_safety_binary, verify_secrecy_binary};
use crate::{KERNEL_TARGET, Opts, Result};

/// Build `CARGO_ENCODED_RUSTFLAGS` by preserving caller `CARGO_ENCODED_RUSTFLAGS` (or
/// whitespace-split `RUSTFLAGS`) and appending `extra` compiler arguments.
fn encoded_rustflags_with(extra: &[&str]) -> String {
    let mut flags: Vec<String> = match env::var("CARGO_ENCODED_RUSTFLAGS") {
        Ok(encoded) if !encoded.is_empty() => {
            encoded.split('\x1f').map(ToString::to_string).collect()
        }
        _ => match env::var("RUSTFLAGS") {
            Ok(raw) if !raw.is_empty() => raw.split_whitespace().map(ToString::to_string).collect(),
            _ => Vec::new(),
        },
    };
    flags.extend(extra.iter().map(|s| (*s).to_string()));
    flags.join("\x1f")
}

/// Build the kernel and stage it as `BOOTX64.EFI`. Returns the path to `BOOTX64.EFI`.
///
/// For release builds, this enforces the formal `x86_64` machine-code constant-time
/// proof gate (`uws-x86-ct`) on the linked PE32+ binary before staging `BOOTX64.EFI`.
pub(crate) fn kernel(opts: &Opts, qemu_exit: bool, verbose_ct: bool) -> Result<PathBuf> {
    let prod_secret_cfg = cfg_var("UWS_TLS_SECRET");
    let acme_host_cfg = if opts.staging {
        env::var("UWS_ACME_HOST")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| Some(ACME_STAGING_HOST.to_string()))
    } else {
        cfg_var("UWS_ACME_HOST")
    };
    let tls_secret_cfg = if opts.staging {
        env::var("UWS_TLS_SECRET")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| Some("uws-tls-staging".to_string()))
    } else {
        prod_secret_cfg.clone()
    };
    validate_acme_secret_safety(
        opts.staging,
        acme_host_cfg.as_deref(),
        tls_secret_cfg.as_deref(),
        prod_secret_cfg.as_deref(),
    )?;
    let is_staging_build = opts.staging || acme_host_cfg.as_deref() == Some(ACME_STAGING_HOST);

    content()?;
    fs::create_dir_all(build_dir()).map_err(|e| e.to_string())?;
    let profile = if opts.release { "release" } else { "debug" };
    let efi = target_dir()
        .join(KERNEL_TARGET)
        .join(profile)
        .join("uws-kernel.efi");
    let map_path = build_dir().join("uws-kernel.map");
    let _ = fs::remove_file(&map_path);
    let _ = fs::remove_file(&efi);

    let mut c = cargo();
    c.args(["rustc", "-p", "uws-kernel", "--target", KERNEL_TARGET])
        .env(
            "CARGO_ENCODED_RUSTFLAGS",
            encoded_rustflags_with(&["-C", "jump-tables=no"]),
        )
        .env("UWS_CONTENT", build_dir().join("content.bin"))
        .env("UWS_GIT_REV", git_revision())
        .env("UWS_ACME_STAGING", if is_staging_build { "1" } else { "0" });
    for k in [
        "UWS_DOMAIN",
        "UWS_GCP_PROJECT",
        "UWS_DNS_ZONE",
        "UWS_IPV6_PREFIX_LEN",
    ] {
        if let Some(v) = cfg_var(k) {
            c.env(k, v);
        }
    }
    if let Some(v) = resolve_origin_verify_token()? {
        c.env("UWS_ORIGIN_VERIFY_TOKEN", v);
    }
    if let Some(v) = tls_secret_cfg {
        c.env("UWS_TLS_SECRET", v);
    }
    if let Some(v) = acme_host_cfg {
        c.env("UWS_ACME_HOST", v);
    }
    if opts.release {
        c.arg("--release");
    }
    let mut features: Vec<&str> = Vec::new();
    if qemu_exit {
        features.push("qemu-exit");
    }
    if opts.pod_vault {
        features.push("pod-vault");
    }
    if cfg_var("UWS_ALLOW_PLAINTEXT_HTTP")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    {
        features.push("allow-plaintext-http");
    }
    if cfg_var("UWS_VERBOSE_SERIAL").is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true")) {
        features.push("verbose-serial");
    }
    if !features.is_empty() {
        c.args(["--features", &features.join(",")]);
    }
    c.args(["--", "-C", &format!("link-arg=/MAP:{}", map_path.display())]);
    run(&mut c)?;

    let boot = build_dir().join("esp/EFI/BOOT");
    fs::create_dir_all(&boot).map_err(|e| e.to_string())?;
    let boot_efi = boot.join("BOOTX64.EFI");
    sign_and_verify_pe_authenticode(&efi, &boot_efi)?;
    eprintln!(
        "xtask: signed & verified Secure Boot PE32+ Authenticode kernel at {}",
        boot_efi.display()
    );

    if opts.release
        && let Err(e) = verify_bootx64_machine_code_ct(&boot_efi, &map_path, verbose_ct)
    {
        let _ = fs::remove_file(&boot_efi);
        return Err(e);
    }
    Ok(boot_efi)
}

/// Public dummy `X-Origin-Verify` token used only by local QEMU test scripts.
/// Production GCE image builds (`UWS_GCP_PROJECT` set) fail closed if this value is used.
pub(crate) const PUBLIC_TEST_ORIGIN_VERIFY_TOKEN: &str =
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// Enforce production-image safety guards when `UWS_GCP_PROJECT` is configured.
///
/// Local/test builds with `UWS_GCP_PROJECT` unset are allowed to proceed without a real domain
/// or production token, and skip packaging `build/uws-gce-image.tar.gz`.
fn validate_production_image_config(
    gcp_project: Option<&str>,
    domain: Option<&str>,
    origin_verify_token: Option<&str>,
) -> Result<()> {
    let is_gce_build = gcp_project.is_some_and(|s| !s.trim().is_empty());
    if !is_gce_build {
        return Ok(());
    }
    match domain.map(str::trim) {
        None | Some("") | Some("example.com") => {
            return Err(
                "refusing to build GCE image tarball: UWS_DOMAIN must be set to a real domain (not unset, empty, or \"example.com\")"
                    .into(),
            );
        }
        Some(_) => {}
    }
    if origin_verify_token.map(str::trim) == Some(PUBLIC_TEST_ORIGIN_VERIFY_TOKEN) {
        return Err(
            "refusing to build GCE image tarball: UWS_ORIGIN_VERIFY_TOKEN equals the public QEMU test dummy token"
                .into(),
        );
    }
    Ok(())
}

/// Build a 1 GiB GPT + FAT16 EFI System Partition raw disk (`build/disk.raw`)
/// and, when `UWS_GCP_PROJECT` is set, package it into `build/uws-gce-image.tar.gz`
/// (oldgnu tar, 1 GiB multiple) for GCE import.
pub(crate) fn image(opts: &Opts, qemu_exit: bool) -> Result<PathBuf> {
    if !qemu_exit && !opts.release {
        return Err(
            "building deployable disk/GCE image requires --release (enforces BOOTX64.EFI machine-code constant-time proof gate)"
                .into(),
        );
    }
    let gcp_project = cfg_var("UWS_GCP_PROJECT");
    let is_gce_build = gcp_project.as_deref().is_some_and(|s| !s.trim().is_empty());
    if !qemu_exit && is_gce_build {
        let domain = cfg_var("UWS_DOMAIN");
        let token = resolve_origin_verify_token()?;
        validate_production_image_config(
            gcp_project.as_deref(),
            domain.as_deref(),
            token.as_deref(),
        )?;
    }

    let efi_path = kernel(opts, qemu_exit, false)?;
    if !qemu_exit {
        let map_path = build_dir().join("uws-kernel.map");
        if let Err(e) =
            verify_safety_binary(&efi_path, &map_path, false, opts.pod_vault).and_then(|()| {
                verify_secrecy_binary(&efi_path, &map_path, false, false, None, opts.pod_vault)
            })
        {
            let _ = fs::remove_file(&efi_path);
            return Err(e);
        }
    }
    let efi_bytes = fs::read(&efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let raw_path = build_dir().join("disk.raw");
    write_gpt_fat16_disk(&raw_path, &efi_bytes)?;

    if !qemu_exit {
        if is_gce_build {
            let tar_gz = build_dir().join("uws-gce-image.tar.gz");
            write_oldgnu_tar_gz(&tar_gz, &efi_bytes)?;
            eprintln!("xtask: packaged GCE image at {}", tar_gz.display());
        } else {
            eprintln!(
                "xtask: wrote local disk image build/disk.raw (UWS_GCP_PROJECT unset; skipped GCE tarball)"
            );
        }
    }
    Ok(raw_path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_production_image_config_guards() {
        // Local/test builds (UWS_GCP_PROJECT unset or empty) bypass GCE guards.
        assert!(validate_production_image_config(None, None, None).is_ok());
        assert!(
            validate_production_image_config(
                None,
                Some("example.com"),
                Some(PUBLIC_TEST_ORIGIN_VERIFY_TOKEN),
            )
            .is_ok()
        );
        assert!(
            validate_production_image_config(
                Some("  "),
                Some("example.com"),
                Some(PUBLIC_TEST_ORIGIN_VERIFY_TOKEN),
            )
            .is_ok()
        );

        // GCE builds reject unset/empty/placeholder UWS_DOMAIN.
        assert!(validate_production_image_config(Some("my-proj"), None, None).is_err());
        assert!(validate_production_image_config(Some("my-proj"), Some(""), None).is_err());
        assert!(
            validate_production_image_config(Some("my-proj"), Some("example.com"), None).is_err()
        );

        // GCE builds reject the public QEMU test dummy token.
        assert!(
            validate_production_image_config(
                Some("my-proj"),
                Some("real.invalid"),
                Some(PUBLIC_TEST_ORIGIN_VERIFY_TOKEN),
            )
            .is_err()
        );

        // Valid GCE build config passes (with or without origin-verify token).
        assert!(
            validate_production_image_config(Some("my-proj"), Some("real.invalid"), None).is_ok()
        );
        assert!(
            validate_production_image_config(
                Some("my-proj"),
                Some("real.invalid"),
                Some("abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789"),
            )
            .is_ok()
        );
    }
}
