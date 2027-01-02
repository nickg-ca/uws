//! `cargo xtask <command>`: build orchestration for uws.
//!
//! ```text
//! site      build the example site      examples/lorem -> build/site
//! content   build the content table     build/site     -> build/content.bin
//! kernel    build the UEFI kernel       -> build/esp/EFI/BOOT/BOOTX64.EFI
//! image     build GPT+ESP disk.raw and build/uws-gce-image.tar.gz for GCE
//! qemu      boot build/disk.raw in QEMU (x86_64 + OVMF + virtio-net)
//! verify    run Verus on every verified crate + BOOTX64.EFI CT proof gate
//! verify-ct      standalone BOOTX64.EFI x86_64 machine-code constant-time audit
//! verify-safety  standalone BOOTX64.EFI steady-state safety & CFI verification (alias: verify-m2)
//! verify-secrecy standalone BOOTX64.EFI policy & secrecy verifier (`--policy-only`; alias: verify-m3)
//! fuzz      adversarial state-machine attack suite & structure-aware fuzzer
//! test-e2e  run 9-scenario QEMU E2E suite (Secret Manager UWSTLS02, IPv6, SMP, --pod-vault)
//! ci        host tests + fuzz gate + verify + headless modern & legacy QEMU boot + E2E ACME/SM suite
//! bench     release host microbenchmarks (handshakes, keep-alive, 1,338 B / 16,238 B bulk AEAD)
//!
//! flags: --release        optimised kernel
//!        --test           (qemu) headless with timeout; succeed iff the kernel reports success
//!        --legacy-virtio  (qemu) force legacy I/O virtio-net-pci (`disable-modern=on`)
//!        --scalar-cpu     (qemu) boot with baseline `qemu64,+rdrand,+rdseed,+smep,+smap` (no AVX2/AES-NI)
//!        --smp=N          (qemu) vCPU count (default 1; enables `-smp N` + `mq=on,vectors=2*N+2` when N > 1)
//!        --pod-vault      (kernel/image/qemu/verify-m2/verify-m3) enable `--features pod-vault` MMU key-vault split
//!        --policy-only    (verify-m3) enforce & print M3-B policy gate without M3-C bundle synthesis
//!        --iters=N        (fuzz) total adversarial inputs to run
//!        --seed=S         (fuzz) deterministic PRNG seed (decimal or 0x hex)
//! env:   UWS_OVMF    path to OVMF/edk2 x86_64 firmware (auto-detected otherwise)
//!        UWS_SITE    site source dir (default examples/lorem)
//! ```

mod authenticode;
mod bench;
mod build;
mod config;
mod ct_concrete;
mod disk;
mod fuzz;
mod model_checks;
mod qemu;
mod util;
mod verify;

use std::process::ExitCode;
use std::{env, fs};

use bench::bench;
use build::{image, kernel};
use config::{content, site};
use qemu::qemu;
use verify::{ci, test_e2e, verify, verify_ct, verify_m2, verify_m3};

pub(crate) use uws_ct_dag::pe::{
    PeSections, extract_pe32_plus_sections, find_crate_symbol, find_tls_symbol, format_rip_symbol,
    parse_lld_map_symbols_checked, read_le_u16, read_le_u32,
};

pub(crate) use disk::write_gpt_fat16_disk;
pub(crate) use qemu::{QEMU_SUCCESS_STATUS, qemu_base_command};
pub(crate) use util::alloc_boxed_net_state;
pub(crate) use util::build_dir;
#[cfg(test)]
pub(crate) use util::target_dir;

/// Crates whose `[package.metadata.verus] verify = true` must pass Verus.
pub(crate) const VERIFIED_CRATES: &[&str] = &[
    "crates/content-format",
    "crates/http",
    "crates/mmu",
    "crates/net",
    "crates/tls",
    "crates/gcp-codecs",
    "crates/x86-ct",
];
pub(crate) const KERNEL_TARGET: &str = "x86_64-unknown-uefi";

type Result<T = ()> = std::result::Result<T, String>;

#[derive(Default)]
struct Opts {
    release: bool,
    test: bool,
    legacy_virtio: bool,
    scalar_cpu: bool,
    pod_vault: bool,
    #[allow(dead_code)]
    force: bool,
    staging: bool,
    policy_only: bool,
    #[allow(dead_code)]
    no_cache: bool,
    only: Option<String>,
    iters: Option<usize>,
    seed: Option<u64>,
    smp: Option<usize>,
}

fn parse_seed_arg(s: &str) -> Result<u64> {
    if s.eq_ignore_ascii_case("random") {
        use std::io::Read;
        let mut buf = [0u8; 8];
        fs::File::open("/dev/urandom")
            .and_then(|mut f| f.read_exact(&mut buf))
            .map_err(|e| format!("read /dev/urandom for --seed=random: {e}"))?;
        let v = u64::from_le_bytes(buf);
        Ok(if v == 0 { 1 } else { v })
    } else if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex integer `{s}`: {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid integer `{s}`: {e}"))
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let iters = match args
        .iter()
        .find_map(|a| a.strip_prefix("--iters="))
        .map(|v| {
            v.parse::<usize>()
                .map_err(|e| format!("invalid --iters={v}: {e}"))
        })
        .transpose()
    {
        Ok(v) => v,
        Err(e) => {
            eprintln!("xtask: error: {e}");
            return ExitCode::from(2);
        }
    };
    let seed = match args
        .iter()
        .find_map(|a| a.strip_prefix("--seed="))
        .map(parse_seed_arg)
        .transpose()
    {
        Ok(v) => v,
        Err(e) => {
            eprintln!("xtask: error: {e}");
            return ExitCode::from(2);
        }
    };
    let no_cache = args.iter().any(|a| a == "--no-cache");
    if no_cache {
        // SAFETY: single-threaded process startup before spawning any worker threads.
        unsafe {
            env::set_var("UWS_NO_CERT_CACHE", "1");
        }
    }
    let only = args
        .iter()
        .find_map(|a| a.strip_prefix("--only=").map(str::to_string))
        .or_else(|| {
            args.windows(2)
                .find(|w| w[0] == "--only")
                .map(|w| w[1].clone())
        });
    let smp = match args
        .iter()
        .find_map(|a| a.strip_prefix("--smp=").map(str::to_string))
        .or_else(|| {
            args.windows(2)
                .find(|w| w[0] == "--smp")
                .map(|w| w[1].clone())
        })
        .map(|v| {
            let n = v
                .parse::<usize>()
                .map_err(|e| format!("invalid --smp={v}: {e}"))?;
            if n == 0 || n > 64 {
                return Err(format!("invalid --smp={n}: expected 1..=64"));
            }
            Ok(n)
        })
        .transpose()
    {
        Ok(v) => v,
        Err(e) => {
            eprintln!("xtask: error: {e}");
            return ExitCode::from(2);
        }
    };
    let opts = Opts {
        release: args.iter().any(|a| a == "--release"),
        test: args.iter().any(|a| a == "--test"),
        legacy_virtio: args.iter().any(|a| a == "--legacy-virtio"),
        scalar_cpu: args.iter().any(|a| a == "--scalar-cpu"),
        pod_vault: args.iter().any(|a| a == "--pod-vault"),
        force: args.iter().any(|a| a == "--force"),
        staging: args.iter().any(|a| a == "--staging"),
        policy_only: args.iter().any(|a| a == "--policy-only"),
        no_cache,
        only,
        iters,
        seed,
        smp,
    };
    let cmd = args
        .iter()
        .enumerate()
        .find(|(i, a)| {
            !a.starts_with("--")
                && (*i == 0 || (args[*i - 1] != "--only" && args[*i - 1] != "--smp"))
        })
        .map(|(_, a)| a.as_str());
    let result = match cmd {
        Some("site") => site(),
        Some("content") => content(),
        Some("kernel") => kernel(&opts, false, false).map(|_| ()),
        Some("image") => image(&opts, false).map(|_| ()),
        Some("qemu") => qemu(&opts),
        Some("verify") => verify(),
        Some("verify-ct") => verify_ct(),
        Some("verify-m2" | "verify-safety") => verify_m2(&args),
        Some("verify-m3" | "verify-secrecy") => verify_m3(&opts),
        Some("fuzz") => {
            let default_iters = if cfg!(debug_assertions) {
                60_000
            } else {
                1_200_000
            };
            fuzz::run_fuzz_campaign(
                opts.iters.unwrap_or(default_iters),
                opts.seed.unwrap_or(0x5557_535f_4655_5a5a),
                false,
            )
        }
        Some("ci") => ci(&args),
        Some("test-e2e") => test_e2e(),
        Some("bench") => bench(),
        _ => {
            eprintln!(
                "usage: cargo xtask <site|content|kernel|image|qemu|verify|verify-ct|verify-safety|verify-secrecy|verify-m2|verify-m3|fuzz|test-e2e|ci|bench> [--release] [--test] [--legacy-virtio] [--smp=N] [--pod-vault] [--policy-only] [--force] [--staging] [--iters=N] [--seed=S]"
            );
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("xtask: error: {e}");
            ExitCode::FAILURE
        }
    }
}
