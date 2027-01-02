use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;
use std::{env, fs, thread};

use crate::build::kernel;
use crate::qemu::{assert_qemu_selftest_markers, qemu, run_qemu_test_disk_with_device};
use crate::util::{build_dir, cargo, root, run, target_dir};
use crate::{
    KERNEL_TARGET, Opts, PeSections, Result, VERIFIED_CRATES, extract_pe32_plus_sections, fuzz,
    model_checks, parse_lld_map_symbols_checked,
};
use uws_ct_contracts::{boundaries, fault_handoff, secrecy_policy, steady_state};
use uws_ct_dag::pdb_lines;
use uws_ct_explorer::explorer;

fn verus_dir() -> Result<PathBuf> {
    let dir = env::var("VERUS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root().join(".tools/verus"));
    if dir.join("cargo-verus").exists() {
        Ok(dir)
    } else {
        Err(format!(
            "cargo-verus not found in {}; run scripts/install-verus.sh",
            dir.display()
        ))
    }
}

fn verus_num_threads() -> String {
    let n = thread::available_parallelism()
        .map(|v| v.get())
        .unwrap_or(1);
    // Verus defaults to `max(1, n - 1)`, which leaves 2-vCPU CI runners
    // single-threaded. Use all cores on small (<= 4 vCPU) machines.
    let threads = if n <= 4 { n } else { n - 1 };
    threads.max(1).to_string()
}

pub(crate) fn verify() -> Result {
    verify_inner(false, false, false)
}

fn verify_inner(skip_verus: bool, skip_m2: bool, skip_m3: bool) -> Result {
    if !skip_verus {
        let verus = verus_dir()?;
        let path = format!(
            "{}:{}",
            verus.display(),
            env::var("PATH").unwrap_or_default()
        );
        let threads = verus_num_threads();
        for krate in VERIFIED_CRATES {
            run(Command::new(verus.join("cargo-verus"))
                .args(["verus", "verify", "--", "--num-threads", &threads])
                .current_dir(root().join(krate))
                .env("PATH", &path))?;
        }
        // Verify `crates/asm-equiv` against `uws-tls` + `uws-x86-ct` specs via `verus focus`
        // (avoids re-verifying `uws-tls` and `uws-x86-ct` a second time).
        run(Command::new(verus.join("cargo-verus"))
            .args(["verus", "focus", "--", "--num-threads", &threads])
            .current_dir(root().join("crates/asm-equiv"))
            .env("PATH", &path))?;
    }
    // Enforce the post-link x86_64 machine-code constant-time proof gate on BOOTX64.EFI.
    kernel(
        &Opts {
            release: true,
            ..Opts::default()
        },
        false,
        false,
    )?;
    let boot_efi = build_dir().join("esp/EFI/BOOT/BOOTX64.EFI");
    let map_path = build_dir().join("uws-kernel.map");
    model_checks::verify_decoder_against_iced(&boot_efi, &map_path)?;
    model_checks::verify_proved_asm_kernels_match_efi(&boot_efi, &map_path)?;
    model_checks::verify_decoder_fuzz_against_iced(12_000, 0x5036_4953_415f_465a)?;
    model_checks::verify_semantics_against_qemu()?;
    model_checks::verify_simd_semantics_against_qemu()?;
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    model_checks::verify_semantics_on_native_x86_64()?;
    if !skip_m2 {
        verify_safety_binary(&boot_efi, &map_path, false, false)?;
    }
    if !skip_m3 {
        verify_secrecy_binary(&boot_efi, &map_path, false, false, None, false)?;
    }
    Ok(())
}

const STEADY_STATE_SENTINEL_RIP: u64 = 0x0000_dead_beef_0000;

fn load_kernel_pe_and_symbols(
    efi_path: &Path,
    map_path: &Path,
) -> Result<(PeSections, Vec<(u64, String)>)> {
    let pe_bytes = fs::read(efi_path).map_err(|e| format!("read {}: {e}", efi_path.display()))?;
    let map_text =
        fs::read_to_string(map_path).map_err(|e| format!("read {}: {e}", map_path.display()))?;
    let pe = extract_pe32_plus_sections(&pe_bytes)?;
    let symbols = parse_lld_map_symbols_checked(&map_text, &pe)?;
    Ok((pe, symbols))
}

/// Verify `uws_irq_eoi_isr` standalone, `scrub_live_secrets()` zeroed-memory postcondition,
/// `uws_cpu_exception_handler` (16 KiB `IST1` `DF_STACK`), `panic_claim_and_scrub`,
/// `post_ebs_stage_handoff`, and the complete Milestone M2 steady-state bundle
/// (`uws_post_ebs_enter_run_network` -> `run_network` + all reachable steady-state functions +
/// `uws_irq_eoi_isr`) compositionally via the Verus-verified
/// `uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle` checker.
pub(crate) fn verify_safety_binary(
    efi_path: &Path,
    map_path: &Path,
    verbose: bool,
    pod_vault: bool,
) -> Result {
    if pod_vault {
        return verify_pod_vault_safety_binary(efi_path, map_path, verbose);
    }
    let started = Instant::now();
    let (pe, symbols) = load_kernel_pe_and_symbols(efi_path, map_path)?;
    steady_state::verify_isr_standalone(&pe, &symbols)?;
    eprintln!(
        "xtask: verified M2 standalone `uws_irq_eoi_isr` certificate in {}",
        efi_path.display(),
    );
    let trampoline_ret_rip = fault_handoff::resolve_post_ebs_trampoline_ret_rip(&pe, &symbols)?;
    let enter_sl_ret_rip =
        fault_handoff::resolve_enter_serve_loop_trampoline_ret_rip(&pe, &symbols)?;
    let ap_enter_sl_ret_rip =
        fault_handoff::resolve_ap_enter_serve_loop_trampoline_ret_rip(&pe, &symbols)?;
    let (
        summary,
        scrub_stats,
        exc_summary,
        panic_summary,
        stage_summary,
        tramp_summary,
        enter_sl_summary,
        ap_enter_sl_summary,
        post_ms,
    ) = thread::Builder::new()
        .name("xtask-verify-m2".into())
        .stack_size(128 * 1024 * 1024)
        .spawn(move || -> Result<_> {
            let t_post = Instant::now();
            let (scrub_stats, exc_summary, panic_summary, stage_summary) =
                thread::scope(|s| -> Result<_> {
                    let pe_ref = &pe;
                    let syms_ref = &symbols;
                    let h_scrub = thread::Builder::new()
                        .name("m2-post-scrub".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_scrub_live_secrets_zeroization(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-post-scrub: {e}"))?;
                    let h_exc = thread::Builder::new()
                        .name("m2-post-exc".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_cpu_exception_handler_m2(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-post-exc: {e}"))?;
                    let h_panic = thread::Builder::new()
                        .name("m2-post-panic".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_panic_claim_and_scrub(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-post-panic: {e}"))?;
                    let h_stage = thread::Builder::new()
                        .name("m2-post-stage".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_post_ebs_stage_handoff(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-post-stage: {e}"))?;
                    let scrub = h_scrub
                        .join()
                        .map_err(|_| "m2-post-scrub panicked".to_string())??;
                    let exc = h_exc
                        .join()
                        .map_err(|_| "m2-post-exc panicked".to_string())??;
                    let panic = h_panic
                        .join()
                        .map_err(|_| "m2-post-panic panicked".to_string())??;
                    let stage = h_stage
                        .join()
                        .map_err(|_| "m2-post-stage panicked".to_string())??;
                    Ok((scrub, exc, panic, stage))
                })?;
            let post_ms = t_post.elapsed().as_millis();
            let (summary, layout, funcs, irq_cert_idx) =
                boundaries::verify_safety_compositional_on_pe_opts_with_bundle(
                    &pe,
                    &symbols,
                    trampoline_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let t_tramp = Instant::now();
            let tramp_summary = fault_handoff::verify_post_ebs_enter_trampoline_m2(
                &pe,
                &symbols,
                &layout,
                &funcs,
                irq_cert_idx,
            )?;
            let (_, sl_layout_bsp, sl_funcs_bsp, sl_irq_bsp) =
                boundaries::verify_serve_loop_safety_compositional_on_pe_with_bundle(
                    &pe,
                    &symbols,
                    enter_sl_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let enter_sl_summary = fault_handoff::verify_enter_serve_loop_trampoline_m2(
                &pe,
                &symbols,
                &sl_layout_bsp,
                &sl_funcs_bsp,
                sl_irq_bsp,
            )?;
            let (_, sl_layout_ap, sl_funcs_ap, sl_irq_ap) =
                boundaries::verify_serve_loop_safety_compositional_on_pe_with_bundle(
                    &pe,
                    &symbols,
                    ap_enter_sl_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let ap_enter_sl_summary = fault_handoff::verify_ap_enter_serve_loop_trampoline_m2(
                &pe,
                &symbols,
                &sl_layout_ap,
                &sl_funcs_ap,
                sl_irq_ap,
            )?;
            let tramp_ms = t_tramp.elapsed().as_millis();
            Ok((
                summary,
                scrub_stats,
                exc_summary,
                panic_summary,
                stage_summary,
                tramp_summary,
                enter_sl_summary,
                ap_enter_sl_summary,
                (post_ms, tramp_ms),
            ))
        })
        .map_err(|e| format!("spawn verify-m2 worker thread: {e}"))?
        .join()
        .map_err(|_| "verify-m2 worker thread panicked".to_string())??;
    eprintln!(
        "xtask: verified `scrub_live_secrets` CT + zeroization ({} B = isn {} + tls {} + cfg {}, covering {}/{} writable M3_SECRET_FIELDS = {} B; {} .rdata SecretRo = {} B)",
        scrub_stats.total_zeroed_bytes,
        scrub_stats.isn_secret_zeroed_bytes,
        scrub_stats.tls_pool_zeroed_bytes,
        scrub_stats.tls_cfg_zeroed_bytes,
        scrub_stats.rw_secret_fields_covered,
        secrecy_policy::M3_SECRET_FIELDS.len() - scrub_stats.rdata_secret_fields,
        scrub_stats.rw_secret_bytes_covered,
        scrub_stats.rdata_secret_fields,
        scrub_stats.rdata_secret_bytes,
    );
    eprintln!(
        "xtask: verified M2 `uws_cpu_exception_handler` @ {:#x} on 16 KiB IST1 DF_STACK ({} funcs, {} blocks, {} insts, max stack {} / {} B, headroom {} B, {} indirect branches)",
        exc_summary.entry_rip,
        exc_summary.num_funcs,
        exc_summary.total_blocks,
        exc_summary.total_insts,
        exc_summary.max_stack_bytes,
        fault_handoff::DF_STACK_USABLE_BYTES,
        exc_summary.stack_headroom_bytes,
        exc_summary.indirect_branches,
    );
    eprintln!(
        "xtask: verified `panic_claim_and_scrub` @ {:#x} (IF=false: {}, IF=true: {}, {} funcs, {} blocks, {} insts, max stack {} B, {} indirect branches)",
        panic_summary.entry_rip,
        panic_summary.if_false_verified,
        panic_summary.if_true_verified,
        panic_summary.num_funcs,
        panic_summary.total_blocks,
        panic_summary.total_insts,
        panic_summary.max_stack_bytes,
        panic_summary.indirect_branches,
    );
    eprintln!(
        "xtask: verified `post_ebs_stage_handoff` @ {:#x} ({} funcs, {} blocks, {} insts, max stack {} B, {} indirect branches)",
        stage_summary.entry_rip,
        stage_summary.num_funcs,
        stage_summary.total_blocks,
        stage_summary.total_insts,
        stage_summary.max_stack_bytes,
        stage_summary.indirect_branches,
    );
    eprintln!(
        "xtask: verified M2 `uws_post_ebs_enter_run_network` @ {:#x} -> `run_network` @ {:#x} (stack_top={:#x}, nic={:#x}, content={:#x}, combined_funcs={}, IF=true&DF=true={})",
        tramp_summary.entry_rip,
        tramp_summary.run_network_rip,
        tramp_summary.stack_top,
        tramp_summary.nic_base,
        tramp_summary.content_base,
        tramp_summary.combined_num_funcs,
        tramp_summary.if_true_df_true_verified,
    );
    eprintln!(
        "xtask: verified M2 `uws_enter_serve_loop` @ {:#x} -> `serve_loop` @ {:#x} (stack_top={:#x}, nic={:#x}, content={:#x}, combined_funcs={}, IF=true&DF=true={})",
        enter_sl_summary.entry_rip,
        enter_sl_summary.run_network_rip,
        enter_sl_summary.stack_top,
        enter_sl_summary.nic_base,
        enter_sl_summary.content_base,
        enter_sl_summary.combined_num_funcs,
        enter_sl_summary.if_true_df_true_verified,
    );
    eprintln!(
        "xtask: verified M2 `uws_ap_enter_serve_loop` @ {:#x} -> `serve_loop` @ {:#x} (stack_top={:#x}, nic={:#x}, content={:#x}, combined_funcs={}, IF=true&DF=true={})",
        ap_enter_sl_summary.entry_rip,
        ap_enter_sl_summary.run_network_rip,
        ap_enter_sl_summary.stack_top,
        ap_enter_sl_summary.nic_base,
        ap_enter_sl_summary.content_base,
        ap_enter_sl_summary.combined_num_funcs,
        ap_enter_sl_summary.if_true_df_true_verified,
    );
    if summary.indirect_branches != 0 {
        return Err(format!(
            "M2 CFI gate failed: {} indirect branches in steady-state bundle",
            summary.indirect_branches
        ));
    }
    if summary.max_stack_bytes > steady_state::STEADY_STATE_STACK_BYTES {
        return Err(format!(
            "M2 stack gate failed: {} B > {} B (512 KiB)",
            summary.max_stack_bytes,
            steady_state::STEADY_STATE_STACK_BYTES
        ));
    }
    if summary.stack_headroom_bytes < steady_state::STEADY_STATE_MIN_STACK_HEADROOM_BYTES {
        return Err(format!(
            "M2 stack headroom gate failed: {} B < {} B ({} KiB minimum headroom)",
            summary.stack_headroom_bytes,
            steady_state::STEADY_STATE_MIN_STACK_HEADROOM_BYTES,
            steady_state::STEADY_STATE_MIN_STACK_HEADROOM_BYTES / 1024
        ));
    }
    eprintln!(
        "xtask: M2 post-M2 checks wall={:.2}s (4 parallel), trampoline={:.2}s",
        (post_ms.0 as f64) / 1000.0,
        (post_ms.1 as f64) / 1000.0,
    );
    eprintln!(
        "xtask: verified M2 steady-state safety & CFI (`run_network` @ {:#x}, `uws_irq_eoi_isr` @ {:#x}): {} unique funcs ({} certified instances), {} blocks, {} insts, max stack {} / {} B (headroom {} B / {:.1} KiB, incl. IRQ/ISR frame), {} indirect branches in {} ({:.2}s)",
        summary.run_network_rip,
        summary.isr_entry_rip,
        summary.unique_funcs,
        summary.num_funcs,
        summary.total_blocks,
        summary.total_insts,
        summary.max_stack_bytes,
        steady_state::STEADY_STATE_STACK_BYTES,
        summary.stack_headroom_bytes,
        (summary.stack_headroom_bytes as f64) / 1024.0,
        summary.indirect_branches,
        efi_path.display(),
        started.elapsed().as_secs_f64(),
    );
    if verbose && !summary.critical_stack_path.is_empty() {
        let path_str: Vec<String> = summary
            .critical_stack_path
            .iter()
            .map(|(name, bytes)| format!("{name}({bytes} B)"))
            .collect();
        eprintln!(
            "xtask: M2 critical stack path (+8B root +56B IRQ/ISR): {}",
            path_str.join(" -> ")
        );
    }
    Ok(())
}

/// Dual-root Milestone M2 verification for `--features pod-vault`:
/// - Role-dispatched `scrub_live_secrets` (Frontend with `LIVE_TLS_CFG` unmapped, Vault with
///   `LIVE_NET` unmapped, plus `scrub_buddy_tx_sec`), `uws_cpu_exception_handler`,
///   `panic_claim_and_scrub`, `post_ebs_stage_handoff`, and `uws_post_ebs_enter_run_network`.
/// - **Root A (`frontend_serve_loop`)** with `LIVE_TLS_CFG` omitted from layout + Core 0/AP
///   entry trampolines (`uws_enter_frontend_serve_loop`, `uws_ap_enter_frontend_serve_loop`).
/// - **Root B (`pod_vault_worker_loop`)** with NIC/MMIO/`LIVE_NET` omitted from layout + AP
///   entry trampoline (`uws_ap_enter_pod_vault_loop`).
fn verify_pod_vault_safety_binary(efi_path: &Path, map_path: &Path, verbose: bool) -> Result {
    let started = Instant::now();
    let (pe, symbols) = load_kernel_pe_and_symbols(efi_path, map_path)?;
    steady_state::verify_isr_standalone(&pe, &symbols)?;
    eprintln!(
        "xtask: verified M2 standalone `uws_irq_eoi_isr` certificate in {}",
        efi_path.display(),
    );
    let trampoline_ret_rip = fault_handoff::resolve_post_ebs_trampoline_ret_rip(&pe, &symbols)?;
    let enter_fe_ret_rip = fault_handoff::resolve_enter_frontend_trampoline_ret_rip(&pe, &symbols)?;
    let ap_enter_fe_ret_rip =
        fault_handoff::resolve_ap_enter_frontend_trampoline_ret_rip(&pe, &symbols)?;
    let ap_enter_vault_ret_rip =
        fault_handoff::resolve_ap_enter_pod_vault_trampoline_ret_rip(&pe, &symbols)?;

    let (
        rn_summary,
        fe_summary,
        vault_summary,
        scrub_stats,
        exc_summary,
        panic_summary,
        stage_summary,
        tramp_summary,
        enter_fe_summary,
        ap_enter_fe_summary,
        ap_enter_vault_summary,
    ) = thread::Builder::new()
        .name("xtask-verify-m2-pod-vault".into())
        .stack_size(128 * 1024 * 1024)
        .spawn(move || -> Result<_> {
            let (scrub_stats, exc_summary, panic_summary, stage_summary) =
                thread::scope(|s| -> Result<_> {
                    let pe_ref = &pe;
                    let syms_ref = &symbols;
                    let h_scrub = thread::Builder::new()
                        .name("m2-pv-scrub".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_pod_vault_scrub_zeroization(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-pv-scrub: {e}"))?;
                    let h_exc = thread::Builder::new()
                        .name("m2-pv-exc".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_cpu_exception_handler_m2(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-pv-exc: {e}"))?;
                    let h_panic = thread::Builder::new()
                        .name("m2-pv-panic".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_panic_claim_and_scrub(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-pv-panic: {e}"))?;
                    let h_stage = thread::Builder::new()
                        .name("m2-pv-stage".into())
                        .stack_size(64 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            fault_handoff::verify_post_ebs_stage_handoff(pe_ref, syms_ref)
                        })
                        .map_err(|e| format!("spawn m2-pv-stage: {e}"))?;
                    Ok((
                        h_scrub
                            .join()
                            .map_err(|_| "m2-pv-scrub panicked".to_string())??,
                        h_exc
                            .join()
                            .map_err(|_| "m2-pv-exc panicked".to_string())??,
                        h_panic
                            .join()
                            .map_err(|_| "m2-pv-panic panicked".to_string())??,
                        h_stage
                            .join()
                            .map_err(|_| "m2-pv-stage panicked".to_string())??,
                    ))
                })?;

            // Boot-to-frontend handoff root (`run_network`).
            let (rn_summary, rn_layout, rn_funcs, rn_irq) =
                boundaries::verify_safety_compositional_on_pe_opts_with_bundle(
                    &pe,
                    &symbols,
                    trampoline_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let tramp_summary = fault_handoff::verify_post_ebs_enter_trampoline_m2(
                &pe, &symbols, &rn_layout, &rn_funcs, rn_irq,
            )?;

            // Root A: `frontend_serve_loop` (`LIVE_TLS_CFG` omitted from layout!).
            let (fe_summary, fe_layout_bsp, fe_funcs_bsp, fe_irq_bsp) =
                boundaries::verify_frontend_serve_loop_safety_compositional_on_pe_with_bundle(
                    &pe,
                    &symbols,
                    enter_fe_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let enter_fe_summary = fault_handoff::verify_enter_frontend_trampoline_m2(
                &pe,
                &symbols,
                &fe_layout_bsp,
                &fe_funcs_bsp,
                fe_irq_bsp,
            )?;
            let (_, fe_layout_ap, fe_funcs_ap, fe_irq_ap) =
                boundaries::verify_frontend_serve_loop_safety_compositional_on_pe_with_bundle(
                    &pe,
                    &symbols,
                    ap_enter_fe_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let ap_enter_fe_summary = fault_handoff::verify_ap_enter_frontend_trampoline_m2(
                &pe,
                &symbols,
                &fe_layout_ap,
                &fe_funcs_ap,
                fe_irq_ap,
            )?;

            // Root B: `pod_vault_worker_loop` (NIC/MMIO/`LIVE_NET` omitted from layout!).
            let (vault_summary, v_layout, v_funcs, v_irq) =
                boundaries::verify_pod_vault_safety_compositional_on_pe_with_bundle(
                    &pe,
                    &symbols,
                    ap_enter_vault_ret_rip,
                    boundaries::DEFAULT_MODULE_DEADLINE_SECS,
                    verbose,
                )?;
            let ap_enter_vault_summary = fault_handoff::verify_ap_enter_pod_vault_trampoline_m2(
                &pe, &symbols, &v_layout, &v_funcs, v_irq,
            )?;

            Ok((
                rn_summary,
                fe_summary,
                vault_summary,
                scrub_stats,
                exc_summary,
                panic_summary,
                stage_summary,
                tramp_summary,
                enter_fe_summary,
                ap_enter_fe_summary,
                ap_enter_vault_summary,
            ))
        })
        .map_err(|e| format!("spawn verify-m2-pod-vault worker: {e}"))?
        .join()
        .map_err(|_| "verify-m2-pod-vault worker panicked".to_string())??;

    for (label, s) in [
        ("run_network", &rn_summary),
        ("Root A frontend_serve_loop", &fe_summary),
        ("Root B pod_vault_worker_loop", &vault_summary),
    ] {
        if s.indirect_branches != 0 {
            return Err(format!(
                "M2 pod-vault CFI gate failed on `{label}`: {} indirect branches",
                s.indirect_branches
            ));
        }
        if s.max_stack_bytes > steady_state::STEADY_STATE_STACK_BYTES {
            return Err(format!(
                "M2 pod-vault stack gate failed on `{label}`: {} B > {} B",
                s.max_stack_bytes,
                steady_state::STEADY_STATE_STACK_BYTES
            ));
        }
        if s.stack_headroom_bytes < steady_state::STEADY_STATE_MIN_STACK_HEADROOM_BYTES {
            return Err(format!(
                "M2 pod-vault stack headroom gate failed on `{label}`: {} B < {} B",
                s.stack_headroom_bytes,
                steady_state::STEADY_STATE_MIN_STACK_HEADROOM_BYTES
            ));
        }
    }

    eprintln!(
        "xtask: verified pod-vault role-dispatched `scrub_live_secrets` (Frontend vault-unmapped + Vault net-unmapped + buddy TX sec = {} B, {}/{} writable M3_SECRET_FIELDS = {} B)",
        scrub_stats.total_zeroed_bytes,
        scrub_stats.rw_secret_fields_covered,
        secrecy_policy::M3_SECRET_FIELDS.len() - scrub_stats.rdata_secret_fields,
        scrub_stats.rw_secret_bytes_covered,
    );
    eprintln!(
        "xtask: verified M2 `uws_cpu_exception_handler` @ {:#x} ({} funcs, max stack {} B), `panic_claim_and_scrub` @ {:#x} ({} funcs), `post_ebs_stage_handoff` @ {:#x} ({} funcs)",
        exc_summary.entry_rip,
        exc_summary.num_funcs,
        exc_summary.max_stack_bytes,
        panic_summary.entry_rip,
        panic_summary.num_funcs,
        stage_summary.entry_rip,
        stage_summary.num_funcs,
    );
    eprintln!(
        "xtask: verified M2 pod-vault trampolines: `uws_post_ebs_enter_run_network` ({} funcs), `uws_enter_frontend_serve_loop` ({} funcs), `uws_ap_enter_frontend_serve_loop` ({} funcs), `uws_ap_enter_pod_vault_loop` ({} funcs)",
        tramp_summary.combined_num_funcs,
        enter_fe_summary.combined_num_funcs,
        ap_enter_fe_summary.combined_num_funcs,
        ap_enter_vault_summary.combined_num_funcs,
    );
    eprintln!(
        "xtask: verified M2 pod-vault Root A `frontend_serve_loop` @ {:#x} (LIVE_TLS_CFG UNMAPPED): {} unique funcs ({} instances), {} blocks, {} insts, max stack {} / {} B (headroom {:.1} KiB), 0 indirect branches",
        fe_summary.run_network_rip,
        fe_summary.unique_funcs,
        fe_summary.num_funcs,
        fe_summary.total_blocks,
        fe_summary.total_insts,
        fe_summary.max_stack_bytes,
        steady_state::STEADY_STATE_STACK_BYTES,
        (fe_summary.stack_headroom_bytes as f64) / 1024.0,
    );
    eprintln!(
        "xtask: verified M2 pod-vault Root B `pod_vault_worker_loop` @ {:#x} (NIC/MMIO/LIVE_NET UNMAPPED): {} unique funcs ({} instances), {} blocks, {} insts, max stack {} / {} B (headroom {:.1} KiB), 0 indirect branches ({:.2}s)",
        vault_summary.run_network_rip,
        vault_summary.unique_funcs,
        vault_summary.num_funcs,
        vault_summary.total_blocks,
        vault_summary.total_insts,
        vault_summary.max_stack_bytes,
        steady_state::STEADY_STATE_STACK_BYTES,
        (vault_summary.stack_headroom_bytes as f64) / 1024.0,
        started.elapsed().as_secs_f64(),
    );
    Ok(())
}

/// Standalone, reviewer-reproducible Milestone M2 steady-state verification command
/// (`cargo xtask verify-m2`). Works on any clean checkout without `.uws.env` or cloud
/// credentials:
/// 1. If Verus is installed locally, formally verifies `crates/x86-ct` (soundness of
///    `check_m2_bundle` and `lemma_m2_steady_state_safety_and_cfi`).
/// 2. Compiles `uws-kernel` in `--release` mode (`a-baseline`: `-C jump-tables=no`) to
///    `BOOTX64.EFI` + LLD symbol map (enforcing the M1 CT & Authenticode gates).
/// 3. Validates `uws_irq_eoi_isr` standalone and synthesizes + verifies the complete M2
///    steady-state `run_network` bundle through `uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle`.
pub(crate) fn verify_m2(args: &[String]) -> Result {
    let skip_verus = args.iter().any(|a| a == "--skip-verus");
    let pod_vault = args.iter().any(|a| a == "--pod-vault");
    let mut only_module: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        if let Some(v) = args[i].strip_prefix("--only=") {
            only_module = Some(v.to_string());
        } else if args[i] == "--only" {
            let v = args
                .get(i + 1)
                .ok_or_else(|| "--only requires a module name".to_string())?;
            only_module = Some(v.clone());
            i += 1;
        }
        i += 1;
    }

    if !skip_verus {
        if let Ok(verus) = verus_dir() {
            let path = format!(
                "{}:{}",
                verus.display(),
                env::var("PATH").unwrap_or_default()
            );
            let threads = verus_num_threads();
            run(Command::new(verus.join("cargo-verus"))
                .args(["verus", "verify", "--", "--num-threads", &threads])
                .current_dir(root().join("crates/x86-ct"))
                .env("PATH", &path))?;
        } else {
            eprintln!(
                "xtask: note: Verus not found in .tools/verus (skipping SMT re-check of crates/x86-ct; running compiled M2 verifier directly on BOOTX64.EFI)"
            );
        }
    }
    let efi_path = kernel(
        &Opts {
            release: true,
            pod_vault,
            ..Opts::default()
        },
        false,
        false,
    )?;
    let map_path = build_dir().join("uws-kernel.map");
    if let Some(mod_name) = only_module {
        let (pe, symbols) = load_kernel_pe_and_symbols(&efi_path, &map_path)?;
        let res = thread::Builder::new()
            .name("xtask-verify-m2-only".into())
            .stack_size(128 * 1024 * 1024)
            .spawn(move || {
                boundaries::verify_safety_single_module_by_name(&pe, &symbols, &mod_name, true)
            })
            .map_err(|e| format!("spawn verify-m2-only worker thread: {e}"))?
            .join()
            .map_err(|_| "verify-m2-only worker thread panicked".to_string())??;
        eprintln!(
            "xtask: verified M2 module `{}` ({}) @ {:#x} in {} ms (blocks={}, internals={}, stack={} / {} B, boundaries={})",
            res.module_id.name(),
            res.symbol_name,
            res.entry_rip,
            res.elapsed_ms,
            res.blocks,
            res.internal_funcs,
            res.observed_stack_bytes,
            res.declared_stack_bytes,
            res.boundary_calls.len(),
        );
        return Ok(());
    }
    verify_safety_binary(&efi_path, &map_path, true, pod_vault)
}

/// Standalone Milestone M3 policy & secrecy verifier (`cargo xtask verify-m3 [--policy-only]`).
///
/// With `--policy-only`, builds `--release` `BOOTX64.EFI`, synthesizes the M3 steady-state
/// secret/sink layout and `RP-1..RP-8` table from the binary + map, prints all three policy
/// tables, and enforces the fail-closed M3-B policy & `.reloc` gate.
/// Without `--policy-only`, runs compositional whole-kernel M3 verification and checks the
/// merged bundle through frozen `uws_x86_ct::symbolic::theorems::secrecy::check_m3_bundle`.
pub(crate) fn verify_secrecy_binary(
    efi_path: &Path,
    map_path: &Path,
    policy_only: bool,
    print_tables: bool,
    only: Option<&str>,
    pod_vault: bool,
) -> Result {
    if pod_vault {
        return verify_pod_vault_secrecy_binary(efi_path, map_path, policy_only, only);
    }
    let started = Instant::now();
    let (pe, symbols) = load_kernel_pe_and_symbols(efi_path, map_path)?;
    let placement = steady_state::SteadyStatePlacement::from_kernel_map(&symbols)?;
    let layout = secrecy_policy::build_secrecy_steady_state_layout(
        &pe,
        &symbols,
        STEADY_STATE_SENTINEL_RIP,
        placement,
    )?;
    let rps = secrecy_policy::resolve_secrecy_release_points(&pe, &symbols)?;
    if print_tables {
        secrecy_policy::print_secrecy_policy_tables(&pe, &symbols, &layout, &rps)?;
    }
    secrecy_policy::enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps)?;
    eprintln!(
        "xtask: verified M3-B policy gate (secrets: {} fields, sinks: {} regions, releases: {} sites across RP-1..RP-8, .reloc clean) in {} ({:.2}s)",
        secrecy_policy::M3_SECRET_FIELDS.len(),
        secrecy_policy::M3_SINK_REGIONS.len(),
        rps.len(),
        efi_path.display(),
        started.elapsed().as_secs_f64(),
    );
    if policy_only {
        Ok(())
    } else if let Some(filter) = only {
        let module_timeout_secs = boundaries::secrecy_module_timeout_secs()?;
        let cert_started = Instant::now();
        let filter_owned = filter.to_string();
        thread::Builder::new()
            .name("xtask-verify-m3-only".into())
            .stack_size(128 * 1024 * 1024)
            .spawn(move || -> Result {
                let globals = steady_state::collect_steady_state_globals(&symbols)?;
                let isr_cert = steady_state::build_uws_irq_eoi_isr_cert(&pe, &symbols)?;
                let isr_m3_cert = explorer::build_uws_irq_eoi_isr_release_cert(&isr_cert);
                let rp_specs: Vec<_> = rps.iter().map(|r| r.spec).collect();
                let (base_refs, indirect) = steady_state::compute_transitive_static_refs(
                    &pe,
                    &symbols,
                    layout.run_network_rip,
                    &globals,
                )?;
                if indirect > 0 {
                    return Err(format!("M3 CFI gate failed: {indirect} indirect branches"));
                }
                let func_static_refs = secrecy_policy::expand_secrecy_static_refs(&base_refs, &globals)?;
                let table = boundaries::build_for_kernel_secrecy(
                    &pe,
                    &symbols,
                    &globals,
                    &func_static_refs,
                    isr_cert.entry_rip,
                    placement,
                )?;
                let mut matched = 0usize;
                for &id in boundaries::BoundaryModuleId::ALL {
                    if id.name().contains(filter_owned.as_str()) && table.lookup_by_id(id).is_some() {
                        let res = boundaries::verify_secrecy_module_with_table(
                            &pe,
                            &symbols,
                            &table,
                            &func_static_refs,
                            &isr_cert,
                            &isr_m3_cert,
                            &rp_specs,
                            id,
                            module_timeout_secs,
                            false,
                        )?;
                        eprintln!(
                            "xtask: verify-m3 --only `{}` PASS in {} ms (blocks={}, internals={})",
                            id.name(),
                            res.elapsed_ms,
                            res.blocks,
                            res.internal_funcs,
                        );
                        matched += 1;
                    }
                }
                if "run_network".contains(filter_owned.as_str()) || filter_owned == "root" {
                    let (_rip, elapsed_ms, blocks, internals, _obs, _decl, _calls) =
                        boundaries::verify_secrecy_run_network_root_with_table(
                            &pe,
                            &symbols,
                            &table,
                            &func_static_refs,
                            &isr_cert,
                            &isr_m3_cert,
                            &rp_specs,
                            STEADY_STATE_SENTINEL_RIP,
                            module_timeout_secs,
                            false,
                        )?;
                    eprintln!(
                        "xtask: verify-m3 --only `run_network` PASS in {elapsed_ms} ms (blocks={blocks}, internals={internals})"
                    );
                    matched += 1;
                }
                if matched == 0 {
                    return Err(format!("verify-m3 --only `{filter_owned}` matched 0 modules"));
                }
                eprintln!(
                    "xtask: verified {matched} module(s) matching `{filter_owned}` in {:.2}s",
                    cert_started.elapsed().as_secs_f64()
                );
                Ok(())
            })
            .map_err(|e| format!("spawn verify-m3 --only worker: {e}"))?
            .join()
            .map_err(|_| "verify-m3 --only worker panicked".to_string())??;
        Ok(())
    } else {
        let module_timeout_secs = boundaries::secrecy_module_timeout_secs()?;
        let cert_started = Instant::now();
        let efi_path_owned = efi_path.to_path_buf();
        let summary = thread::Builder::new()
            .name("xtask-verify-m3".into())
            .stack_size(128 * 1024 * 1024)
            .spawn(move || {
                boundaries::verify_secrecy_compositional_on_pe_opts(
                    &pe,
                    &symbols,
                    STEADY_STATE_SENTINEL_RIP,
                    module_timeout_secs,
                    false,
                )
                .map_err(|e| {
                    if let Some(idx) = pdb_lines::PdbLineIndex::load_for_efi(&efi_path_owned) {
                        idx.annotate_message(pe.image_base, &e)
                    } else {
                        e
                    }
                })
            })
            .map_err(|e| format!("spawn verify-m3 worker thread: {e}"))?
            .join()
            .map_err(|_| "verify-m3 worker thread panicked".to_string())??;
        if summary.indirect_branches != 0 {
            return Err(format!(
                "M3 CFI gate failed: {} indirect branches in steady-state bundle",
                summary.indirect_branches
            ));
        }
        eprintln!(
            "xtask: verified M3 noninterference bundle via check_m3_bundle ({} funcs / {} unique, {} blocks, {} insts, {} release points, run_network={:#x}, isr={:#x}, {} indirect branches) in {:.2}s",
            summary.num_funcs,
            summary.unique_funcs,
            summary.total_blocks,
            summary.total_insts,
            summary.num_release_points,
            summary.run_network_rip,
            summary.isr_entry_rip,
            summary.indirect_branches,
            cert_started.elapsed().as_secs_f64(),
        );
        Ok(())
    }
}

fn verify_pod_vault_secrecy_binary(
    efi_path: &Path,
    map_path: &Path,
    policy_only: bool,
    only: Option<&str>,
) -> Result {
    let started = Instant::now();
    let (pe, symbols) = load_kernel_pe_and_symbols(efi_path, map_path)?;
    let placement = steady_state::SteadyStatePlacement::from_kernel_map(&symbols)?;
    let (fe_layout, _) = secrecy_policy::build_frontend_secrecy_layout_with_ret(
        &pe,
        &symbols,
        STEADY_STATE_SENTINEL_RIP,
        placement,
    )?;
    let (vault_layout, _) = secrecy_policy::build_pod_vault_secrecy_layout_with_ret(
        &pe,
        &symbols,
        STEADY_STATE_SENTINEL_RIP,
        placement,
    )?;
    let rps = secrecy_policy::resolve_pod_vault_release_points(&pe, &symbols)?;
    secrecy_policy::enforce_pod_vault_secrecy_policy_gate(
        &pe,
        &symbols,
        &fe_layout,
        &vault_layout,
        &rps,
    )?;
    eprintln!(
        "xtask: verified M3-B pod-vault policy gate (Root A vault-unmapped, Root B NIC/net-unmapped, {} release sites across RP-1..RP-8, .reloc clean) in {} ({:.2}s)",
        rps.len(),
        efi_path.display(),
        started.elapsed().as_secs_f64(),
    );
    if policy_only {
        return Ok(());
    }
    if let Some(filter) = only {
        let module_timeout_secs = boundaries::secrecy_module_timeout_secs()?;
        let filter_owned = filter.to_string();
        let verbose = std::env::var_os("M3_VERBOSE").is_some();
        thread::Builder::new()
            .name("xtask-verify-m3-pv-only".into())
            .stack_size(128 * 1024 * 1024)
            .spawn(move || -> Result {
                let isr_cert = steady_state::build_uws_irq_eoi_isr_cert(&pe, &symbols)?;
                let isr_m3_cert = explorer::build_uws_irq_eoi_isr_release_cert(&isr_cert);
                let rp_specs: Vec<_> = rps.iter().map(|r| r.spec).collect();
                let mut matched = 0usize;
                for (root_sym, globals, root_rip) in [
                    (
                        "frontend_serve_loop",
                        steady_state::collect_frontend_globals(&symbols)?,
                        fe_layout.run_network_rip,
                    ),
                    (
                        "pod_vault_worker_loop",
                        steady_state::collect_pod_vault_globals(&symbols)?,
                        vault_layout.run_network_rip,
                    ),
                ] {
                    let (base_refs, _) = steady_state::compute_transitive_static_refs(
                        &pe, &symbols, root_rip, &globals,
                    )?;
                    let func_static_refs =
                        secrecy_policy::expand_secrecy_static_refs(&base_refs, &globals)?;
                    let table = boundaries::build_for_kernel_with_root(
                        &pe,
                        &symbols,
                        &globals,
                        &func_static_refs,
                        isr_cert.entry_rip,
                        placement,
                        true,
                        root_sym,
                        true,
                    )?;
                    for id in boundaries::load_all_module_ids()? {
                        if id.name().contains(filter_owned.as_str())
                            && table.lookup_by_id(id).is_some()
                        {
                            let res = boundaries::verify_secrecy_module_with_table(
                                &pe,
                                &symbols,
                                &table,
                                &func_static_refs,
                                &isr_cert,
                                &isr_m3_cert,
                                &rp_specs,
                                id,
                                module_timeout_secs,
                                verbose,
                            )?;
                            eprintln!(
                                "xtask: verify-m3 --pod-vault --only `{}` ({root_sym}) PASS in {} ms (blocks={}, internals={})",
                                id.name(),
                                res.elapsed_ms,
                                res.blocks,
                                res.internal_funcs,
                            );
                            matched += 1;
                        }
                    }
                }
                if matched == 0 {
                    return Err(format!("verify-m3 --pod-vault --only `{filter_owned}` matched 0 modules"));
                }
                Ok(())
            })
            .map_err(|e| format!("spawn verify-m3-pv-only: {e}"))?
            .join()
            .map_err(|_| "verify-m3-pv-only panicked".to_string())??;
        return Ok(());
    }
    let module_timeout_secs = boundaries::secrecy_module_timeout_secs()?;
    let cert_started = Instant::now();
    let efi_path_owned = efi_path.to_path_buf();
    let (fe_summary, vault_summary) = thread::Builder::new()
        .name("xtask-verify-m3-pod-vault".into())
        .stack_size(128 * 1024 * 1024)
        .spawn(move || {
            boundaries::verify_pod_vault_secrecy_compositional_on_pe_opts(
                &pe,
                &symbols,
                STEADY_STATE_SENTINEL_RIP,
                module_timeout_secs,
                false,
            )
            .map_err(|e| {
                if let Some(idx) = pdb_lines::PdbLineIndex::load_for_efi(&efi_path_owned) {
                    idx.annotate_message(pe.image_base, &e)
                } else {
                    e
                }
            })
        })
        .map_err(|e| format!("spawn verify-m3-pod-vault worker: {e}"))?
        .join()
        .map_err(|_| "verify-m3-pod-vault worker panicked".to_string())??;
    if fe_summary.indirect_branches != 0 || vault_summary.indirect_branches != 0 {
        return Err(format!(
            "M3 pod-vault CFI gate failed: frontend={} vault={} indirect branches",
            fe_summary.indirect_branches, vault_summary.indirect_branches
        ));
    }
    eprintln!(
        "xtask: verified M3 pod-vault Root A `frontend_serve_loop` @ {:#x} (LIVE_TLS_CFG UNMAPPED): {} funcs / {} unique, {} blocks, {} insts, {} release points, 0 indirect branches",
        fe_summary.run_network_rip,
        fe_summary.num_funcs,
        fe_summary.unique_funcs,
        fe_summary.total_blocks,
        fe_summary.total_insts,
        fe_summary.num_release_points,
    );
    eprintln!(
        "xtask: verified M3 pod-vault Root B `pod_vault_worker_loop` @ {:#x} (NIC/MMIO/LIVE_NET UNMAPPED): {} funcs / {} unique, {} blocks, {} insts, {} release points, 0 indirect branches ({:.2}s)",
        vault_summary.run_network_rip,
        vault_summary.num_funcs,
        vault_summary.unique_funcs,
        vault_summary.total_blocks,
        vault_summary.total_insts,
        vault_summary.num_release_points,
        cert_started.elapsed().as_secs_f64(),
    );
    Ok(())
}

pub(crate) fn verify_m3(opts: &Opts) -> Result {
    let efi_path = kernel(
        &Opts {
            release: true,
            pod_vault: opts.pod_vault,
            ..Opts::default()
        },
        false,
        false,
    )?;
    let map_path = build_dir().join("uws-kernel.map");
    verify_secrecy_binary(
        &efi_path,
        &map_path,
        opts.policy_only,
        true,
        opts.only.as_deref(),
        opts.pod_vault,
    )
}

/// Standalone, reviewer-reproducible machine-code constant-time verification command
/// (`cargo xtask verify-ct`). Works on any clean checkout without `.uws.env` or cloud
/// credentials:
/// 1. If Verus is installed locally, formally verifies `crates/x86-ct` (soundness of the
///    relational `x86_64` decoder + taint-tracking abstract interpreter).
/// 2. Compiles `uws-kernel` in `--release` mode to `BOOTX64.EFI` + LLD symbol map.
/// 3. Runs `uws-x86-ct` across all 88 cryptographic, ticket, token, ACME CT, and zeroization entry
///    points in `BOOTX64.EFI`, printing each symbol's linked virtual memory address (`VMA`).
pub(crate) fn verify_ct() -> Result {
    if let Ok(verus) = verus_dir() {
        let path = format!(
            "{}:{}",
            verus.display(),
            env::var("PATH").unwrap_or_default()
        );
        let threads = verus_num_threads();
        run(Command::new(verus.join("cargo-verus"))
            .args(["verus", "verify", "--", "--num-threads", &threads])
            .current_dir(root().join("crates/x86-ct"))
            .env("PATH", &path))?;
    } else {
        eprintln!(
            "xtask: note: Verus not found in .tools/verus (skipping SMT re-check of crates/x86-ct; running compiled machine-code verifier directly on BOOTX64.EFI)"
        );
    }
    kernel(
        &Opts {
            release: true,
            ..Opts::default()
        },
        false,
        true,
    )?;
    Ok(())
}

fn find_python3() -> Result<PathBuf> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    for key in ["UWS_PYTHON", "PYTHON"] {
        if let Some(val) = env::var_os(key)
            && !val.is_empty()
        {
            candidates.push(PathBuf::from(val));
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            candidates.push(dir.join("python3"));
        }
    }
    for fixed in [
        "/opt/homebrew/bin/python3.13",
        "/opt/homebrew/bin/python3",
        "/usr/local/bin/python3",
        "/usr/bin/python3",
    ] {
        candidates.push(PathBuf::from(fixed));
    }
    for cand in candidates {
        if let Ok(st) = Command::new(&cand)
            .args([
                "-c",
                "import ssl, sys; sys.exit(0 if sys.version_info >= (3, 10) and hasattr(ssl.SSLObject, 'get_verified_chain') else 1)",
            ])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            && st.success()
        {
            return Ok(cand);
        }
    }
    Err("no working Python >= 3.13 interpreter with TLS get_verified_chain found (tried UWS_PYTHON, PYTHON, PATH, Homebrew/system paths)".into())
}

pub(crate) fn test_e2e() -> Result {
    let py = find_python3()?;
    let e2e_target = target_dir().join("e2e-kernel");
    run(Command::new(&py)
        .arg(root().join("scripts/test-e2e-secret-manager.py"))
        .arg("--target-dir")
        .arg(&e2e_target)
        .current_dir(root())
        .env("UWS_ENV_FILE", "/dev/null"))
}

pub(crate) fn ci(args: &[String]) -> Result {
    let skip_verus = args.iter().any(|a| a == "--skip-verus");
    let skip_m2 = args.iter().any(|a| a == "--skip-m2");
    let skip_m3 = args.iter().any(|a| a == "--skip-m3");
    let skip_ct_contracts = args.iter().any(|a| a == "--skip-ct-contracts");
    run(cargo().args(["fmt", "--all", "--check"]))?;
    run(cargo().args([
        "clippy",
        "-p",
        "uws-x86-ct",
        "--all-features",
        "--",
        "-D",
        "warnings",
    ]))?;
    run(cargo().args([
        "clippy",
        "--workspace",
        "--exclude",
        "uws-kernel",
        "--exclude",
        "uws-x86-ct",
        "--all-targets",
        "--all-features",
        "--",
        "-D",
        "warnings",
    ]))?;
    run(cargo().args([
        "clippy",
        "-p",
        "uws-kernel",
        "--target",
        KERNEL_TARGET,
        "--",
        "-D",
        "warnings",
    ]))?;
    run(cargo().env("RUSTFLAGS", "-D warnings").args([
        "test",
        "--workspace",
        "--exclude",
        "uws-kernel",
        "--exclude",
        "uws-ct-contracts",
        "--exclude",
        "xtask",
        "--all-features",
    ]))?;
    fuzz::run_fuzz_campaign(12_000, 0x5557_535f_4655_5a5a, true)?;
    verify_inner(skip_verus, skip_m2, skip_m3)?;
    if skip_ct_contracts {
        run(cargo().env("RUSTFLAGS", "-D warnings").args([
            "test",
            "--release",
            "-p",
            "xtask",
            "--all-features",
        ]))?;
    } else {
        run(cargo().env("RUSTFLAGS", "-D warnings").args([
            "test",
            "--release",
            "-p",
            "uws-ct-contracts",
            "-p",
            "xtask",
            "--all-features",
        ]))?;
    }
    qemu(&Opts {
        release: true,
        test: true,
        ..Opts::default()
    })?;
    let legacy_log = build_dir().join("qemu-legacy.log");
    let legacy_out = run_qemu_test_disk_with_device(
        &build_dir().join("disk.raw"),
        &legacy_log,
        "virtio-net-pci,netdev=n0,disable-modern=on",
    )?;
    assert_qemu_selftest_markers(&legacy_out, "initialized (legacy I/O", &legacy_log)?;
    eprint!("{legacy_out}");
    eprintln!("xtask: QEMU legacy virtio-net boot test passed");
    test_e2e()
}
