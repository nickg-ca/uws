//! Post-link `BOOTX64.EFI` machine-code proofs for:
//! 1. `scrub_live_secrets()` zeroed-memory postcondition & constant-time execution
//!    (via Verus-verified `uws_x86_ct::concrete::verifier::verify_function_ct_direct`),
//!    covering 100% of writable `.bss` secrets (`5,337,408 B` across `LIVE_NET.isn_secret`,
//!    `LIVE_NET.tls`, and `LIVE_TLS_CFG`, containing all `15` `BufferRw` `M3_SECRET_FIELDS`).
//! 2. CPU exception & panic fault-scrubbing entrypoints (`uws_cpu_exception_handler` on the
//!    16 KiB `IST1` `DF_STACK` via frozen `check_m2_bundle`, and `panic_claim_and_scrub`
//!    under both `IF == false` and `IF == true` entry states).
//! 3. Post-EBS -> `run_network` handoff (`post_ebs_stage_handoff` and the `global_asm!`
//!    trampoline `uws_post_ebs_enter_run_network` linked directly onto the full merged
//!    `run_network` M2 `CertBundle` via frozen `check_m2_bundle`).

use std::collections::HashSet;

use uws_ct_dag::dag::{
    ProofCtx, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, SymDag, abs_word_const, read_reg_local,
    write_reg_local,
};
use uws_ct_dag::pe::{
    CONTENT_REF_LEN, NIC_STRUCT_LEN, PeSections, StaticGlobalRegion, SteadyStatePlacement,
};
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedBlockCert, OwnedCallCert, OwnedCertifiedFunc, OwnedEdgeCert, OwnedFuncCert,
    OwnedSteadyStateLayout, OwnedTermCert, SafetyExplorerConfig, build_inst_hint,
    check_owned_safety_bundle, decode_at_rip, diagnose_owned_bundle,
};
use uws_x86_ct::concrete::verifier::{MemLayout, RelCpu, verify_function_ct_direct};
use uws_x86_ct::isa::model::{AluOp, MemAddr, RelFlags, SecBit, SecByte, Width, X86Inst};
use uws_x86_ct::symbolic::block::check_symbolic_block_cert;
use uws_x86_ct::symbolic::cert::{
    BlockCert, CalleeMemTransfer, CalleeRegionBind, FuncCert, SymbolicPolicy, check_func_wf_exec,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, MemRegionSpec, RegionDefault, RegionKind, SymFlags, SymNode, TrackedMemByte,
};
use uws_x86_ct::symbolic::step::{StepBlockCtx, SymCoreState, step_sym_inst};

use crate::boundaries::{ensure_safety_func_stack_steps, ensure_safety_rsp_bounds_in_func};
use crate::secrecy_policy::{
    BUDDY_TX_SEC_BYTES, EXPECTED_TOTAL_SECRET_BYTES, LIVE_DRBG_BYTES, LIVE_NET_BYTES,
    LIVE_NET_TLS_BYTES, LIVE_TLS_CFG_BYTES, M3_SECRET_FIELDS,
};
use crate::steady_state::{
    build_uws_irq_eoi_isr_cert, compute_transitive_static_refs, find_symbol_vma,
};
use crate::verify_no_reloc_touches_analysed_bytes;

pub const LIVE_NET_ISN_SECRET_OFFSET: u64 = 0x00;
pub const LIVE_NET_ISN_SECRET_LEN: u64 = 32;
pub const LIVE_NET_TLS_OFFSET: u64 = 0x68;
pub const SCRUB_DEFAULT_MAX_STEPS: usize = 12_000_000;
pub const SCRUB_EXPECTED_ZEROED_BYTES: usize = (LIVE_NET_ISN_SECRET_LEN
    + LIVE_NET_TLS_BYTES
    + LIVE_TLS_CFG_BYTES
    + LIVE_DRBG_BYTES
    + BUDDY_TX_SEC_BYTES) as usize;
pub const SCRUB_EXPECTED_RW_SECRET_FIELDS: usize = 18;
pub const SCRUB_EXPECTED_RW_SECRET_BYTES: u64 = 2_143_056 + BUDDY_TX_SEC_BYTES;

pub const DF_GUARD_BYTES: u64 = 4096;
pub const DF_STACK_USABLE_BYTES: u64 = 16_384;
/// Hardware exception push (40 B frame + 8 B error code) + vector (8 B) + `and rsp, -16` (8 B)
/// + `call uws_cpu_exception_handler` return address (8 B) = 72 B below `df_stack_top`.
pub const DF_EXC_FRAME_BYTES: u64 = 72;
pub const DF_HANDLER_STACK_FRAME_BYTES: u64 = DF_STACK_USABLE_BYTES - DF_EXC_FRAME_BYTES;

pub const KERNEL_STACK_TOP_OFFSET: u64 = 4096 + 512 * 1024; // 528_384
pub const FAULT_SENTINEL_RIP: u64 = 0x0000_dead_cafe_0000;
pub const DEFAULT_HANDOFF_MAX_STACK_BYTES: u64 = 16 * 1024;

#[derive(Clone, Debug)]
pub struct ScrubVerifyStats {
    pub entry_rip: u64,
    pub live_net_base: u64,
    pub live_tls_cfg_base: u64,
    pub isn_secret_zeroed_bytes: usize,
    pub tls_pool_zeroed_bytes: usize,
    pub tls_cfg_zeroed_bytes: usize,
    pub total_zeroed_bytes: usize,
    pub rw_secret_fields_covered: usize,
    pub rw_secret_bytes_covered: u64,
    pub rdata_secret_fields: usize,
    pub rdata_secret_bytes: u64,
    pub code_span_len: usize,
}

#[derive(Clone, Debug)]
pub struct FaultCertSummary {
    pub entry_rip: u64,
    pub df_stack_base: u64,
    pub df_stack_top: u64,
    pub num_funcs: usize,
    pub total_blocks: usize,
    pub total_insts: usize,
    pub max_stack_bytes: u64,
    pub stack_headroom_bytes: u64,
    pub indirect_branches: usize,
}

#[derive(Clone, Debug)]
pub struct PanicCertSummary {
    pub entry_rip: u64,
    pub num_funcs: usize,
    pub total_blocks: usize,
    pub total_insts: usize,
    pub max_stack_bytes: u64,
    pub indirect_branches: usize,
    pub if_false_verified: bool,
    pub if_true_verified: bool,
}

#[derive(Clone, Debug)]
pub struct StageHandoffSummary {
    pub entry_rip: u64,
    pub num_funcs: usize,
    pub total_blocks: usize,
    pub total_insts: usize,
    pub max_stack_bytes: u64,
    pub indirect_branches: usize,
}

#[derive(Clone, Debug)]
pub struct TrampolineCertSummary {
    pub entry_rip: u64,
    pub call_ret_rip: u64,
    pub run_network_rip: u64,
    pub stack_top: u64,
    pub nic_base: u64,
    pub content_base: u64,
    pub combined_num_funcs: usize,
    pub if_true_df_true_verified: bool,
}

// ============================================================================
// Shared Symbol / Reloc / Stack Helpers
// ============================================================================

fn find_symbol_exact_or_contains(
    symbols: &[(u64, String)],
    exact: &str,
    contains: &str,
) -> Result<u64, String> {
    if let Some((vma, _)) = symbols.iter().find(|(_, n)| n == exact) {
        return Ok(*vma);
    }
    find_symbol_vma(symbols, contains)
}

fn find_static_exact_or_contains(
    symbols: &[(u64, String)],
    exact: &str,
    contains: &str,
    min_len: u64,
) -> Result<(u64, u64), String> {
    let mut sorted: Vec<(u64, &str)> = symbols
        .iter()
        .map(|(vma, name)| (*vma, name.as_str()))
        .collect();
    sorted.sort_by_key(|(vma, _)| *vma);
    let pos = sorted
        .iter()
        .position(|(_, name)| *name == exact)
        .or_else(|| sorted.iter().position(|(_, name)| name.contains(contains)))
        .ok_or_else(|| format!("missing static symbol `{exact}` (`{contains}`) in linker map"))?;
    let base = sorted[pos].0;
    let next_vma = sorted
        .iter()
        .skip(pos + 1)
        .find(|(v, _)| *v > base)
        .map(|(v, _)| *v);
    let len = match next_vma {
        Some(nv) if nv > base => nv - base,
        _ => min_len,
    };
    Ok((base, len))
}

fn check_code_range_reloc_free(
    pe: &PeSections,
    label: &str,
    start_rip: u64,
    end_rip: u64,
) -> Result<(), String> {
    for &(r_start, r_end) in &pe.reloc_ranges {
        let ov_start = start_rip.max(r_start);
        let ov_end = end_rip.min(r_end as u64);
        if ov_start < ov_end {
            return Err(format!(
                "{label}: PE32+ .reloc [{r_start:#x}, {r_end:#x}) overlaps code [{start_rip:#x}, {end_rip:#x})"
            ));
        }
    }
    Ok(())
}

fn trace_reachable_code_span(pe: &PeSections, entry_rip: u64) -> Result<(u64, u64, usize), String> {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut work: Vec<u64> = vec![entry_rip];
    let mut min_rip = entry_rip;
    let mut max_end = entry_rip;
    while let Some(mut rip) = work.pop() {
        while seen.insert(rip) {
            let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
            let next = rip.wrapping_add(len as u64);
            min_rip = min_rip.min(rip);
            max_end = max_end.max(next);
            match inst {
                X86Inst::Jmp { target } => {
                    if !seen.contains(&target) {
                        work.push(target);
                    }
                    break;
                }
                X86Inst::Jcc { target, .. } => {
                    if !seen.contains(&target) {
                        work.push(target);
                    }
                    rip = next;
                }
                X86Inst::Call { target } => {
                    if !seen.contains(&target) {
                        work.push(target);
                    }
                    rip = next;
                }
                X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                X86Inst::Hlt => {
                    if !seen.contains(&next) {
                        work.push(next);
                    }
                    break;
                }
                _ => {
                    rip = next;
                }
            }
        }
    }
    Ok((min_rip, max_end, seen.len()))
}

fn ranges_disjoint(a_base: u64, a_len: u64, b_base: u64, b_len: u64) -> bool {
    a_len == 0
        || b_len == 0
        || a_base
            .checked_add(a_len)
            .is_some_and(|a_end| a_end <= b_base)
        || b_base
            .checked_add(b_len)
            .is_some_and(|b_end| b_end <= a_base)
}

fn pick_disjoint_stack_base(
    rdata_base: u64,
    rdata_len: u64,
    arena_base: u64,
    arena_len: u64,
    stack_len: u64,
) -> u64 {
    for cand in [
        0x0000_0000_7000_0000u64,
        0x0000_0001_0000_0000u64,
        0x0000_0002_0000_0000u64,
        0x0000_0003_0000_0000u64,
    ] {
        if ranges_disjoint(cand, stack_len, rdata_base, rdata_len)
            && ranges_disjoint(cand, stack_len, arena_base, arena_len)
        {
            return cand;
        }
    }
    arena_base
        .saturating_add(arena_len)
        .saturating_add(0x0010_0000)
        & !0xfffu64
}

fn bundle_max_stack_used(funcs: &[OwnedFuncCert]) -> Result<u64, String> {
    if funcs.is_empty() {
        return Err("empty certified bundle".to_string());
    }
    let n = funcs.len();
    let mut frame_lens: Vec<Option<u64>> = vec![None; n];
    let mut own_useds: Vec<u64> = vec![0; n];
    for (fi, f) in funcs.iter().enumerate() {
        if f.isr_frame_region.is_some() {
            continue;
        }
        let reg0 = f
            .regions
            .first()
            .ok_or_else(|| format!("func[{fi}] `{}` missing StackFrame", f.name))?;
        if reg0.kind != RegionKind::StackFrame {
            return Err(format!(
                "func[{fi}] `{}` regions[0] is {:?}, expected StackFrame",
                f.name, reg0.kind
            ));
        }
        let Some(&SymNode::Const(fl)) = f.func_nodes.get(reg0.len_node as usize) else {
            return Err(format!(
                "func[{fi}] `{}` has non-constant StackFrame length",
                f.name
            ));
        };
        let mut own = 0u64;
        for blk in &f.blocks {
            for hint in &blk.inst_hints {
                for (mc_opt, is_src) in [(&hint.mem_src, true), (&hint.mem_dst, false)] {
                    if let Some(mc) = mc_opt {
                        if mc.region_idx == 0 {
                            match mc.const_off {
                                Some(off) => own = own.max(fl.saturating_sub(off as u64)),
                                None => {
                                    if is_src
                                        && mc.bound_step.is_none()
                                        && mc.off_add_node == 0
                                        && mc.off_node == 0
                                        && mc.wb_add_node == 0
                                    {
                                        continue;
                                    }
                                    own = fl;
                                }
                            }
                        }
                    }
                }
            }
            if let OwnedTermCert::Call(cc) = &blk.term {
                if cc.push_mem.region_idx == 0 {
                    own = match cc.push_mem.const_off {
                        Some(off) => own.max(fl.saturating_sub(off as u64)),
                        None => fl,
                    };
                }
            }
        }
        frame_lens[fi] = Some(fl);
        own_useds[fi] = own;
    }

    fn dfs(
        fi: usize,
        funcs: &[OwnedFuncCert],
        frame_lens: &[Option<u64>],
        own_useds: &[u64],
        memo: &mut [Option<u64>],
        visiting: &mut [bool],
    ) -> Result<u64, String> {
        if let Some(v) = memo[fi] {
            return Ok(v);
        }
        if visiting[fi] {
            return Err(format!(
                "call-graph cycle at func[{fi}] `{}`",
                funcs[fi].name
            ));
        }
        if funcs[fi].isr_frame_region.is_some() {
            return Err(format!(
                "non-IRQ Call targets ISR func[{fi}] `{}`",
                funcs[fi].name
            ));
        }
        let fl =
            frame_lens[fi].ok_or_else(|| format!("missing StackFrame length for func[{fi}]"))?;
        visiting[fi] = true;
        let mut best = own_useds[fi];
        for blk in &funcs[fi].blocks {
            if let OwnedTermCert::Call(cc) = &blk.term {
                let ci = cc.callee_idx as usize;
                let caller_at_call = if cc.push_mem.region_idx == 0 {
                    match cc.push_mem.const_off {
                        Some(off) => fl.saturating_sub(off as u64),
                        None => fl,
                    }
                } else {
                    fl
                };
                let sub = dfs(ci, funcs, frame_lens, own_useds, memo, visiting)?;
                best = best.max(caller_at_call.saturating_add(sub));
            }
        }
        visiting[fi] = false;
        memo[fi] = Some(best);
        Ok(best)
    }

    let mut memo = vec![None; n];
    let mut visiting = vec![false; n];
    dfs(0, funcs, &frame_lens, &own_useds, &mut memo, &mut visiting)
}

fn verify_bundle_no_sti_and_if_zero_after_entry(
    pe: &PeSections,
    label: &str,
    funcs: &[OwnedFuncCert],
    allow_leading_cli_on_root: bool,
) -> Result<(), String> {
    for (fi, f) in funcs.iter().enumerate() {
        if f.isr_frame_region.is_some() {
            continue;
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            let mut cur = blk.entry_core.rip;
            if fi == 0 && bi == 0 && allow_leading_cli_on_root {
                let (inst0, len0) = decode_at_rip(pe.code_base, &pe.code, cur)?;
                let mut cli_idx = 0usize;
                if matches!(inst0, X86Inst::Cli) {
                    cur = cur.wrapping_add(len0 as u64);
                } else if matches!(
                    inst0,
                    X86Inst::AluBin {
                        bin_op: AluOp::Sub,
                        width: Width::W64,
                        dst: uws_x86_ct::isa::model::RegOrMem::Reg(REG_RSP),
                        ..
                    }
                ) {
                    cur = cur.wrapping_add(len0 as u64);
                    let (inst1, len1) = decode_at_rip(pe.code_base, &pe.code, cur)?;
                    if !matches!(inst1, X86Inst::Cli) {
                        return Err(format!(
                            "{label}: root block[0] @ {cur:#x} must execute `cli` immediately after stack prologue, got {inst1:?}"
                        ));
                    }
                    cur = cur.wrapping_add(len1 as u64);
                    cli_idx = 1;
                } else {
                    return Err(format!(
                        "{label}: root block[0] @ {cur:#x} must start with `cli` (or `sub rsp, imm; cli`), got {inst0:?}"
                    ));
                }
                for _ in (cli_idx + 1)..(blk.inst_hints.len() + 1) {
                    let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
                    if matches!(inst, X86Inst::Sti) {
                        return Err(format!(
                            "{label}: forbidden `sti` @ {cur:#x} in func[{fi}] `{}`",
                            f.name
                        ));
                    }
                    cur = cur.wrapping_add(len as u64);
                }
            } else {
                if blk.entry_core.flags.if_flag != AbsFlag::Const(false) {
                    return Err(format!(
                        "{label}: func[{fi}] `{}` block[{bi}] @ {:#x} entered with if_flag={:?} != Const(false)",
                        f.name, blk.entry_core.rip, blk.entry_core.flags.if_flag
                    ));
                }
                for _ in 0..blk.inst_hints.len() + 1 {
                    let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
                    if matches!(inst, X86Inst::Sti) {
                        return Err(format!(
                            "{label}: forbidden `sti` @ {cur:#x} in func[{fi}] `{}`",
                            f.name
                        ));
                    }
                    cur = cur.wrapping_add(len as u64);
                }
            }
        }
    }
    Ok(())
}

/// Verify inductively over the acyclic `check_m2_bundle`-checked call graph that:
/// 1. Root `funcs[0]`'s `StackFrame` (`regions[0]`) is a constant range strictly inside `[min_base, max_end)`.
/// 2. Every non-ISR `Call` binds callee's `regions[0]` (`StackFrame`) into caller's `regions[0]`
///    (`caller_region_idx == 0`), so by `spec_callee_bind_geom_ok` inside `check_m2_bundle`,
///    every concrete callee `StackFrame` stays strictly inside `[min_base, max_end)`.
fn check_func_stack_within(
    label: &str,
    funcs: &[OwnedFuncCert],
    min_base: u64,
    max_end: u64,
) -> Result<(), String> {
    let root = funcs
        .first()
        .ok_or_else(|| format!("{label}: empty bundle"))?;
    let root_r0 = root
        .regions
        .first()
        .ok_or_else(|| format!("{label}: root `{}` missing StackFrame", root.name))?;
    if root_r0.kind != RegionKind::StackFrame {
        return Err(format!(
            "{label}: root `{}` regions[0] is {:?}, expected StackFrame",
            root.name, root_r0.kind
        ));
    }
    let (Some(&SymNode::Const(rb)), Some(&SymNode::Const(rl))) = (
        root.func_nodes.get(root_r0.base_node as usize),
        root.func_nodes.get(root_r0.len_node as usize),
    ) else {
        return Err(format!(
            "{label}: root `{}` has non-constant StackFrame bounds",
            root.name
        ));
    };
    let r_end = rb
        .checked_add(rl)
        .ok_or_else(|| format!("{label}: root `{}` StackFrame end overflow", root.name))?;
    if rb < min_base || r_end > max_end {
        return Err(format!(
            "{label}: root `{}` StackFrame [{rb:#x}, {r_end:#x}) escapes allowed stack [{min_base:#x}, {max_end:#x})",
            root.name
        ));
    }
    for (fi, f) in funcs.iter().enumerate() {
        if f.isr_frame_region.is_some() {
            continue;
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            if let OwnedTermCert::Call(cc) = &blk.term {
                let ci = cc.callee_idx as usize;
                let callee = funcs.get(ci).ok_or_else(|| {
                    format!("{label}: func[{fi}] block[{bi}] dangling callee_idx {ci}")
                })?;
                if callee.regions.first().map(|r| r.kind) != Some(RegionKind::StackFrame) {
                    return Err(format!(
                        "{label}: callee func[{ci}] `{}` regions[0] is not StackFrame",
                        callee.name
                    ));
                }
                let Some(bind0) = cc.region_binds.first() else {
                    return Err(format!(
                        "{label}: func[{fi}] block[{bi}] call to `{}` missing region_binds[0]",
                        callee.name
                    ));
                };
                if bind0.caller_region_idx != 0 {
                    return Err(format!(
                        "{label}: func[{fi}] block[{bi}] call to `{}` binds StackFrame to caller region {} != 0",
                        callee.name, bind0.caller_region_idx
                    ));
                }
            }
        }
    }
    Ok(())
}

fn build_single_func_ref<'a>(f: &'a OwnedFuncCert, blks: &'a [BlockCert<'a>]) -> FuncCert<'a> {
    FuncCert {
        entry_rip: f.entry_rip,
        expected_irq_rip: f.expected_irq_rip,
        isr_frame_region: f.isr_frame_region,
        num_func_vars: f.num_func_vars,
        num_exit_vars: f.num_exit_vars,
        entry_func_node_len: f.entry_func_node_len,
        ret_addr_node: f.ret_addr_node,
        func_nodes: &f.func_nodes,
        preconditions: &f.preconditions,
        precond_steps: &f.precond_steps,
        postconditions: &f.postconditions,
        regions: &f.regions,
        region_invs: &f.region_invs,
        entry_core: f.entry_core,
        entry_overrides: &f.entry_overrides,
        exit_core: f.exit_core,
        exit_overrides: &f.exit_overrides,
        alt_exit: f.alt_exit.as_ref().map(|a| a.as_cert_ref()),
        blocks: blks,
        uses_simd: f.uses_simd,
        block_entry_ymms: &f.block_entry_ymms,
        exit_ymm: f.exit_ymm,
    }
}

// ============================================================================
// 1. Machine-Code Zeroed-Memory & CT Proof for `scrub_live_secrets()`
// ============================================================================

/// Execute `scrub_live_secrets()` through the Verus-verified concrete relational verifier
/// (`uws_x86_ct::concrete::verifier::verify_function_ct_direct`), proving:
/// - Constant-time execution (zero secret-dependent branches/addresses/shifts),
/// - Zero faults and zero memory accesses outside the 3 exact secret `.bss` spans
///   (`LIVE_NET.isn_secret` = `32 B`, `LIVE_NET.tls` = `5,330,944 B`, `LIVE_TLS_CFG` = `6,432 B`),
/// - `DF == false`, MS x64 callee-saved GPR preservation, and exact return to `sentinel_rip`,
/// - Every single byte of all 3 spans (`5,337,408 B` total) equals `SecByte::Public(0)`,
/// - All `15` writable `BufferRw` entries in `M3_SECRET_FIELDS` (`2,142,992 B`) are 100%
///   contained in those verified `SecByte::Public(0)` bytes (and the 1 remaining entry is
///   immutable `.rdata` `RAW_ORIGIN_VERIFY_TOKEN`, `64 B`).
pub fn verify_scrub_live_secrets_zeroization(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<ScrubVerifyStats, String> {
    verify_scrub_live_secrets_zeroization_with_budget(pe, symbols, SCRUB_DEFAULT_MAX_STEPS)
}

pub fn verify_scrub_live_secrets_zeroization_with_budget(
    pe: &PeSections,
    symbols: &[(u64, String)],
    max_steps: usize,
) -> Result<ScrubVerifyStats, String> {
    let scrub_rip =
        find_symbol_exact_or_contains(symbols, "scrub_live_secrets", "scrub_live_secrets")?;
    let (live_net_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NET", "LIVE_NET", LIVE_NET_BYTES)?;
    let (live_tls_cfg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_TLS_CFG", "LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
    let (live_drbg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_DRBG", "LIVE_DRBG", LIVE_DRBG_BYTES)?;
    let (buddy_slabs_active_base, _) =
        find_static_exact_or_contains(symbols, "BUDDY_SLABS_ACTIVE", "BUDDY_SLABS_ACTIVE", 1)?;
    let scrub_buddy_rip =
        find_symbol_exact_or_contains(symbols, "scrub_buddy_tx_sec", "scrub_buddy_tx_sec")?;

    let (span_lo, span_hi, code_span_len) = trace_reachable_code_span(pe, scrub_rip)?;
    check_code_range_reloc_free(pe, "scrub_live_secrets", span_lo, span_hi)?;

    let live_net_end = live_net_base
        .checked_add(LIVE_NET_BYTES)
        .ok_or("LIVE_NET end overflow")?;
    let live_tls_cfg_end = live_tls_cfg_base
        .checked_add(LIVE_TLS_CFG_BYTES)
        .ok_or("LIVE_TLS_CFG end overflow")?;
    let live_drbg_end = live_drbg_base
        .checked_add(LIVE_DRBG_BYTES)
        .ok_or("LIVE_DRBG end overflow")?;
    let arena_base = live_net_base
        .min(live_tls_cfg_base)
        .min(live_drbg_base)
        .min(buddy_slabs_active_base);
    let arena_end = live_net_end
        .max(live_tls_cfg_end)
        .max(live_drbg_end)
        .max(buddy_slabs_active_base.saturating_add(1));
    let arena_len_u64 = arena_end - arena_base;
    if arena_len_u64 > 0x4000_0000 {
        return Err(format!(
            "scrub_live_secrets arena span {arena_len_u64:#x} exceeds verifier 1 GiB limit"
        ));
    }
    let arena_len = arena_len_u64 as usize;

    let isn_span = (
        live_net_base + LIVE_NET_ISN_SECRET_OFFSET,
        LIVE_NET_ISN_SECRET_LEN,
    );
    let tls_span = (live_net_base + LIVE_NET_TLS_OFFSET, LIVE_NET_TLS_BYTES);
    let cfg_span = (live_tls_cfg_base, LIVE_TLS_CFG_BYTES);
    let drbg_span = (live_drbg_base, LIVE_DRBG_BYTES);
    let rw_spans = [isn_span, tls_span, cfg_span, drbg_span];

    // Confirm the 3 mapped spans are pairwise disjoint.
    for i in 0..rw_spans.len() {
        for j in (i + 1)..rw_spans.len() {
            if !ranges_disjoint(rw_spans[i].0, rw_spans[i].1, rw_spans[j].0, rw_spans[j].1) {
                return Err(format!("scrub_live_secrets spans {i} and {j} overlap"));
            }
        }
    }

    let mut arena_perm = vec![0u8; arena_len];
    for &(base, len) in &rw_spans {
        let off = (base - arena_base) as usize;
        let end = off + (len as usize);
        arena_perm[off..end].fill(3u8);
    }
    let active_flag_off = (buddy_slabs_active_base - arena_base) as usize;
    arena_perm[active_flag_off] = 1u8;
    let mut arena = vec![SecByte::Secret; arena_len];
    arena[active_flag_off] = SecByte::Public(0);

    let stack_len: usize = 65_536;
    let stack_base = pick_disjoint_stack_base(
        pe.rdata_base,
        pe.rdata.len() as u64,
        arena_base,
        arena_len_u64,
        stack_len as u64,
    );
    let stack_perm = vec![3u8; stack_len];
    let mut stack = vec![SecByte::Secret; stack_len];
    let entry_rsp = stack_base + (stack_len as u64) - 0x68;
    let ret_off = stack_len - 0x68;
    for b in 0..8usize {
        stack[ret_off + b] = SecByte::Public(((FAULT_SENTINEL_RIP >> (8 * b)) & 0xff) as u8);
    }

    let mut regs = [SecByte::Secret; 128];
    let nv_regs = [3u8, 5, 6, 7, 12, 13, 14, 15];
    for (r_idx, &reg) in nv_regs.iter().enumerate() {
        for b in 0..8usize {
            regs[(reg as usize) * 8 + b] = SecByte::Param((r_idx * 8 + b) as u8);
        }
    }
    for b in 0..8usize {
        regs[32 + b] = SecByte::Public(((entry_rsp >> (8 * b)) & 0xff) as u8);
    }
    let mut cpu = RelCpu {
        regs,
        ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
        flags: RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        },
        rip: scrub_rip,
    };

    let cfg = MemLayout {
        rdata: &pe.rdata,
        rdata_base: pe.rdata_base,
        extra_pub: &[],
        extra_pub_base: 0,
        stack_perm: &stack_perm,
        stack_base,
        arena_perm: &arena_perm,
        arena_base,
    };
    if !cfg.check_wf(stack.len(), arena.len()) {
        return Err("scrub_live_secrets MemLayout::check_wf failed".to_string());
    }

    verify_function_ct_direct(
        &mut cpu,
        &cfg,
        &mut stack,
        &mut arena,
        &pe.code,
        pe.code_base,
        entry_rsp,
        FAULT_SENTINEL_RIP,
        max_steps,
    )
    .map_err(|e| {
        format!(
            "verify_function_ct_direct REJECTED `scrub_live_secrets` @ {scrub_rip:#x}: {:?} at rip={:#x}",
            e.kind, e.rip
        )
    })?;

    if cpu.rip != FAULT_SENTINEL_RIP {
        return Err(format!(
            "scrub_live_secrets exited at {:#x}, expected sentinel {FAULT_SENTINEL_RIP:#x}",
            cpu.rip
        ));
    }
    if cpu.flags.df != SecBit::Public(false) {
        return Err(format!(
            "scrub_live_secrets exited with DF={:?}, expected Public(false)",
            cpu.flags.df
        ));
    }

    // Verify EVERY single byte in all 4 RW spans is `SecByte::Public(0)`.
    for &(label, base, len) in &[
        ("LIVE_NET.isn_secret", isn_span.0, isn_span.1),
        ("LIVE_NET.tls", tls_span.0, tls_span.1),
        ("LIVE_TLS_CFG", cfg_span.0, cfg_span.1),
        ("LIVE_DRBG", drbg_span.0, drbg_span.1),
    ] {
        let start = (base - arena_base) as usize;
        let end = start + (len as usize);
        for (i, &byte) in arena[start..end].iter().enumerate() {
            if byte != SecByte::Public(0) {
                return Err(format!(
                    "scrub_live_secrets failed zeroization: {label}+{i:#x} (vma={:#x}) is {byte:?}, expected Public(0)",
                    base + (i as u64)
                ));
            }
        }
    }

    // Verify zero bytes outside the 4 RW spans (and read-only `BUDDY_SLABS_ACTIVE`) were modified.
    let mut mapped_cursor = 0usize;
    let mut sorted_spans: Vec<(usize, usize)> = rw_spans
        .iter()
        .map(|&(b, l)| {
            let s = (b - arena_base) as usize;
            (s, s + (l as usize))
        })
        .collect();
    sorted_spans.push((active_flag_off, active_flag_off + 1));
    sorted_spans.sort_unstable();
    for (s, e) in sorted_spans {
        if s > mapped_cursor
            && arena[mapped_cursor..s]
                .iter()
                .any(|&b| b != SecByte::Secret)
        {
            return Err("scrub_live_secrets modified unmapped arena gap bytes".to_string());
        }
        mapped_cursor = mapped_cursor.max(e);
    }
    if arena[mapped_cursor..].iter().any(|&b| b != SecByte::Secret) {
        return Err("scrub_live_secrets modified unmapped arena tail bytes".to_string());
    }

    // Also verify `scrub_live_secrets` directly calls `scrub_buddy_tx_sec`, and run
    // `verify_function_ct_direct` on `scrub_buddy_tx_sec` proving ALL `8,192 B` of
    // `BUDDY_TX_SEC_VMA` (`0x1_6020_4000..0x1_6020_6000`) equal `SecByte::Public(0)`.
    let mut saw_buddy_scrub_call = false;
    {
        let mut seen: HashSet<u64> = HashSet::new();
        let mut work = vec![scrub_rip];
        while let Some(mut rip) = work.pop() {
            while seen.insert(rip) {
                let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
                let next = rip.wrapping_add(len as u64);
                match inst {
                    X86Inst::Call { target } if target == scrub_buddy_rip => {
                        saw_buddy_scrub_call = true;
                        rip = next;
                    }
                    X86Inst::Jmp { target } if target == scrub_buddy_rip => {
                        saw_buddy_scrub_call = true;
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if !seen.contains(&target) {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !seen.contains(&target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    _ => {
                        rip = next;
                    }
                }
            }
        }
    }
    if !saw_buddy_scrub_call {
        return Err("scrub_live_secrets does not call scrub_buddy_tx_sec".to_string());
    }
    let (b_lo, b_hi, _) = trace_reachable_code_span(pe, scrub_buddy_rip)?;
    check_code_range_reloc_free(pe, "scrub_buddy_tx_sec", b_lo, b_hi)?;
    let b_arena_base = uws_ct_dag::pe::BUDDY_TX_SEC_BASE;
    let b_arena_len = BUDDY_TX_SEC_BYTES as usize;
    let b_arena_perm = vec![3u8; b_arena_len];
    let mut b_arena = vec![SecByte::Secret; b_arena_len];
    let b_stack_len: usize = 65_536;
    let b_stack_base = pick_disjoint_stack_base(
        pe.rdata_base,
        pe.rdata.len() as u64,
        b_arena_base,
        BUDDY_TX_SEC_BYTES,
        b_stack_len as u64,
    );
    let b_stack_perm = vec![3u8; b_stack_len];
    let mut b_stack = vec![SecByte::Secret; b_stack_len];
    let b_entry_rsp = b_stack_base + (b_stack_len as u64) - 0x68;
    let b_ret_off = b_stack_len - 0x68;
    for b in 0..8usize {
        b_stack[b_ret_off + b] = SecByte::Public(((FAULT_SENTINEL_RIP >> (8 * b)) & 0xff) as u8);
    }
    let mut b_regs = [SecByte::Secret; 128];
    for (r_idx, &reg) in nv_regs.iter().enumerate() {
        for b in 0..8usize {
            b_regs[(reg as usize) * 8 + b] = SecByte::Param((r_idx * 8 + b) as u8);
        }
    }
    for b in 0..8usize {
        b_regs[32 + b] = SecByte::Public(((b_entry_rsp >> (8 * b)) & 0xff) as u8);
    }
    let mut b_cpu = RelCpu {
        regs: b_regs,
        ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
        flags: RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        },
        rip: scrub_buddy_rip,
    };
    let b_cfg = MemLayout {
        rdata: &pe.rdata,
        rdata_base: pe.rdata_base,
        extra_pub: &[],
        extra_pub_base: 0,
        stack_perm: &b_stack_perm,
        stack_base: b_stack_base,
        arena_perm: &b_arena_perm,
        arena_base: b_arena_base,
    };
    if !b_cfg.check_wf(b_stack.len(), b_arena.len()) {
        return Err("scrub_buddy_tx_sec MemLayout::check_wf failed".to_string());
    }
    verify_function_ct_direct(
        &mut b_cpu,
        &b_cfg,
        &mut b_stack,
        &mut b_arena,
        &pe.code,
        pe.code_base,
        b_entry_rsp,
        FAULT_SENTINEL_RIP,
        max_steps,
    )
    .map_err(|e| {
        format!(
            "verify_function_ct_direct REJECTED `scrub_buddy_tx_sec` @ {scrub_buddy_rip:#x}: {:?} at rip={:#x}",
            e.kind, e.rip
        )
    })?;
    if b_cpu.rip != FAULT_SENTINEL_RIP || b_cpu.flags.df != SecBit::Public(false) {
        return Err("scrub_buddy_tx_sec exit state invalid".to_string());
    }
    for (i, &byte) in b_arena.iter().enumerate() {
        if byte != SecByte::Public(0) {
            return Err(format!(
                "scrub_buddy_tx_sec failed zeroization at +{i:#x}: {byte:?}"
            ));
        }
    }

    // Cross-check ALL 20 entries of `M3_SECRET_FIELDS`.
    let mut rw_fields = 0usize;
    let mut rw_bytes = 0u64;
    let mut ro_fields = 0usize;
    let mut ro_bytes = 0u64;
    let mut rx_sec_alias_bytes = 0u64;
    for field in M3_SECRET_FIELDS {
        match field.kind {
            RegionKind::SecretRo => {
                if field.parent_region != "RAW_ORIGIN_VERIFY_TOKEN" {
                    return Err(format!(
                        "unexpected SecretRo field `{}` in M3_SECRET_FIELDS",
                        field.parent_region
                    ));
                }
                ro_fields += 1;
                ro_bytes += field.total_bytes();
            }
            RegionKind::StackArgRo => {
                if field.parent_region != "BUDDY_RX_SEC" {
                    return Err(format!(
                        "unexpected StackArgRo field `{}` in M3_SECRET_FIELDS",
                        field.parent_region
                    ));
                }
                rx_sec_alias_bytes += field.total_bytes();
            }
            RegionKind::BufferRw => {
                if field.parent_region == "BUDDY_TX_SEC" {
                    if field.offset != 0 || field.len as u64 != BUDDY_TX_SEC_BYTES {
                        return Err("BUDDY_TX_SEC field span mismatch".to_string());
                    }
                    rw_fields += 1;
                    rw_bytes += field.total_bytes();
                    continue;
                }
                let parent_base = match field.parent_region {
                    "LIVE_TLS_CFG" => live_tls_cfg_base,
                    "LIVE_DRBG" => live_drbg_base,
                    "LIVE_NET.head" | "LIVE_NET.tls" => {
                        if field.parent_region == "LIVE_NET.tls" {
                            live_net_base + LIVE_NET_TLS_OFFSET
                        } else {
                            live_net_base
                        }
                    }
                    other => {
                        return Err(format!(
                            "scrub_live_secrets does not cover M3_SECRET_FIELDS parent `{other}`"
                        ));
                    }
                };
                for inst in 0..field.instances {
                    let start_vma =
                        parent_base + (inst as u64) * (field.stride as u64) + (field.offset as u64);
                    let end_vma = start_vma + (field.len as u64);
                    if start_vma < arena_base || end_vma > arena_end {
                        return Err(format!(
                            "M3_SECRET_FIELDS `{}`.{}`[{inst}] [{start_vma:#x}, {end_vma:#x}) outside scrub arena",
                            field.parent_region, field.field_name
                        ));
                    }
                    let s = (start_vma - arena_base) as usize;
                    let e = (end_vma - arena_base) as usize;
                    if arena[s..e].iter().any(|&b| b != SecByte::Public(0)) {
                        return Err(format!(
                            "M3_SECRET_FIELDS `{}`.{}`[{inst}] contains non-zero byte after scrub_live_secrets",
                            field.parent_region, field.field_name
                        ));
                    }
                }
                rw_fields += 1;
                rw_bytes += field.total_bytes();
            }
            other => {
                return Err(format!(
                    "unexpected RegionKind {other:?} in M3_SECRET_FIELDS for `{}`",
                    field.parent_region
                ));
            }
        }
    }
    let rx_sec_fields = if rx_sec_alias_bytes > 0 { 1 } else { 0 };
    if rw_fields + ro_fields + rx_sec_fields != M3_SECRET_FIELDS.len()
        || rw_bytes + ro_bytes + rx_sec_alias_bytes != EXPECTED_TOTAL_SECRET_BYTES
    {
        return Err(format!(
            "M3_SECRET_FIELDS accounting mismatch: rw={rw_fields}/{rw_bytes}B, ro={ro_fields}/{ro_bytes}B, rx_alias={rx_sec_alias_bytes}B"
        ));
    }
    if rw_fields != SCRUB_EXPECTED_RW_SECRET_FIELDS || rw_bytes != SCRUB_EXPECTED_RW_SECRET_BYTES {
        return Err(format!(
            "M3_SECRET_FIELDS writable count/bytes changed: got {rw_fields} fields / {rw_bytes} B, expected {SCRUB_EXPECTED_RW_SECRET_FIELDS} / {SCRUB_EXPECTED_RW_SECRET_BYTES} B"
        ));
    }

    let total_zeroed_bytes =
        (isn_span.1 + tls_span.1 + cfg_span.1 + drbg_span.1 + BUDDY_TX_SEC_BYTES) as usize;
    if total_zeroed_bytes != SCRUB_EXPECTED_ZEROED_BYTES {
        return Err(format!(
            "scrub zeroed byte count mismatch: got {total_zeroed_bytes}, expected {SCRUB_EXPECTED_ZEROED_BYTES}"
        ));
    }

    Ok(ScrubVerifyStats {
        entry_rip: scrub_rip,
        live_net_base,
        live_tls_cfg_base,
        isn_secret_zeroed_bytes: isn_span.1 as usize,
        tls_pool_zeroed_bytes: tls_span.1 as usize,
        tls_cfg_zeroed_bytes: cfg_span.1 as usize,
        total_zeroed_bytes,
        rw_secret_fields_covered: rw_fields,
        rw_secret_bytes_covered: rw_bytes,
        rdata_secret_fields: ro_fields,
        rdata_secret_bytes: ro_bytes,
        code_span_len,
    })
}

/// Machine-code zeroization & CT proof for `--features pod-vault` role-dispatched
/// `scrub_live_secrets()` across BOTH hardware-MMU core roles:
/// - **Frontend role (`POD_VAULT_SCRUB_ROLE == 1`)**: `LIVE_TLS_CFG` is **UNMAPPED** (`perm == 0`)
///   in `MemLayout`, proving `scrub_live_secrets` touches 0 vault bytes while zeroing 100% of
///   `LIVE_NET.isn_secret` + `LIVE_NET.tls` + `LIVE_DRBG` (+ calls `scrub_buddy_tx_sec`).
/// - **Vault role (`POD_VAULT_SCRUB_ROLE == 2`)**: `LIVE_NET` is **UNMAPPED** (`perm == 0`)
///   in `MemLayout`, proving `scrub_live_secrets` touches 0 network-pool bytes while zeroing 100%
///   of `LIVE_TLS_CFG` + `LIVE_DRBG` (+ calls `scrub_buddy_tx_sec`).
/// - **`scrub_buddy_tx_sec`**: proves all `8,192 B` of `BUDDY_TX_SEC_VMA` equal `SecByte::Public(0)`.
/// - Cross-checks that the union of both roles + `scrub_buddy_tx_sec` covers 100% of all `18`
///   writable `BufferRw` entries in `M3_SECRET_FIELDS` (`2,151,248 B`).
pub fn verify_pod_vault_scrub_zeroization(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<ScrubVerifyStats, String> {
    verify_pod_vault_scrub_zeroization_with_budget(pe, symbols, SCRUB_DEFAULT_MAX_STEPS)
}

pub fn verify_pod_vault_scrub_zeroization_with_budget(
    pe: &PeSections,
    symbols: &[(u64, String)],
    max_steps: usize,
) -> Result<ScrubVerifyStats, String> {
    let scrub_rip =
        find_symbol_exact_or_contains(symbols, "scrub_live_secrets", "scrub_live_secrets")?;
    let scrub_fe_rip =
        find_symbol_exact_or_contains(symbols, "scrub_frontend_secrets", "scrub_frontend_secrets")?;
    let scrub_vault_rip =
        find_symbol_exact_or_contains(symbols, "scrub_vault_secrets", "scrub_vault_secrets")?;
    let scrub_buddy_rip =
        find_symbol_exact_or_contains(symbols, "scrub_buddy_tx_sec", "scrub_buddy_tx_sec")?;
    let (live_net_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NET", "LIVE_NET", LIVE_NET_BYTES)?;
    let (live_tls_cfg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_TLS_CFG", "LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
    let (live_drbg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_DRBG", "LIVE_DRBG", LIVE_DRBG_BYTES)?;
    let (buddy_slabs_active_base, _) =
        find_static_exact_or_contains(symbols, "BUDDY_SLABS_ACTIVE", "BUDDY_SLABS_ACTIVE", 1)?;
    let (role_base, _) =
        find_static_exact_or_contains(symbols, "POD_VAULT_SCRUB_ROLE", "POD_VAULT_SCRUB_ROLE", 8)?;

    let (span_lo, span_hi, code_span_len) = trace_reachable_code_span(pe, scrub_rip)?;
    check_code_range_reloc_free(pe, "scrub_live_secrets(pod-vault)", span_lo, span_hi)?;

    let isn_span = (
        live_net_base + LIVE_NET_ISN_SECRET_OFFSET,
        LIVE_NET_ISN_SECRET_LEN,
    );
    let tls_span = (live_net_base + LIVE_NET_TLS_OFFSET, LIVE_NET_TLS_BYTES);
    let cfg_span = (live_tls_cfg_base, LIVE_TLS_CFG_BYTES);
    let drbg_span = (live_drbg_base, LIVE_DRBG_BYTES);

    let nv_regs = [3u8, 5, 6, 7, 12, 13, 14, 15];
    let run_role_scrub = |role_val: u64,
                          role_label: &str,
                          rw_spans: &[(u64, u64)]|
     -> Result<(u64, Vec<SecByte>), String> {
        let mut a_lo = buddy_slabs_active_base.min(role_base);
        let mut a_hi = (buddy_slabs_active_base + 1).max(role_base + 8);
        for &(b, l) in rw_spans {
            a_lo = a_lo.min(b);
            a_hi = a_hi.max(b.checked_add(l).ok_or("scrub span overflow")?);
        }
        let arena_len_u64 = a_hi - a_lo;
        if arena_len_u64 > 0x4000_0000 {
            return Err(format!(
                "{role_label}: arena span {arena_len_u64:#x} exceeds verifier 1 GiB limit"
            ));
        }
        let arena_len = arena_len_u64 as usize;
        let mut arena_perm = vec![0u8; arena_len];
        for &(base, len) in rw_spans {
            let off = (base - a_lo) as usize;
            arena_perm[off..off + (len as usize)].fill(3u8);
        }
        let active_off = (buddy_slabs_active_base - a_lo) as usize;
        let role_off = (role_base - a_lo) as usize;
        arena_perm[active_off] = 1u8;
        arena_perm[role_off..role_off + 8].fill(1u8);

        let mut arena = vec![SecByte::Secret; arena_len];
        arena[active_off] = SecByte::Public(0);
        for k in 0..8usize {
            arena[role_off + k] = SecByte::Public(((role_val >> (8 * k)) & 0xff) as u8);
        }

        let stack_len: usize = 65_536;
        let stack_base = pick_disjoint_stack_base(
            pe.rdata_base,
            pe.rdata.len() as u64,
            a_lo,
            arena_len_u64,
            stack_len as u64,
        );
        let stack_perm = vec![3u8; stack_len];
        let mut stack = vec![SecByte::Secret; stack_len];
        let entry_rsp = stack_base + (stack_len as u64) - 0x68;
        let ret_off = stack_len - 0x68;
        for b in 0..8usize {
            stack[ret_off + b] = SecByte::Public(((FAULT_SENTINEL_RIP >> (8 * b)) & 0xff) as u8);
        }
        let mut regs = [SecByte::Secret; 128];
        for (r_idx, &reg) in nv_regs.iter().enumerate() {
            for b in 0..8usize {
                regs[(reg as usize) * 8 + b] = SecByte::Param((r_idx * 8 + b) as u8);
            }
        }
        for b in 0..8usize {
            regs[32 + b] = SecByte::Public(((entry_rsp >> (8 * b)) & 0xff) as u8);
        }
        let mut cpu = RelCpu {
            regs,
            ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
            flags: RelFlags {
                cf: SecBit::Secret,
                pf: SecBit::Secret,
                af: SecBit::Secret,
                zf: SecBit::Secret,
                sf: SecBit::Secret,
                of: SecBit::Secret,
                df: SecBit::Public(false),
            },
            rip: scrub_rip,
        };
        let cfg = MemLayout {
            rdata: &pe.rdata,
            rdata_base: pe.rdata_base,
            extra_pub: &[],
            extra_pub_base: 0,
            stack_perm: &stack_perm,
            stack_base,
            arena_perm: &arena_perm,
            arena_base: a_lo,
        };
        if !cfg.check_wf(stack.len(), arena.len()) {
            return Err(format!("{role_label}: MemLayout::check_wf failed"));
        }
        verify_function_ct_direct(
            &mut cpu,
            &cfg,
            &mut stack,
            &mut arena,
            &pe.code,
            pe.code_base,
            entry_rsp,
            FAULT_SENTINEL_RIP,
            max_steps,
        )
        .map_err(|e| {
            format!(
                "verify_function_ct_direct REJECTED `{role_label}` @ {scrub_rip:#x}: {:?} at rip={:#x}",
                e.kind, e.rip
            )
        })?;
        if cpu.rip != FAULT_SENTINEL_RIP || cpu.flags.df != SecBit::Public(false) {
            return Err(format!("{role_label}: invalid exit state"));
        }
        for &(base, len) in rw_spans {
            let s = (base - a_lo) as usize;
            let e = s + (len as usize);
            if let Some(i) = arena[s..e].iter().position(|&b| b != SecByte::Public(0)) {
                return Err(format!(
                    "{role_label}: non-zero byte at vma={:#x}: {:?}",
                    base + (i as u64),
                    arena[s + i]
                ));
            }
        }
        Ok((a_lo, arena))
    };

    // Role 1 (Frontend Core 2p): `LIVE_TLS_CFG` is UNMAPPED (perm=0)!
    let (fe_base, fe_arena) = run_role_scrub(
        1,
        "scrub_live_secrets[frontend]",
        &[isn_span, tls_span, drbg_span],
    )?;
    // Role 2 (Vault Core 2p+1): `LIVE_NET` is UNMAPPED (perm=0)!
    let (v_base, v_arena) = run_role_scrub(2, "scrub_live_secrets[vault]", &[cfg_span, drbg_span])?;

    // Verify both `scrub_frontend_secrets` and `scrub_vault_secrets` directly invoke `scrub_buddy_tx_sec`.
    let check_calls_buddy = |entry: u64, label: &str| -> Result<(), String> {
        let mut seen: HashSet<u64> = HashSet::new();
        let mut work = vec![entry];
        let mut saw = false;
        while let Some(mut rip) = work.pop() {
            while seen.insert(rip) {
                let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
                let next = rip.wrapping_add(len as u64);
                match inst {
                    X86Inst::Call { target } if target == scrub_buddy_rip => {
                        saw = true;
                        rip = next;
                    }
                    X86Inst::Jmp { target } if target == scrub_buddy_rip => {
                        saw = true;
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if !seen.contains(&target) {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !seen.contains(&target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    _ => rip = next,
                }
            }
        }
        if !saw {
            return Err(format!("{label} does not call scrub_buddy_tx_sec"));
        }
        Ok(())
    };
    check_calls_buddy(scrub_fe_rip, "scrub_frontend_secrets")?;
    check_calls_buddy(scrub_vault_rip, "scrub_vault_secrets")?;

    // Prove `scrub_buddy_tx_sec` zeroes all `8,192 B` of `BUDDY_TX_SEC_VMA`.
    let (b_lo, b_hi, _) = trace_reachable_code_span(pe, scrub_buddy_rip)?;
    check_code_range_reloc_free(pe, "scrub_buddy_tx_sec", b_lo, b_hi)?;
    let b_arena_base = uws_ct_dag::pe::BUDDY_TX_SEC_BASE;
    let b_arena_len = BUDDY_TX_SEC_BYTES as usize;
    let b_arena_perm = vec![3u8; b_arena_len];
    let mut b_arena = vec![SecByte::Secret; b_arena_len];
    let b_stack_len: usize = 65_536;
    let b_stack_base = pick_disjoint_stack_base(
        pe.rdata_base,
        pe.rdata.len() as u64,
        b_arena_base,
        BUDDY_TX_SEC_BYTES,
        b_stack_len as u64,
    );
    let b_stack_perm = vec![3u8; b_stack_len];
    let mut b_stack = vec![SecByte::Secret; b_stack_len];
    let b_entry_rsp = b_stack_base + (b_stack_len as u64) - 0x68;
    let b_ret_off = b_stack_len - 0x68;
    for b in 0..8usize {
        b_stack[b_ret_off + b] = SecByte::Public(((FAULT_SENTINEL_RIP >> (8 * b)) & 0xff) as u8);
    }
    let mut b_regs = [SecByte::Secret; 128];
    for (r_idx, &reg) in nv_regs.iter().enumerate() {
        for b in 0..8usize {
            b_regs[(reg as usize) * 8 + b] = SecByte::Param((r_idx * 8 + b) as u8);
        }
    }
    for b in 0..8usize {
        b_regs[32 + b] = SecByte::Public(((b_entry_rsp >> (8 * b)) & 0xff) as u8);
    }
    let mut b_cpu = RelCpu {
        regs: b_regs,
        ymm: uws_x86_ct::concrete::verifier::init_ms_x64_ymm(),
        flags: RelFlags {
            cf: SecBit::Secret,
            pf: SecBit::Secret,
            af: SecBit::Secret,
            zf: SecBit::Secret,
            sf: SecBit::Secret,
            of: SecBit::Secret,
            df: SecBit::Public(false),
        },
        rip: scrub_buddy_rip,
    };
    let b_cfg = MemLayout {
        rdata: &pe.rdata,
        rdata_base: pe.rdata_base,
        extra_pub: &[],
        extra_pub_base: 0,
        stack_perm: &b_stack_perm,
        stack_base: b_stack_base,
        arena_perm: &b_arena_perm,
        arena_base: b_arena_base,
    };
    if !b_cfg.check_wf(b_stack.len(), b_arena.len()) {
        return Err("scrub_buddy_tx_sec MemLayout::check_wf failed".to_string());
    }
    verify_function_ct_direct(
        &mut b_cpu,
        &b_cfg,
        &mut b_stack,
        &mut b_arena,
        &pe.code,
        pe.code_base,
        b_entry_rsp,
        FAULT_SENTINEL_RIP,
        max_steps,
    )
    .map_err(|e| {
        format!(
            "verify_function_ct_direct REJECTED `scrub_buddy_tx_sec` @ {scrub_buddy_rip:#x}: {:?} at rip={:#x}",
            e.kind, e.rip
        )
    })?;
    if b_cpu.rip != FAULT_SENTINEL_RIP || b_cpu.flags.df != SecBit::Public(false) {
        return Err("scrub_buddy_tx_sec exit state invalid".to_string());
    }
    if let Some(i) = b_arena.iter().position(|&b| b != SecByte::Public(0)) {
        return Err(format!(
            "scrub_buddy_tx_sec failed zeroization at +{i:#x}: {:?}",
            b_arena[i]
        ));
    }

    // Cross-check union of Frontend + Vault + Buddy covers ALL 20 entries of `M3_SECRET_FIELDS`.
    let mut rw_fields = 0usize;
    let mut rw_bytes = 0u64;
    let mut ro_fields = 0usize;
    let mut ro_bytes = 0u64;
    let mut rx_sec_alias_bytes = 0u64;
    for field in M3_SECRET_FIELDS {
        match field.kind {
            RegionKind::SecretRo => {
                ro_fields += 1;
                ro_bytes += field.total_bytes();
            }
            RegionKind::StackArgRo => {
                rx_sec_alias_bytes += field.total_bytes();
            }
            RegionKind::BufferRw => {
                if field.parent_region == "BUDDY_TX_SEC" {
                    rw_fields += 1;
                    rw_bytes += field.total_bytes();
                    continue;
                }
                let (parent_base, check_base, check_arena): (u64, u64, &[SecByte]) =
                    match field.parent_region {
                        "LIVE_TLS_CFG" => (live_tls_cfg_base, v_base, &v_arena),
                        "LIVE_DRBG" => (live_drbg_base, v_base, &v_arena),
                        "LIVE_NET.head" => (live_net_base, fe_base, &fe_arena),
                        "LIVE_NET.tls" => (live_net_base + LIVE_NET_TLS_OFFSET, fe_base, &fe_arena),
                        other => {
                            return Err(format!(
                                "pod-vault scrub does not cover M3_SECRET_FIELDS parent `{other}`"
                            ));
                        }
                    };
                for inst in 0..field.instances {
                    let start_vma =
                        parent_base + (inst as u64) * (field.stride as u64) + (field.offset as u64);
                    let end_vma = start_vma + (field.len as u64);
                    let s = (start_vma - check_base) as usize;
                    let e = (end_vma - check_base) as usize;
                    if check_arena[s..e].iter().any(|&b| b != SecByte::Public(0)) {
                        return Err(format!(
                            "pod-vault scrub left non-zero byte in `{}`.{}`[{inst}]",
                            field.parent_region, field.field_name
                        ));
                    }
                }
                rw_fields += 1;
                rw_bytes += field.total_bytes();
            }
            other => {
                return Err(format!(
                    "unexpected RegionKind {other:?} in M3_SECRET_FIELDS"
                ));
            }
        }
    }
    let rx_sec_fields = if rx_sec_alias_bytes > 0 { 1 } else { 0 };
    if rw_fields + ro_fields + rx_sec_fields != M3_SECRET_FIELDS.len()
        || rw_bytes + ro_bytes + rx_sec_alias_bytes != EXPECTED_TOTAL_SECRET_BYTES
        || rw_fields != SCRUB_EXPECTED_RW_SECRET_FIELDS
        || rw_bytes != SCRUB_EXPECTED_RW_SECRET_BYTES
    {
        return Err(format!(
            "pod-vault M3_SECRET_FIELDS accounting mismatch: rw={rw_fields}/{rw_bytes}B"
        ));
    }

    let total_zeroed_bytes =
        (isn_span.1 + tls_span.1 + cfg_span.1 + drbg_span.1 + BUDDY_TX_SEC_BYTES) as usize;
    Ok(ScrubVerifyStats {
        entry_rip: scrub_rip,
        live_net_base,
        live_tls_cfg_base,
        isn_secret_zeroed_bytes: isn_span.1 as usize,
        tls_pool_zeroed_bytes: tls_span.1 as usize,
        tls_cfg_zeroed_bytes: cfg_span.1 as usize,
        total_zeroed_bytes,
        rw_secret_fields_covered: rw_fields,
        rw_secret_bytes_covered: rw_bytes,
        rdata_secret_fields: ro_fields,
        rdata_secret_bytes: ro_bytes,
        code_span_len,
    })
}

// ============================================================================
// 2. Shared Static Globals Helper for Fault / Panic / Stage-Handoff Proofs
// ============================================================================

fn collect_fault_globals(symbols: &[(u64, String)]) -> Result<Vec<StaticGlobalRegion>, String> {
    let (exc_active_base, _) =
        find_static_exact_or_contains(symbols, "EXC_ACTIVE", "EXC_ACTIVE", 1)?;
    let (exc_scrub_base, _) =
        find_static_exact_or_contains(symbols, "EXC_SCRUB_DONE", "EXC_SCRUB_DONE", 1)?;
    let (live_net_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NET", "LIVE_NET", LIVE_NET_BYTES)?;
    let (live_tls_cfg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_TLS_CFG", "LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
    let (live_drbg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_DRBG", "LIVE_DRBG", LIVE_DRBG_BYTES)?;
    let lapic_active_opt =
        find_static_exact_or_contains(symbols, "LAPIC_ACTIVE", "LAPIC_ACTIVE", 1).ok();

    let mut globals = vec![
        StaticGlobalRegion {
            name: "EXC_ACTIVE",
            base: exc_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "EXC_SCRUB_DONE",
            base: exc_scrub_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_NET.isn_and_tls",
            base: live_net_base,
            len: LIVE_NET_TLS_OFFSET + LIVE_NET_TLS_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_TLS_CFG",
            base: live_tls_cfg_base,
            len: LIVE_TLS_CFG_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_DRBG",
            base: live_drbg_base,
            len: LIVE_DRBG_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "MMIO_LAPIC",
            base: uws_ct_dag::pe::MMIO_LAPIC_BASE,
            len: uws_ct_dag::pe::MMIO_LAPIC_LEN,
            is_dma: true,
            is_sink: false,
        },
    ];
    if let Some((lapic_active_base, _)) = lapic_active_opt {
        globals.push(StaticGlobalRegion {
            name: "LAPIC_ACTIVE",
            base: lapic_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Ok((buddy_active_base, _)) =
        find_static_exact_or_contains(symbols, "BUDDY_SLABS_ACTIVE", "BUDDY_SLABS_ACTIVE", 1)
    {
        globals.push(StaticGlobalRegion {
            name: "BUDDY_SLABS_ACTIVE",
            base: buddy_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Ok((pv_role_base, _)) =
        find_static_exact_or_contains(symbols, "POD_VAULT_SCRUB_ROLE", "POD_VAULT_SCRUB_ROLE", 8)
    {
        globals.push(StaticGlobalRegion {
            name: "POD_VAULT_SCRUB_ROLE",
            base: pv_role_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        });
    }
    globals.push(StaticGlobalRegion {
        name: "BUDDY_TX_SEC",
        base: uws_ct_dag::pe::BUDDY_TX_SEC_BASE,
        len: BUDDY_TX_SEC_BYTES,
        is_dma: false,
        is_sink: false,
    });
    Ok(globals)
}

fn build_fault_regions_dag(
    pe: &PeSections,
    stack_base: u64,
    stack_frame_len: u64,
    ret_slot_addr: u64,
    sentinel_rip: u64,
    globals: &[StaticGlobalRegion],
    extra_ro_regions: &[(u64, u64)],
) -> (SymDag, u16, Vec<MemRegionSpec>) {
    let mut dag = SymDag::new(0);
    let _c0 = dag.const_u64(0);
    let _c1 = dag.const_u64(1);
    let ret_addr_node = dag.const_u64(sentinel_rip);
    let sb_node = dag.const_u64(stack_base);
    let sl_node = dag.const_u64(stack_frame_len);
    let ret_base_node = dag.const_u64(ret_slot_addr);
    let eight_n = dag.const_u64(8);

    let mut regions = vec![
        MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: sb_node,
            len_node: sl_node,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec {
            kind: RegionKind::StackRetAddr {
                ret_node: ret_addr_node,
            },
            base_node: ret_base_node,
            len_node: eight_n,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        },
    ];
    if !pe.rdata.is_empty() {
        let b = dag.const_u64(pe.rdata_base);
        let l = dag.const_u64(pe.rdata.len() as u64);
        regions.push(MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: b,
            len_node: l,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }
    for g in globals {
        let b = dag.const_u64(g.base);
        let l = dag.const_u64(g.len);
        regions.push(MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: b,
            len_node: l,
            default_class: RegionDefault::PubUnknown,
            is_sink: g.is_sink,
            is_dma: g.is_dma,
        });
    }
    for &(base, len) in extra_ro_regions {
        let b = dag.const_u64(base);
        let l = dag.const_u64(len);
        regions.push(MemRegionSpec {
            kind: RegionKind::StackArgRo,
            base_node: b,
            len_node: l,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        });
    }
    let _rsp_plus_8 = dag.addr_offset(ret_base_node, 8);
    let _top_c = dag.const_u64(ret_slot_addr + 8);
    (dag, ret_addr_node, regions)
}

fn verify_exc_common_stub(
    pe: &PeSections,
    symbols: &[(u64, String)],
    handler_rip: u64,
) -> Result<(), String> {
    let common_rip = find_symbol_exact_or_contains(symbols, "uws_exc_common", "uws_exc_common")?;

    // Verify all 32 per-vector IDT exception entry stubs (`uws_exc_0..uws_exc_31`) normalize
    // the stack frame to `56 B` below stack top (`[vec, err, rip, cs, rflags, rsp, ss]`) and
    // jump directly to `uws_exc_common`.
    for vec_idx in 0u64..32u64 {
        let sym = format!("uws_exc_{vec_idx}");
        let stub_rip = find_symbol_exact_or_contains(symbols, &sym, &sym)?;
        let has_hw_err = matches!(vec_idx, 8 | 10 | 11 | 12 | 13 | 14 | 17 | 21 | 29 | 30);
        let mut s_cur = stub_rip;
        if !has_hw_err {
            let (p0, l0) = decode_at_rip(pe.code_base, &pe.code, s_cur)?;
            if !matches!(
                p0,
                X86Inst::Push {
                    src_op: uws_x86_ct::isa::model::Operand::Imm(0)
                }
            ) {
                return Err(format!("{sym} @ {s_cur:#x}: expected `push 0`, got {p0:?}"));
            }
            s_cur = s_cur.wrapping_add(l0 as u64);
        }
        let (pv, lv) = decode_at_rip(pe.code_base, &pe.code, s_cur)?;
        if !matches!(
            pv,
            X86Inst::Push {
                src_op: uws_x86_ct::isa::model::Operand::Imm(v)
            } if v == vec_idx
        ) {
            return Err(format!(
                "{sym} @ {s_cur:#x}: expected `push {vec_idx}`, got {pv:?}"
            ));
        }
        s_cur = s_cur.wrapping_add(lv as u64);
        let (jmp_inst, lj) = decode_at_rip(pe.code_base, &pe.code, s_cur)?;
        if !matches!(jmp_inst, X86Inst::Jmp { target } if target == common_rip) {
            return Err(format!(
                "{sym} @ {s_cur:#x}: expected `jmp uws_exc_common` ({common_rip:#x}), got {jmp_inst:?}"
            ));
        }
        s_cur = s_cur.wrapping_add(lj as u64);
        check_code_range_reloc_free(pe, &sym, stub_rip, s_cur)?;
    }

    let mut cur = common_rip;
    let mut insts = Vec::new();
    for _ in 0..5 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
        insts.push((cur, inst, len));
        cur = cur.wrapping_add(len as u64);
    }
    if !matches!(insts[0].1, X86Inst::Cli) {
        return Err(format!(
            "uws_exc_common @ {common_rip:#x}: expected leading `cli`, got {:?}",
            insts[0].1
        ));
    }
    if !matches!(insts[1].1, X86Inst::Cld) {
        return Err(format!(
            "uws_exc_common @ {common_rip:#x}: expected 2nd inst `cld`, got {:?}",
            insts[1].1
        ));
    }
    for &(idx, exp_reg, exp_disp) in &[(2usize, REG_RDI, 0i64), (3, REG_RSI, 8), (4, REG_RDX, 16)] {
        if !matches!(
            insts[idx].1,
            X86Inst::Mov {
                width: Width::W64,
                dst: uws_x86_ct::isa::model::RegOrMem::Reg(r),
                src_op: uws_x86_ct::isa::model::Operand::Mem(MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp,
                    rip_rel: false,
                }),
                ..
            } if r == exp_reg && disp as i64 == exp_disp
        ) {
            return Err(format!(
                "uws_exc_common[{idx}] @ {:#x}: expected `mov reg{exp_reg}, [rsp + {exp_disp}]`, got {:?}",
                insts[idx].0, insts[idx].1
            ));
        }
    }
    // `mov rcx, cr2` (`0f 20 d1`) is a privileged control-register read outside the user/M2 decoder.
    let cr2_off = (cur - pe.code_base) as usize;
    if pe.code.get(cr2_off..cr2_off + 3) != Some(&[0x0f, 0x20, 0xd1]) {
        return Err(format!(
            "uws_exc_common @ {cur:#x}: expected `mov rcx, cr2` (0f 20 d1), got {:?}",
            pe.code.get(cr2_off..cr2_off + 3)
        ));
    }
    cur += 3;
    let (and_inst, and_len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
    if !matches!(
        and_inst,
        X86Inst::AluBin {
            bin_op: AluOp::And,
            width: Width::W64,
            dst: uws_x86_ct::isa::model::RegOrMem::Reg(REG_RSP),
            src_op: uws_x86_ct::isa::model::Operand::Imm(0xffff_ffff_ffff_fff0),
            ..
        }
    ) {
        return Err(format!(
            "uws_exc_common @ {cur:#x}: expected `and rsp, -16`, got {and_inst:?}"
        ));
    }
    cur = cur.wrapping_add(and_len as u64);
    let (call_inst, call_len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
    if !matches!(call_inst, X86Inst::Call { target } if target == handler_rip) {
        return Err(format!(
            "uws_exc_common @ {cur:#x}: expected `call uws_cpu_exception_handler` ({handler_rip:#x}), got {call_inst:?}"
        ));
    }
    cur = cur.wrapping_add(call_len as u64);
    let (ud2_inst, ud2_len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
    if !matches!(ud2_inst, X86Inst::Ud2) {
        return Err(format!(
            "uws_exc_common @ {cur:#x}: expected trailing `ud2`, got {ud2_inst:?}"
        ));
    }
    cur = cur.wrapping_add(ud2_len as u64);
    check_code_range_reloc_free(pe, "uws_exc_common", common_rip, cur)?;
    Ok(())
}

// ============================================================================
// 3. M2 Certification of `uws_cpu_exception_handler` on 16 KiB `IST1` `DF_STACK`
// ============================================================================

/// Certify `uws_cpu_exception_handler` on the 16 KiB `IST1` `DF_STACK` through frozen
/// `uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle`:
/// - Checks `uws_exc_common` executes `cli; cld; ...; call uws_cpu_exception_handler; ud2`,
/// - Proves `0` indirect branches, `IF == 0` throughout, call-graph acyclicity, and memory safety,
/// - Proves EVERY non-ISR function's `StackFrame` stays strictly within `[df_guard_end, df_stack_top - 64)`
///   (never touching the 4 KiB `df_guard` page below `DF_STACK`!).
pub fn verify_cpu_exception_handler_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<FaultCertSummary, String> {
    let handler_rip = find_symbol_exact_or_contains(
        symbols,
        "uws_cpu_exception_handler",
        "uws_cpu_exception_handler",
    )?;
    let (df_stack_base, _) = find_static_exact_or_contains(
        symbols,
        "DF_STACK",
        "DF_STACK",
        DF_GUARD_BYTES + DF_STACK_USABLE_BYTES,
    )?;
    verify_cpu_exception_handler_m2_on_stack(
        pe,
        symbols,
        handler_rip,
        df_stack_base,
        DF_HANDLER_STACK_FRAME_BYTES,
    )
}

pub fn verify_cpu_exception_handler_m2_on_stack(
    pe: &PeSections,
    symbols: &[(u64, String)],
    handler_rip: u64,
    df_stack_base: u64,
    frame_len: u64,
) -> Result<FaultCertSummary, String> {
    verify_exc_common_stub(pe, symbols, handler_rip)?;
    let df_guard_end = df_stack_base
        .checked_add(DF_GUARD_BYTES)
        .ok_or("DF_STACK guard_end overflow")?;
    let df_stack_top = df_guard_end
        .checked_add(DF_STACK_USABLE_BYTES)
        .ok_or("DF_STACK top overflow")?;
    let entry_rsp = df_stack_top - DF_EXC_FRAME_BYTES;
    if frame_len > DF_HANDLER_STACK_FRAME_BYTES {
        return Err(format!(
            "DF_STACK frame_len {frame_len} exceeds usable {DF_HANDLER_STACK_FRAME_BYTES} B"
        ));
    }
    let frame_base = entry_rsp - frame_len;
    if frame_base < df_guard_end {
        return Err(format!(
            "DF_STACK frame_base {frame_base:#x} encroaches on df_guard_end {df_guard_end:#x}"
        ));
    }

    let globals = collect_fault_globals(symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;

    let (func_static_refs, indirect_branches) =
        compute_transitive_static_refs(pe, symbols, handler_rip, &globals)?;
    if indirect_branches != 0 {
        return Err(format!(
            "M2 fault CFI gate failed: {indirect_branches} indirect branches in `uws_cpu_exception_handler`"
        ));
    }

    let (dag, ret_addr_node, regions) = build_fault_regions_dag(
        pe,
        frame_base,
        frame_len,
        entry_rsp,
        FAULT_SENTINEL_RIP,
        &globals,
        &[],
    );
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_const(entry_rsp),
    );
    let entry_core = SymCoreState {
        regs,
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
        rip: handler_rip,
    };

    let mut layout = OwnedSteadyStateLayout {
        stack_top: df_stack_top,
        run_network_rip: handler_rip,
        isr_entry_rip,
        sentinel_rip: FAULT_SENTINEL_RIP,
        num_func_vars: dag.num_vars,
        func_nodes: dag.nodes.clone(),
        preconditions: Vec::new(),
        regions: regions.clone(),
        region_invs: Vec::new(),
        entry_core,
        entry_overrides: Vec::new(),
    };

    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(120);
    builder.max_total_steps = 2_000_000;
    let isr_postorder_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(OwnedCertifiedFunc::base_only(isr_cert));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: df_stack_top,
        nic_base: 0,
        isr_entry_rip,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs,
    });

    let root_cert = builder.certify_function_with_invs(
        "uws_cpu_exception_handler".to_string(),
        handler_rip,
        dag,
        ret_addr_node,
        Vec::new(),
        regions,
        Vec::new(),
        entry_core,
        Vec::new(),
    )?;
    layout.func_nodes = root_cert.func_nodes.clone();
    layout.region_invs = root_cert.region_invs.clone();
    let (mut funcs, irq_cert_idx) = builder.finalize_safety_bundle(root_cert);
    for (idx, func) in funcs.iter_mut().enumerate() {
        if irq_cert_idx == Some(idx as u16) || func.isr_frame_region.is_some() {
            continue;
        }
        ensure_safety_rsp_bounds_in_func(pe, func)?;
        ensure_safety_func_stack_steps(func, df_stack_top)?;
    }
    layout.func_nodes = funcs[0].func_nodes.clone();
    layout.preconditions = funcs[0].preconditions.clone();
    layout.region_invs = funcs[0].region_invs.clone();

    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        &layout,
        &funcs,
        irq_cert_idx,
    ) {
        let diag = crate::boundaries::check_safety_func_stack_ok_mirror(&funcs[0], df_stack_top)
            .err()
            .unwrap_or_else(|| {
                let mut detail = Vec::new();
                for (fi, f) in funcs.iter().enumerate() {
                    if let Err(e) =
                        crate::boundaries::check_safety_func_stack_ok_mirror(f, df_stack_top)
                    {
                        detail.push(format!("stack[{fi}]: {e}"));
                    }
                    for (bi, _b) in f.blocks.iter().enumerate() {
                        if let Err(e) = crate::boundaries::check_safety_block_exec_mirror(pe, f, bi)
                        {
                            detail.push(format!("block[{fi}.{bi}]: {e}"));
                            break;
                        }
                    }
                }
                if detail.is_empty() {
                    diagnose_owned_bundle(
                        pe.code_base,
                        &pe.code,
                        pe.rdata_base,
                        &pe.rdata,
                        FAULT_SENTINEL_RIP,
                        &funcs,
                    )
                } else {
                    detail.join("; ")
                }
            });
        return Err(format!(
            "frozen `check_m2_bundle` REJECTED `uws_cpu_exception_handler` on DF_STACK: {diag}"
        ));
    }

    // Strict 16 KiB `IST1` `DF_STACK` containment check (never touches `df_guard`).
    check_func_stack_within(
        "uws_cpu_exception_handler",
        &funcs,
        df_guard_end,
        df_stack_top - 64,
    )?;
    verify_bundle_no_sti_and_if_zero_after_entry(pe, "uws_cpu_exception_handler", &funcs, false)?;
    verify_no_reloc_touches_analysed_bytes(pe, "uws_cpu_exception_handler", &funcs)?;

    let used_bytes = bundle_max_stack_used(&funcs)?;
    let max_stack_bytes = DF_EXC_FRAME_BYTES.saturating_add(used_bytes);
    if max_stack_bytes > DF_STACK_USABLE_BYTES {
        return Err(format!(
            "uws_cpu_exception_handler stack usage {max_stack_bytes} B exceeds 16 KiB DF_STACK ({DF_STACK_USABLE_BYTES} B)"
        ));
    }
    let total_blocks = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();

    Ok(FaultCertSummary {
        entry_rip: handler_rip,
        df_stack_base,
        df_stack_top,
        num_funcs: funcs.len(),
        total_blocks,
        total_insts,
        max_stack_bytes,
        stack_headroom_bytes: DF_STACK_USABLE_BYTES.saturating_sub(max_stack_bytes),
        indirect_branches,
    })
}

fn verify_every_block_m2(
    pe: &PeSections,
    label: &str,
    funcs: &[OwnedFuncCert],
    irq_cert_idx: Option<u16>,
    stack_top: u64,
) -> Result<(), String> {
    let code_end_u128 = (pe.code_base as u128) + (pe.code.len() as u128);
    let rdata_end_u128 = (pe.rdata_base as u128) + (pe.rdata.len() as u128);
    if code_end_u128 > (u64::MAX as u128) + 1 || rdata_end_u128 > (u64::MAX as u128) + 1 {
        return Err(format!(
            "{label}: PE code/rdata address range overflows u64"
        ));
    }
    if (FAULT_SENTINEL_RIP as u128) >= (pe.code_base as u128)
        && (FAULT_SENTINEL_RIP as u128) < code_end_u128
    {
        return Err(format!(
            "{label}: FAULT_SENTINEL_RIP {FAULT_SENTINEL_RIP:#x} overlaps .text"
        ));
    }
    let block_vecs: Vec<Vec<BlockCert<'_>>> = funcs
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = funcs
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| build_single_func_ref(f, blks))
        .collect();
    if let Some(root) = func_refs.first() {
        if root.isr_frame_region.is_some()
            || root.alt_exit.is_some()
            || root.func_nodes.get(root.ret_addr_node as usize)
                != Some(&SymNode::Const(FAULT_SENTINEL_RIP))
        {
            return Err(format!(
                "{label}: root FuncCert has invalid ret_addr_node or unexpected ISR/alt_exit shape"
            ));
        }
    }
    // Pass 1: discharge `spec_func_wf(funcs@[fi])` for ALL functions in `func_refs` before
    // invoking `check_symbolic_block_cert` on any block (`block.rs:8133-8135` `requires`).
    for (fi, fref) in func_refs.iter().enumerate() {
        if !check_func_wf_exec(fref, pe.rdata_base, &pe.rdata) {
            return Err(format!(
                "{label}: check_func_wf_exec failed on func[{fi}] `{}`",
                funcs[fi].name
            ));
        }
        if irq_cert_idx != Some(fi as u16) && fref.isr_frame_region.is_none() {
            crate::boundaries::check_safety_func_stack_ok_mirror(&funcs[fi], stack_top)
                .map_err(|e| format!("{label}: func[{fi}] stack check failed: {e}"))?;
        }
    }
    // Pass 2: verify every block through Verus-proved `check_symbolic_block_cert(..., M2)`.
    for (fi, fref) in func_refs.iter().enumerate() {
        for bi in 0..fref.blocks.len() {
            if !check_symbolic_block_cert(
                &func_refs,
                None,
                fi,
                bi,
                &[],
                &pe.code,
                pe.code_base,
                pe.rdata_base,
                &pe.rdata,
                SymbolicPolicy::M2,
            ) {
                let diag = crate::boundaries::check_safety_block_exec_mirror(pe, &funcs[fi], bi)
                    .err()
                    .unwrap_or_else(|| "rejected by check_symbolic_block_cert(M2)".to_string());
                return Err(format!(
                    "{label}: Verus `check_symbolic_block_cert(M2)` REJECTED func[{fi}] `{}` block[{bi}]: {diag}",
                    funcs[fi].name
                ));
            }
        }
    }
    Ok(())
}

/// Certify a returning (possibly also calling diverging `-> !` fatal helpers) root function
/// under `BundleBuilder { m2: Some(...), ... }`, checking EVERY function & block through Verus-
/// verified `check_func_wf_exec` + `check_symbolic_block_cert(..., SymbolicPolicy::M2)`, plus
/// strict acyclic call graph and `check_func_stack_within`.
#[allow(clippy::too_many_arguments)]
fn certify_m2_general_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    label: &str,
    entry_rip: u64,
    stack_top: u64,
    frame_base: u64,
    frame_len: u64,
    ret_slot_addr: u64,
    entry_rsp: u64,
    globals: &[StaticGlobalRegion],
    extra_ro_regions: &[(u64, u64)],
    arg_regs: &[(u8, u64)],
) -> Result<(Vec<OwnedFuncCert>, Option<u16>, usize), String> {
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;
    let (func_static_refs, indirect_branches) =
        compute_transitive_static_refs(pe, symbols, entry_rip, globals)?;
    if indirect_branches != 0 {
        return Err(format!(
            "{label} CFI gate failed: {indirect_branches} indirect branches"
        ));
    }

    let (dag, ret_addr_node, regions) = build_fault_regions_dag(
        pe,
        frame_base,
        frame_len,
        ret_slot_addr,
        FAULT_SENTINEL_RIP,
        globals,
        extra_ro_regions,
    );
    let mut regs = [AbsByte::Secret; 128];
    for &(reg, val) in arg_regs {
        write_reg_local(&mut regs, reg, Width::W64, true, abs_word_const(val));
    }
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_const(entry_rsp),
    );
    let entry_core = SymCoreState {
        regs,
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
        rip: entry_rip,
    };

    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(120);
    builder.max_total_steps = 2_000_000;
    let isr_postorder_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(OwnedCertifiedFunc::base_only(isr_cert));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top,
        nic_base: 0,
        isr_entry_rip,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose: false,
        func_static_refs,
    });

    let root_cert = builder.certify_function_with_invs(
        label.to_string(),
        entry_rip,
        dag,
        ret_addr_node,
        Vec::new(),
        regions,
        Vec::new(),
        entry_core,
        Vec::new(),
    )?;
    let (mut funcs, irq_cert_idx) = builder.finalize_safety_bundle(root_cert);
    for (idx, func) in funcs.iter_mut().enumerate() {
        if irq_cert_idx == Some(idx as u16) || func.isr_frame_region.is_some() {
            continue;
        }
        ensure_safety_rsp_bounds_in_func(pe, func)?;
        ensure_safety_func_stack_steps(func, stack_top)?;
    }

    // Strict topological acyclicity check (`fi < callee_idx` / `fi < isr_idx`).
    for (fi, f) in funcs.iter().enumerate() {
        for blk in &f.blocks {
            match &blk.term {
                OwnedTermCert::Call(cc) => {
                    let ci = cc.callee_idx as usize;
                    if ci <= fi || ci >= funcs.len() || funcs[ci].isr_frame_region.is_some() {
                        return Err(format!(
                            "{label}: non-acyclic or ISR call edge func[{fi}] -> func[{ci}]"
                        ));
                    }
                }
                OwnedTermCert::Hlt(hc) => {
                    if let Some(ic) = &hc.irq {
                        let ii = ic.isr_idx as usize;
                        if ii <= fi || ii >= funcs.len() {
                            return Err(format!(
                                "{label}: non-acyclic IRQ edge func[{fi}] -> func[{ii}]"
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    verify_every_block_m2(pe, label, &funcs, irq_cert_idx, stack_top)?;
    check_func_stack_within(label, &funcs, frame_base, ret_slot_addr + 8)?;
    Ok((funcs, irq_cert_idx, indirect_branches))
}

// ============================================================================
// 4. Certification of `panic_claim_and_scrub` (Both `IF=0` and `IF=1` Entries)
// ============================================================================

/// Certify `panic_claim_and_scrub` under both `IF == false` and `IF == true` entry states:
/// - Verifies `cli` executes before any memory access, branch, or call (either `inst[0]` or
///   immediately after a pure `sub rsp, imm` MS x64 shadow-space prologue),
/// - Verifies `0` indirect branches, `0` `sti` instructions, strict call-graph acyclicity,
///   bounded stack (`<= 16 KiB` usable `DF_STACK`), and `.reloc` cleanliness,
/// - Checks EVERY function & block (including diverging `fatal_reboot_or_halt` and
///   `scrub_live_secrets`) via Verus-verified `check_symbolic_block_cert(..., SymbolicPolicy::M2)`
///   with `IF == false`, AND additionally checks the `cli`-entry suffix block with
///   `IF == true` via `check_symbolic_block_cert(..., SymbolicPolicy::M2)` (`b_idx = 1`).
pub fn verify_panic_claim_and_scrub(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<PanicCertSummary, String> {
    let entry_rip =
        find_symbol_exact_or_contains(symbols, "panic_claim_and_scrub", "panic_claim_and_scrub")?;
    let (inst0, len0) = decode_at_rip(pe.code_base, &pe.code, entry_rip)?;
    let rsp_prologue_sub: Option<u64> = if matches!(inst0, X86Inst::Cli) {
        None
    } else if let X86Inst::AluBin {
        bin_op: AluOp::Sub,
        width: Width::W64,
        dst: uws_x86_ct::isa::model::RegOrMem::Reg(REG_RSP),
        src_op: uws_x86_ct::isa::model::Operand::Imm(imm_sub),
        ..
    } = inst0
    {
        if imm_sub > DF_HANDLER_STACK_FRAME_BYTES {
            return Err(format!(
                "panic_claim_and_scrub @ {entry_rip:#x}: stack prologue `sub rsp, {imm_sub:#x}` exceeds usable DF_STACK"
            ));
        }
        let (inst1, _) = decode_at_rip(pe.code_base, &pe.code, entry_rip + (len0 as u64))?;
        if !matches!(inst1, X86Inst::Cli) {
            return Err(format!(
                "panic_claim_and_scrub @ {entry_rip:#x}: expected `cli` immediately after `sub rsp, imm`, got {inst1:?}"
            ));
        }
        Some(imm_sub)
    } else {
        return Err(format!(
            "panic_claim_and_scrub @ {entry_rip:#x}: expected leading `cli` (or `sub rsp, imm; cli`), got {inst0:?}"
        ));
    };

    let globals = collect_fault_globals(symbols)?;
    let (df_stack_base, _) = find_static_exact_or_contains(
        symbols,
        "DF_STACK",
        "DF_STACK",
        DF_GUARD_BYTES + DF_STACK_USABLE_BYTES,
    )?;
    let df_guard_end = df_stack_base + DF_GUARD_BYTES;
    let df_stack_top = df_guard_end + DF_STACK_USABLE_BYTES;
    let entry_rsp = df_stack_top - DF_EXC_FRAME_BYTES;
    let frame_base = df_guard_end;
    let frame_len = DF_HANDLER_STACK_FRAME_BYTES;

    let (funcs, _irq_idx, indirect_branches) = certify_m2_general_bundle(
        pe,
        symbols,
        "panic_claim_and_scrub",
        entry_rip,
        df_stack_top,
        frame_base,
        frame_len,
        entry_rsp,
        entry_rsp,
        &globals,
        &[],
        &[],
    )?;

    // Also verify the `IF == true` entry starting directly at `cli` through frozen
    // `check_symbolic_block_cert(..., SymbolicPolicy::M2)` (`b_idx = 1` per `block.rs:8280`).
    let (cli_funcs, cli_irq_idx, _) = if let Some(imm_sub) = rsp_prologue_sub {
        let cli_rip = entry_rip + (len0 as u64);
        let post_prologue_rsp = entry_rsp - imm_sub;
        certify_m2_general_bundle(
            pe,
            symbols,
            "panic_claim_and_scrub@cli",
            cli_rip,
            df_stack_top,
            frame_base,
            frame_len,
            entry_rsp,
            post_prologue_rsp,
            &globals,
            &[],
            &[],
        )?
    } else {
        (funcs.clone(), _irq_idx, indirect_branches)
    };
    let mut cli_funcs = cli_funcs;
    let mut if_true_blk = cli_funcs[0].blocks[0].clone();
    if_true_blk.entry_core.flags.if_flag = AbsFlag::Const(true);
    let if_true_idx = cli_funcs[0].blocks.len();
    cli_funcs[0].blocks.push(if_true_blk);
    let _ = cli_irq_idx;
    let block_vecs: Vec<Vec<BlockCert<'_>>> = cli_funcs
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = cli_funcs
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| build_single_func_ref(f, blks))
        .collect();
    if !check_func_wf_exec(&func_refs[0], pe.rdata_base, &pe.rdata)
        || !check_symbolic_block_cert(
            &func_refs,
            None,
            0,
            if_true_idx,
            &[],
            &pe.code,
            pe.code_base,
            pe.rdata_base,
            &pe.rdata,
            SymbolicPolicy::M2,
        )
    {
        return Err(
            "Verus `check_symbolic_block_cert(M2)` REJECTED `panic_claim_and_scrub` with entry IF=true"
                .to_string(),
        );
    }

    verify_bundle_no_sti_and_if_zero_after_entry(pe, "panic_claim_and_scrub", &funcs, true)?;
    verify_no_reloc_touches_analysed_bytes(pe, "panic_claim_and_scrub", &funcs)?;

    let max_stack_bytes = bundle_max_stack_used(&funcs)?;
    if max_stack_bytes > DEFAULT_HANDOFF_MAX_STACK_BYTES {
        return Err(format!(
            "panic_claim_and_scrub stack usage {max_stack_bytes} B exceeds {DEFAULT_HANDOFF_MAX_STACK_BYTES} B"
        ));
    }
    let total_blocks = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();

    Ok(PanicCertSummary {
        entry_rip,
        num_funcs: funcs.len(),
        total_blocks,
        total_insts,
        max_stack_bytes,
        indirect_branches,
        if_false_verified: true,
        if_true_verified: true,
    })
}

// ============================================================================
// 5. Certification of `post_ebs_stage_handoff`
// ============================================================================

/// Certify `post_ebs_stage_handoff(nic: &VirtioNet, content: &Content<'static>)` via Verus-verified
/// `check_symbolic_block_cert(..., SymbolicPolicy::M2)`, proving memory safety, `0` indirect
/// branches, `IF == 0` throughout, acyclic call graph, bounded stack (`<= 16 KiB`), and writes
/// restricted strictly to `LIVE_NIC` (`0x78` B) and `LIVE_CONTENT` (`0x18` B) (plus
/// `LIVE_NET`/`LIVE_TLS_CFG` on the `fatal_boot_sync_abort` mismatch branch).
pub fn verify_post_ebs_stage_handoff(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<StageHandoffSummary, String> {
    let entry_rip =
        find_symbol_exact_or_contains(symbols, "post_ebs_stage_handoff", "post_ebs_stage_handoff")?;
    let (live_nic_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NIC", "LIVE_NIC", NIC_STRUCT_LEN)?;
    let (live_content_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_CONTENT", "LIVE_CONTENT", CONTENT_REF_LEN)?;
    let (live_net_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NET", "LIVE_NET", LIVE_NET_BYTES)?;
    let (live_tls_cfg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_TLS_CFG", "LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
    let (live_drbg_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_DRBG", "LIVE_DRBG", LIVE_DRBG_BYTES)?;

    let mut globals = vec![
        StaticGlobalRegion {
            name: "LIVE_NIC",
            base: live_nic_base,
            len: NIC_STRUCT_LEN,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_CONTENT",
            base: live_content_base,
            len: CONTENT_REF_LEN,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_NET.isn_and_tls",
            base: live_net_base,
            len: LIVE_NET_TLS_OFFSET + LIVE_NET_TLS_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_TLS_CFG",
            base: live_tls_cfg_base,
            len: LIVE_TLS_CFG_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "LIVE_DRBG",
            base: live_drbg_base,
            len: LIVE_DRBG_BYTES,
            is_dma: false,
            is_sink: false,
        },
        StaticGlobalRegion {
            name: "BUDDY_TX_SEC",
            base: uws_ct_dag::pe::BUDDY_TX_SEC_BASE,
            len: BUDDY_TX_SEC_BYTES,
            is_dma: false,
            is_sink: false,
        },
    ];
    if let Ok((buddy_active_base, _)) =
        find_static_exact_or_contains(symbols, "BUDDY_SLABS_ACTIVE", "BUDDY_SLABS_ACTIVE", 1)
    {
        globals.push(StaticGlobalRegion {
            name: "BUDDY_SLABS_ACTIVE",
            base: buddy_active_base,
            len: 1,
            is_dma: false,
            is_sink: false,
        });
    }
    if let Ok((pv_role_base, _)) =
        find_static_exact_or_contains(symbols, "POD_VAULT_SCRUB_ROLE", "POD_VAULT_SCRUB_ROLE", 8)
    {
        globals.push(StaticGlobalRegion {
            name: "POD_VAULT_SCRUB_ROLE",
            base: pv_role_base,
            len: 8,
            is_dma: false,
            is_sink: false,
        });
    }

    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let frame_base = placement.non_isr_stack_floor();
    let frame_len = DEFAULT_HANDOFF_MAX_STACK_BYTES;
    let entry_rsp = frame_base + frame_len;
    let nic_arg_base = entry_rsp + 0x100;
    let content_arg_base = entry_rsp + 0x300;

    let (funcs, _irq_idx, indirect_branches) = certify_m2_general_bundle(
        pe,
        symbols,
        "post_ebs_stage_handoff",
        entry_rip,
        placement.stack_top,
        frame_base,
        frame_len,
        entry_rsp,
        entry_rsp,
        &globals,
        &[
            (nic_arg_base, NIC_STRUCT_LEN),
            (content_arg_base, CONTENT_REF_LEN),
        ],
        &[(REG_RCX, nic_arg_base), (REG_RDX, content_arg_base)],
    )?;

    verify_bundle_no_sti_and_if_zero_after_entry(pe, "post_ebs_stage_handoff", &funcs, false)?;
    verify_no_reloc_touches_analysed_bytes(pe, "post_ebs_stage_handoff", &funcs)?;

    let max_stack_bytes = bundle_max_stack_used(&funcs)?;
    if max_stack_bytes > DEFAULT_HANDOFF_MAX_STACK_BYTES {
        return Err(format!(
            "post_ebs_stage_handoff stack usage {max_stack_bytes} B exceeds {DEFAULT_HANDOFF_MAX_STACK_BYTES} B"
        ));
    }
    let total_blocks = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();

    Ok(StageHandoffSummary {
        entry_rip,
        num_funcs: funcs.len(),
        total_blocks,
        total_insts,
        max_stack_bytes,
        indirect_branches,
    })
}

// ============================================================================
// 6. M2 Certification of `uws_post_ebs_enter_run_network` -> `run_network`
// ============================================================================

/// Decode and validate the exact 7-instruction `uws_post_ebs_enter_run_network` trampoline:
/// `cli; cld; lea rsp, [rip + KERNEL_STACK + 528384]; lea rcx, [rip + LIVE_NIC]; lea rdx, [rip + LIVE_CONTENT]; call run_network; ud2`.
/// Returns `(trampoline_rip, call_ret_rip, run_network_rip, stack_top, nic_base, content_base)`.
pub fn decode_post_ebs_enter_trampoline(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<(u64, u64, u64, u64, u64, u64), String> {
    let tramp_rip = find_symbol_exact_or_contains(
        symbols,
        "uws_post_ebs_enter_run_network",
        "uws_post_ebs_enter_run_network",
    )?;
    let (kstack_base, _) = find_static_exact_or_contains(
        symbols,
        "KERNEL_STACK",
        "KERNEL_STACK",
        KERNEL_STACK_TOP_OFFSET,
    )?;
    let (live_nic_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_NIC", "LIVE_NIC", NIC_STRUCT_LEN)?;
    let (live_content_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_CONTENT", "LIVE_CONTENT", CONTENT_REF_LEN)?;
    let run_network_rip = find_symbol_vma(symbols, "11run_network")?;
    let expected_stack_top = kstack_base
        .checked_add(KERNEL_STACK_TOP_OFFSET)
        .ok_or("KERNEL_STACK + 528384 overflow")?;

    let mut cur = tramp_rip;
    let mut insts = Vec::with_capacity(7);
    for _ in 0..7 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
        let next = cur.wrapping_add(len as u64);
        insts.push((cur, inst, len, next));
        cur = next;
    }

    if !matches!(insts[0].1, X86Inst::Cli) {
        return Err(format!(
            "uws_post_ebs_enter_run_network[0]: expected `cli`, got {:?}",
            insts[0].1
        ));
    }
    if !matches!(insts[1].1, X86Inst::Cld) {
        return Err(format!(
            "uws_post_ebs_enter_run_network[1]: expected `cld`, got {:?}",
            insts[1].1
        ));
    }
    let check_lea_rip_rel = |idx: usize, expected_reg: u8, expected_target: u64, what: &str| {
        match insts[idx].1 {
            X86Inst::Lea { dst_reg, addr, .. }
                if dst_reg == expected_reg
                    && addr.rip_rel
                    && addr.base.is_none()
                    && addr.index.is_none() =>
            {
                let target = insts[idx].3.wrapping_add(addr.disp as u64);
                if target != expected_target {
                    return Err(format!(
                        "uws_post_ebs_enter_run_network[{idx}] ({what}): target {target:#x} != expected {expected_target:#x}"
                    ));
                }
                Ok(())
            }
            other => Err(format!(
                "uws_post_ebs_enter_run_network[{idx}] ({what}): expected RIP-relative `lea`, got {other:?}"
            )),
        }
    };
    check_lea_rip_rel(2, REG_RSP, expected_stack_top, "RSP = kernel_stack_top")?;
    check_lea_rip_rel(3, REG_RCX, live_nic_base, "RCX = &LIVE_NIC")?;
    check_lea_rip_rel(4, REG_RDX, live_content_base, "RDX = &LIVE_CONTENT")?;

    let call_ret_rip = match insts[5].1 {
        X86Inst::Call { target } if target == run_network_rip => insts[5].3,
        other => {
            return Err(format!(
                "uws_post_ebs_enter_run_network[5]: expected `call run_network` ({run_network_rip:#x}), got {other:?}"
            ));
        }
    };
    if !matches!(insts[6].1, X86Inst::Ud2) {
        return Err(format!(
            "uws_post_ebs_enter_run_network[6]: expected `ud2`, got {:?}",
            insts[6].1
        ));
    }
    check_code_range_reloc_free(pe, "uws_post_ebs_enter_run_network", tramp_rip, cur)?;

    Ok((
        tramp_rip,
        call_ret_rip,
        run_network_rip,
        expected_stack_top,
        live_nic_base,
        live_content_base,
    ))
}

/// Resolve the return RIP right after `call run_network` inside `uws_post_ebs_enter_run_network`
/// so `verify_safety_binary` can build `run_network`'s M2 bundle with `sentinel_rip = call_ret_rip`.
pub fn resolve_post_ebs_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _, _) = decode_post_ebs_enter_trampoline(pe, symbols)?;
    Ok(call_ret_rip)
}

fn shift_bundle_func_indices(funcs: &mut [OwnedFuncCert], delta: u16) {
    for f in funcs.iter_mut() {
        for blk in &mut f.blocks {
            match &mut blk.term {
                OwnedTermCert::Call(cc) => cc.callee_idx += delta,
                OwnedTermCert::Hlt(hc) => {
                    if let Some(ref mut ic) = hc.irq {
                        ic.isr_idx += delta;
                    }
                }
                _ => {}
            }
        }
    }
}

/// Certify `uws_post_ebs_enter_run_network` linked directly to the full merged `run_network`
/// M2 `CertBundle` through frozen `check_m2_bundle`:
/// - Proves `cli; cld; lea rsp, [rip + KERNEL_STACK + 528384]; lea rcx, [rip + LIVE_NIC]; lea rdx, [rip + LIVE_CONTENT]; call run_network; ud2`
///   satisfies `run_network`'s exact M2 `SteadyStateLayout` entry contract (`RSP == stack_top - 8`,
///   `RCX == &LIVE_NIC`, `RDX == &LIVE_CONTENT`, `IF == false`, `DF == false`, `[stack_top - 8..stack_top) == ud2_rip`),
/// - Also verifies `IF == true` + `DF == true` entry directly through Verus-verified
///   `uws_x86_ct::symbolic::block::check_symbolic_block_cert` (`b_idx = 1`, `policy = SymbolicPolicy::M2`).
pub fn verify_post_ebs_enter_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    run_net_layout: &OwnedSteadyStateLayout,
    run_net_funcs: &[OwnedFuncCert],
    run_net_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    let (tramp_rip, call_ret_rip, run_network_rip, stack_top, nic_base, content_base) =
        decode_post_ebs_enter_trampoline(pe, symbols)?;

    if run_net_layout.run_network_rip != run_network_rip {
        return Err(format!(
            "trampoline run_network RIP mismatch: {run_network_rip:#x} != layout {:#x}",
            run_net_layout.run_network_rip
        ));
    }
    if run_net_layout.stack_top != stack_top {
        return Err(format!(
            "trampoline stack_top mismatch: {stack_top:#x} != layout {:#x}",
            run_net_layout.stack_top
        ));
    }
    if run_net_layout.sentinel_rip != call_ret_rip {
        return Err(format!(
            "trampoline call_ret_rip {call_ret_rip:#x} != run_network layout sentinel_rip {:#x}",
            run_net_layout.sentinel_rip
        ));
    }
    let Some(rn_root) = run_net_funcs.first() else {
        return Err("empty run_network M2 bundle".to_string());
    };
    if rn_root.entry_rip != run_network_rip {
        return Err("run_network M2 bundle funcs[0] is not run_network".to_string());
    }
    if rn_root.alt_exit.is_some() {
        return Err("run_network M2 bundle unexpectedly has alt_exit".to_string());
    }
    if rn_root.num_exit_vars > rn_root.num_func_vars {
        return Err(format!(
            "run_network M2 bundle has unexpected extra exit vars: {} > {}",
            rn_root.num_exit_vars, rn_root.num_func_vars
        ));
    }

    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    if placement.nic_base != nic_base || placement.content_base != content_base {
        return Err(format!(
            "trampoline arg bases ({nic_base:#x}, {content_base:#x}) != placement ({:#x}, {:#x})",
            placement.nic_base, placement.content_base
        ));
    }

    let rn_efn = rn_root.entry_func_node_len as usize;
    let rn_fn_len = rn_root.func_nodes.len();
    // Build trampoline `FuncCert` reusing `rn_root`'s exact entry `func_nodes[..rn_efn]`,
    // `preconditions`, `precond_steps`, and region table, except `regions[0]` (`StackFrame`)
    // extends to `stack_top` (`[non_isr_floor, stack_top)`) and `regions[1]` (`StackRetAddr`)
    // is dropped (trampoline never returns — `call run_network` writes `ud2_rip` into
    // `[stack_top - 8, stack_top)` and binds it as `run_network`'s `regions[1]`).
    let mut tramp_dag =
        SymDag::from_nodes(rn_root.num_func_vars, rn_root.func_nodes[..rn_efn].to_vec());
    let non_isr_floor = placement.non_isr_stack_floor();
    let full_stack_len = stack_top - non_isr_floor;
    let full_stack_len_n = tramp_dag.const_u64(full_stack_len);
    let ret_addr_node = tramp_dag.const_u64(call_ret_rip);
    let non_isr_floor_n = tramp_dag.const_u64(non_isr_floor);
    let stack_top_n = tramp_dag.const_u64(stack_top);
    let v_rsp_var = tramp_dag.alloc_var();
    let v_rsp_n = tramp_dag.var(v_rsp_var);

    let mut tramp_preconds = rn_root.preconditions.clone();
    let mut tramp_precond_steps = rn_root.precond_steps.clone();
    let lo_idx = tramp_preconds.len() as u16;
    let c_lo = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: non_isr_floor_n,
        b: v_rsp_n,
    };
    tramp_preconds.push(c_lo);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_lo,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: lo_idx },
    });
    let hi_idx = tramp_preconds.len() as u16;
    let c_hi = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: v_rsp_n,
        b: stack_top_n,
    };
    tramp_preconds.push(c_hi);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_hi,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: hi_idx },
    });

    let mut tramp_regions = rn_root.regions.clone();
    tramp_regions[0].len_node = full_stack_len_n;
    let mut tramp_region_invs = rn_root.region_invs.clone();
    for inv in &mut tramp_region_invs {
        if inv.region_idx >= 2 {
            inv.region_idx -= 1;
        }
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region, ..
        } = &mut inv.kind
        {
            if *target_region >= 2 {
                *target_region -= 1;
            }
        }
    }
    let mut tramp_overrides = rn_root.entry_overrides.clone();
    for ov in &mut tramp_overrides {
        if ov.region_idx >= 2 {
            ov.region_idx -= 1;
        }
    }
    tramp_regions.remove(1);

    let mut tramp_ctx = ProofCtx::new(tramp_preconds.clone());
    tramp_ctx.steps = tramp_precond_steps;
    uws_ct_explorer::explorer::prove_all_func_regions_valid(
        &mut tramp_dag,
        &mut tramp_ctx,
        &tramp_regions,
        pe.rdata_base,
        &pe.rdata,
    )?;
    for inv in &mut tramp_region_invs {
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region,
            min_rem_const_node,
            target_len_bound_step,
            ..
        } = &mut inv.kind
        {
            let tgt_len_n = tramp_regions[*target_region as usize].len_node;
            if let Some(st) = tramp_ctx.prove_ule(&mut tramp_dag, *min_rem_const_node, tgt_len_n) {
                *target_len_bound_step = st;
            }
        }
    }
    let tramp_precond_steps = tramp_ctx.steps;

    let find_var_node = |nodes: &[SymNode], v: u16| -> Result<u16, String> {
        nodes
            .iter()
            .position(|n| matches!(*n, SymNode::Var(idx) if idx == v))
            .map(|i| i as u16)
            .ok_or_else(|| format!("missing SymNode::Var({v}) in trampoline DAG"))
    };
    let mut tramp_var_subst = Vec::with_capacity(tramp_dag.num_vars as usize);
    for v in 0..tramp_dag.num_vars {
        tramp_var_subst.push(find_var_node(&tramp_dag.nodes, v)?);
    }
    let callee_var_subst: Vec<u16> = tramp_var_subst[..rn_root.num_func_vars as usize].to_vec();
    let callee_node_map: Vec<u16> = (0..rn_efn as u16).collect();
    let mut full_cal_nm: Vec<u16> = callee_node_map.clone();
    let mut callee_exit_node_map: Vec<u16> = Vec::with_capacity(rn_fn_len - rn_efn);
    if rn_fn_len > rn_efn {
        let embedded = uws_ct_explorer::explorer::embed_nodes_into_dag(
            &rn_root.func_nodes,
            rn_fn_len,
            &callee_var_subst,
            &mut tramp_dag,
        )?;
        for &m in &embedded[rn_efn..rn_fn_len] {
            callee_exit_node_map.push(m);
            full_cal_nm.push(m);
        }
    }

    // Map `run_network`'s diverging postconditions (`Constraint::Ne { a: zero, b: zero }`)
    // into `tramp_dag` so `b_idx = 1` (`ud2`) is provably unreachable under `mapped_post`.
    let mapped_post: Vec<uws_x86_ct::symbolic::domain::Constraint> = rn_root
        .postconditions
        .iter()
        .map(|c| uws_x86_ct::symbolic::domain::map_constraint_exec(*c, &full_cal_nm))
        .collect();
    let mut ud2_assumptions = tramp_preconds.clone();
    ud2_assumptions.extend_from_slice(&mapped_post);
    let ud2_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = ud2_assumptions
        .iter()
        .enumerate()
        .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
            out,
            rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
        })
        .collect();
    let ud2_false_step = ud2_steps
        .iter()
        .position(|st| matches!(st.out, uws_x86_ct::symbolic::domain::Constraint::Ne { a, b } if a == b))
        .ok_or_else(|| {
            format!(
                "run_network M2 bundle postconditions do not contain a syntactic contradiction (`Ne(x, x)`): {:?}",
                rn_root.postconditions
            )
        })? as u16;
    let mut ud2_regs = [AbsByte::Secret; 128];
    for slot in 32..40usize {
        ud2_regs[slot] = match rn_root.exit_core.regs[slot] {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(c) => AbsByte::Const(c),
            AbsByte::Param(_) | AbsByte::CallerXmm(_) => AbsByte::Secret,
            AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                node: full_cal_nm[node as usize],
                byte_idx,
            },
        };
    }
    let ud2_blk = OwnedBlockCert {
        num_vars: tramp_dag.num_vars,
        num_entry_vars: tramp_dag.num_vars,
        num_entry_assumptions: ud2_assumptions.len() as u16,
        fresh_vars: Vec::new(),
        entry_node_len: tramp_dag.nodes.len() as u16,
        nodes: tramp_dag.nodes.clone(),
        assumptions: ud2_assumptions,
        entry_core: SymCoreState {
            regs: ud2_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip: call_ret_rip,
        },
        entry_overrides: Vec::new(),
        steps: ud2_steps,
        inst_hints: Vec::new(),
        term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
            false_step: ud2_false_step,
            alt_step: None,
        }),
    };

    let make_tramp_block = |if_flag: AbsFlag, df_flag: AbsFlag| -> Result<OwnedBlockCert, String> {
        let mut b_dag = SymDag::from_nodes(tramp_dag.num_vars, tramp_dag.nodes.clone());
        let b_assumptions = tramp_preconds.clone();
        let mut b_ctx = ProofCtx::new(b_assumptions.clone());
        b_ctx.import_premises_and_saturate(&mut b_dag);
        let mut b_fresh = Vec::new();

        let mut init_regs = [AbsByte::Secret; 128];
        write_reg_local(
            &mut init_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(v_rsp_n),
        );
        let entry_core = SymCoreState {
            regs: init_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: df_flag,
                if_flag,
            },
            rip: tramp_rip,
        };
        let mut core = entry_core;
        let mut ov_buf = vec![
            TrackedMemByte {
                region_idx: 0,
                off: 0,
                val: AbsByte::Secret,
            };
            uws_x86_ct::symbolic::step::MAX_OVERRIDES
        ];
        let mut ov_len = tramp_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&tramp_overrides);

        let mut inst_hints = Vec::with_capacity(5);
        let mut cur_var = tramp_dag.num_vars;
        for _ in 0..5 {
            let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
            let hint = build_inst_hint(
                &mut b_dag,
                &mut b_ctx,
                &mut b_fresh,
                &mut Vec::new(),
                &tramp_regions,
                &tramp_region_invs,
                pe.rdata_base,
                &pe.rdata,
                &core,
                &ov_buf[..ov_len],
                inst,
                inst_len,
                true,
                false,
                false,
            )?;
            let bctx = StepBlockCtx {
                num_entry_vars: tramp_dag.num_vars,
                fresh_vars: &b_fresh,
                region_invs: &tramp_region_invs,
            };
            let mut bound_load = None;
            if !step_sym_inst(
                &b_dag.nodes,
                b_dag.num_vars,
                &tramp_regions,
                &b_ctx.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &mut ov_buf,
                &mut ov_len,
                bctx,
                &mut cur_var,
                &mut bound_load,
                inst,
                inst_len as u64,
                &hint,
            ) {
                return Err(format!(
                    "trampoline step_sym_inst failed on {inst:?} @ {:#x}",
                    core.rip
                ));
            }
            inst_hints.push(hint);
        }

        // Verify post-prefix state right before `call run_network`.
        if core.flags.if_flag != AbsFlag::Const(false) || core.flags.df != AbsFlag::Const(false) {
            return Err(format!(
                "trampoline failed to clear IF/DF before call: if={:?}, df={:?}",
                core.flags.if_flag, core.flags.df
            ));
        }
        let (call_inst, call_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
        let X86Inst::Call { target } = call_inst else {
            return Err(format!(
                "trampoline inst[5] expected Call, got {call_inst:?}"
            ));
        };
        if target != run_network_rip {
            return Err(format!(
                "trampoline Call target {target:#x} != {run_network_rip:#x}"
            ));
        }
        let fallthrough = core.rip.wrapping_add(call_len as u64);
        if fallthrough != call_ret_rip {
            return Err("trampoline fallthrough mismatch".to_string());
        }

        let aw_rsp = read_reg_local(&core.regs, REG_RSP, Width::W64, true);
        let rsp_hint = b_ctx
            .prove_word_pub_masked(&mut b_dag, &aw_rsp, Width::W64)
            .ok_or("trampoline RSP not public before call")?;
        let new_rsp_val = stack_top - 8;
        let eight_n = b_dag.const_u64(8);
        let new_rsp_raw_node = b_dag.intern(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: rsp_hint.node,
            b: eight_n,
            cf_in: uws_x86_ct::symbolic::domain::AbsFlagPub::Const(false),
        });
        let new_rsp_node = b_dag.const_u64(new_rsp_val);
        let new_rsp_eq_step = b_ctx.prove_eq(&mut b_dag, new_rsp_raw_node, new_rsp_node);
        let push_mem = b_ctx
            .prove_mem_access(
                &mut b_dag,
                &tramp_regions,
                pe.rdata_base,
                &pe.rdata,
                &core.regs,
                MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp: -8,
                    rip_rel: false,
                },
                fallthrough,
                Width::W64,
                false,
            )
            .ok_or("trampoline push_mem proof failed")?;

        let callee_precond_proofs: Vec<u16> = (0..rn_root.preconditions.len())
            .map(|pi| {
                let mc = uws_x86_ct::symbolic::domain::map_constraint_exec(
                    rn_root.preconditions[pi],
                    &callee_node_map,
                );
                b_ctx
                    .steps
                    .iter()
                    .position(|st| st.out == mc)
                    .map(|idx| idx as u16)
                    .ok_or_else(|| format!("missing premise step for run_network precond[{pi}]"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        // Build exact `CalleeRegionBind` for `run_network` (`funcs[1]`).
        let mut region_binds = Vec::with_capacity(rn_root.regions.len());
        // `rn_root.regions[0]` (`StackFrame`) binds to `tramp_regions[0]` at offset `0`.
        let caller_sb_0 = b_dag.addr_offset(tramp_regions[0].base_node, 0);
        let base_eq_0 = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[rn_root.regions[0].base_node as usize],
            caller_sb_0,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: caller_sb_0,
            base_eq_step: base_eq_0,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        // `rn_root.regions[1]` (`StackRetAddr` at `stack_top - 8`) binds to `tramp_regions[0]`
        // at offset `stack_top - 8 - non_isr_floor`.
        let ret_off_in_caller = stack_top - 8 - non_isr_floor;
        let caller_ret_base = b_dag.addr_offset(tramp_regions[0].base_node, ret_off_in_caller);
        let ret_base_eq = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[rn_root.regions[1].base_node as usize],
            caller_ret_base,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(ret_off_in_caller as u32),
            sub_off_node: None,
            sub_base_add_node: caller_ret_base,
            base_eq_step: ret_base_eq,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        for ci in 2..rn_root.regions.len() {
            let caller_r = (ci - 1) as u8;
            let caller_base_add = b_dag.addr_offset(tramp_regions[caller_r as usize].base_node, 0);
            let base_eq = b_ctx.prove_eq(
                &mut b_dag,
                callee_node_map[rn_root.regions[ci].base_node as usize],
                caller_base_add,
            );
            region_binds.push(CalleeRegionBind {
                caller_region_idx: caller_r,
                const_sub_off: Some(0),
                sub_off_node: None,
                sub_base_add_node: caller_base_add,
                base_eq_step: base_eq,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            });
        }

        // Compute exact `entry_reg_eq_steps` matching `rn_root.entry_core.regs` against
        // post-push registers (`RSP == stack_top - 8`, `RCX == nic_base`, `RDX == content_base`).
        let mut post_push_regs = core.regs;
        write_reg_local(
            &mut post_push_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(new_rsp_node),
        );
        let mut entry_reg_eq_steps = [None; 128];
        for slot in 0..128usize {
            let cal_b = rn_root.entry_core.regs[slot];
            let cur_b = post_push_regs[slot];
            if let (
                AbsByte::PubExpr {
                    node: cn,
                    byte_idx: cb,
                },
                AbsByte::PubExpr {
                    node: hn,
                    byte_idx: hb,
                },
            ) = (cal_b, cur_b)
            {
                let mapped_cn = callee_node_map[cn as usize];
                if cb == hb && mapped_cn != hn {
                    entry_reg_eq_steps[slot] = b_ctx.prove_eq(&mut b_dag, hn, mapped_cn);
                }
            }
        }
        // Handle 64-bit constant GPRs (`RCX`, `RDX`, `RSP`).
        for reg in [REG_RCX, REG_RDX, REG_RSP] {
            let base_slot = (reg as usize) * 8;
            let mut expected: u64 = 0;
            let mut all_const = true;
            for k in 0..8usize {
                if let AbsByte::Const(bk) = rn_root.entry_core.regs[base_slot + k] {
                    expected |= (bk as u64) << (8 * k);
                } else {
                    all_const = false;
                }
            }
            if all_const {
                let exp_n = b_dag.const_u64(expected);
                for k in 0..8usize {
                    if let AbsByte::PubExpr { node: hn, byte_idx } = post_push_regs[base_slot + k] {
                        if byte_idx as usize == k && hn != exp_n {
                            entry_reg_eq_steps[base_slot + k] =
                                b_ctx.prove_eq(&mut b_dag, hn, exp_n);
                        }
                    }
                }
            }
        }

        let ret_const_n = b_dag.const_u64(call_ret_rip);
        let mapped_ret_n = callee_node_map[rn_root.ret_addr_node as usize];
        let ret_addr_eq_step = b_ctx.prove_eq(&mut b_dag, mapped_ret_n, ret_const_n);

        // Build `ret_edge` targeting the provably unreachable `ud2` block (`b_idx = 1`).
        let mut edge_hyps = tramp_preconds.clone();
        let mut edge_hyp_sources: Vec<Option<u16>> =
            Vec::with_capacity(tramp_preconds.len() + mapped_post.len());
        for (pi, &pc) in tramp_preconds.iter().enumerate() {
            let si = b_ctx
                .steps
                .iter()
                .position(|st| st.out == pc)
                .ok_or_else(|| format!("missing step for tramp_precond[{pi}]"))?
                as u16;
            edge_hyp_sources.push(Some(si));
        }
        for &mc in &mapped_post {
            edge_hyps.push(mc);
            edge_hyp_sources.push(None);
        }
        let edge_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = edge_hyps
            .iter()
            .enumerate()
            .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
                out,
                rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
            })
            .collect();
        let assumption_proofs: Vec<u16> = (0..ud2_blk.assumptions.len() as u16).collect();
        let ret_edge = OwnedEdgeCert {
            target_block: 1,
            var_subst: tramp_var_subst.clone(),
            node_map: (0..tramp_dag.nodes.len() as u16).collect(),
            edge_hyps,
            edge_hyp_sources,
            edge_steps,
            assumption_proofs,
            reg_eq_steps: [None; 128],
            flag_eq_steps: [None; 8],
            ov_eq_steps: Vec::new(),
        };
        let call_cert = OwnedCallCert {
            callee_idx: 1,
            rsp_hint,
            new_rsp_raw_node,
            new_rsp_node,
            new_rsp_eq_step,
            push_mem,
            ret_addr_const_node: ret_const_n,
            ret_addr_eq_step,
            callee_var_subst: callee_var_subst.clone(),
            callee_node_map: callee_node_map.clone(),
            callee_precond_proofs,
            entry_reg_eq_steps,
            entry_flag_eq_steps: [None; 8],
            entry_ov_eq_steps: vec![None; rn_root.entry_overrides.len()],
            region_binds,
            exit_mem_transfers: Vec::<CalleeMemTransfer>::new(),
            callee_exit_var_nodes: Vec::new(),
            callee_exit_node_map: callee_exit_node_map.clone(),
            ret_edge,
            alt_ret: None,
        };

        let blk = OwnedBlockCert {
            num_vars: tramp_dag.num_vars,
            num_entry_vars: tramp_dag.num_vars,
            num_entry_assumptions: b_assumptions.len() as u16,
            fresh_vars: b_fresh,
            entry_node_len: tramp_dag.nodes.len() as u16,
            nodes: b_dag.nodes,
            assumptions: b_assumptions,
            entry_core,
            entry_overrides: tramp_overrides.clone(),
            steps: b_ctx.steps,
            inst_hints,
            term: OwnedTermCert::Call(Box::new(call_cert)),
        };
        Ok(blk)
    };

    let blk0 = make_tramp_block(AbsFlag::Const(false), AbsFlag::Secret)?;
    let blk_if_true = make_tramp_block(AbsFlag::Const(true), AbsFlag::Const(true))?;
    let tramp_entry_core = blk0.entry_core;
    let tramp_cert = OwnedFuncCert {
        name: "uws_post_ebs_enter_run_network".to_string(),
        entry_rip: tramp_rip,
        expected_irq_rip: Some(run_net_layout.isr_entry_rip),
        isr_frame_region: None,
        num_func_vars: tramp_dag.num_vars,
        num_exit_vars: tramp_dag.num_vars,
        entry_func_node_len: tramp_dag.nodes.len() as u16,
        ret_addr_node,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds.clone(),
        precond_steps: tramp_precond_steps,
        postconditions: Vec::new(),
        regions: tramp_regions.clone(),
        region_invs: tramp_region_invs.clone(),
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides.clone(),
        exit_core: tramp_entry_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        blocks: vec![blk0, ud2_blk],
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
    };

    let mut combined = Vec::with_capacity(1 + run_net_funcs.len());
    combined.push(tramp_cert);
    let mut shifted = run_net_funcs.to_vec();
    shift_bundle_func_indices(&mut shifted, 1);
    combined.extend(shifted);
    let combined_irq_idx = run_net_irq_idx.map(|i| i + 1);

    let tramp_layout = OwnedSteadyStateLayout {
        stack_top,
        run_network_rip: tramp_rip,
        isr_entry_rip: run_net_layout.isr_entry_rip,
        sentinel_rip: call_ret_rip,
        num_func_vars: tramp_dag.num_vars,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds,
        regions: tramp_regions,
        region_invs: tramp_region_invs,
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides,
    };

    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        &tramp_layout,
        &combined,
        combined_irq_idx,
    ) {
        let diag = crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 0)
            .err()
            .or_else(|| {
                crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 1).err()
            })
            .unwrap_or_else(|| {
                diagnose_owned_bundle(
                    pe.code_base,
                    &pe.code,
                    pe.rdata_base,
                    &pe.rdata,
                    call_ret_rip,
                    &combined,
                )
            });
        return Err(format!(
            "frozen `check_m2_bundle` REJECTED `uws_post_ebs_enter_run_network` -> `run_network` bundle: {diag}"
        ));
    }

    // Additionally check the `IF == true, DF == true` entry variant directly via Verus-verified
    // `check_symbolic_block_cert` (`b_idx = 2`, `policy = SymbolicPolicy::M2`, per `block.rs:8280`).
    combined[0].blocks.push(blk_if_true);
    let block_vecs: Vec<Vec<BlockCert<'_>>> = combined
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = combined
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| build_single_func_ref(f, blks))
        .collect();
    if !check_func_wf_exec(&func_refs[0], pe.rdata_base, &pe.rdata)
        || !check_symbolic_block_cert(
            &func_refs,
            None,
            0,
            2,
            &[],
            &pe.code,
            pe.code_base,
            pe.rdata_base,
            &pe.rdata,
            SymbolicPolicy::M2,
        )
    {
        return Err(
            "Verus `check_symbolic_block_cert` REJECTED `uws_post_ebs_enter_run_network` with IF=true, DF=true"
                .to_string(),
        );
    }

    Ok(TrampolineCertSummary {
        entry_rip: tramp_rip,
        call_ret_rip,
        run_network_rip,
        stack_top,
        nic_base,
        content_base,
        combined_num_funcs: combined.len(),
        if_true_df_true_verified: true,
    })
}

/// Decode and structurally verify `uws_enter_serve_loop`:
/// ```asm
/// cli
/// cld
/// mov r8, rcx
/// lea rsp, [rip + KERNEL_STACK + 528384]
/// lea rcx, [rip + LIVE_NIC]
/// lea rdx, [rip + LIVE_CONTENT]
/// call serve_loop
/// ud2
/// ```
fn decode_serve_loop_trampoline_named(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sym_name: &str,
    target_fn_substr: &str,
    is_ap: bool,
) -> Result<(u64, u64, u64, u64, u64, u64), String> {
    let tramp_rip = find_symbol_exact_or_contains(symbols, sym_name, sym_name)?;
    let serve_loop_rip = find_symbol_vma(symbols, target_fn_substr)?;
    let (kstack_base, _) =
        find_static_exact_or_contains(symbols, "KERNEL_STACK", "KERNEL_STACK", 0)?;
    let (live_nic_base, _) = find_static_exact_or_contains(symbols, "LIVE_NIC", "LIVE_NIC", 0)?;
    let (live_content_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_CONTENT", "LIVE_CONTENT", 0)?;
    let expected_stack_top = kstack_base.wrapping_add(KERNEL_STACK_TOP_OFFSET);

    let mut cur = tramp_rip;
    let mut insts: Vec<(u64, X86Inst, usize, u64)> = Vec::with_capacity(8);
    for _ in 0..8 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
        let next = cur.wrapping_add(len as u64);
        insts.push((cur, inst, len, next));
        cur = next;
    }

    if !matches!(insts[0].1, X86Inst::Cli) {
        return Err(format!(
            "{sym_name}[0]: expected `cli`, got {:?}",
            insts[0].1
        ));
    }
    if !matches!(insts[1].1, X86Inst::Cld) {
        return Err(format!(
            "{sym_name}[1]: expected `cld`, got {:?}",
            insts[1].1
        ));
    }
    let check_lea_rip_rel = |idx: usize, expected_reg: u8, expected_target: u64, what: &str| {
        match insts[idx].1 {
            X86Inst::Lea { dst_reg, addr, .. }
                if dst_reg == expected_reg
                    && addr.rip_rel
                    && addr.base.is_none()
                    && addr.index.is_none() =>
            {
                let target = insts[idx].3.wrapping_add(addr.disp as u64);
                if target != expected_target {
                    return Err(format!(
                        "{sym_name}[{idx}] ({what}): target {target:#x} != expected {expected_target:#x}"
                    ));
                }
                Ok(())
            }
            other => Err(format!(
                "{sym_name}[{idx}] ({what}): expected RIP-relative `lea`, got {other:?}"
            )),
        }
    };
    if is_ap {
        check_lea_rip_rel(2, REG_RSP, expected_stack_top, "RSP = kernel_stack_top")?;
        check_lea_rip_rel(3, REG_RCX, live_nic_base, "RCX = &LIVE_NIC")?;
        check_lea_rip_rel(4, REG_RDX, live_content_base, "RDX = &LIVE_CONTENT")?;
        if !matches!(
            insts[5].1,
            X86Inst::AluBin {
                bin_op: AluOp::Xor,
                width: Width::W32,
                dst: uws_x86_ct::isa::model::RegOrMem::Reg(uws_ct_dag::dag::REG_R8),
                src_op: uws_x86_ct::isa::model::Operand::Reg(uws_ct_dag::dag::REG_R8),
                ..
            }
        ) {
            return Err(format!(
                "{sym_name}[5]: expected `xor r8d, r8d`, got {:?}",
                insts[5].1
            ));
        }
    } else {
        if !matches!(
            insts[2].1,
            X86Inst::Mov {
                width: Width::W64,
                dst: uws_x86_ct::isa::model::RegOrMem::Reg(uws_ct_dag::dag::REG_R8),
                src_op: uws_x86_ct::isa::model::Operand::Reg(REG_RCX),
                ..
            }
        ) {
            return Err(format!(
                "{sym_name}[2]: expected `mov r8, rcx`, got {:?}",
                insts[2].1
            ));
        }
        check_lea_rip_rel(3, REG_RSP, expected_stack_top, "RSP = kernel_stack_top")?;
        check_lea_rip_rel(4, REG_RCX, live_nic_base, "RCX = &LIVE_NIC")?;
        check_lea_rip_rel(5, REG_RDX, live_content_base, "RDX = &LIVE_CONTENT")?;
    }

    let call_ret_rip = match insts[6].1 {
        X86Inst::Call { target } if target == serve_loop_rip => insts[6].3,
        other => {
            return Err(format!(
                "{sym_name}[6]: expected `call {target_fn_substr}` ({serve_loop_rip:#x}), got {other:?}"
            ));
        }
    };
    if !matches!(insts[7].1, X86Inst::Ud2) {
        return Err(format!(
            "{sym_name}[7]: expected `ud2`, got {:?}",
            insts[7].1
        ));
    }
    check_code_range_reloc_free(pe, sym_name, tramp_rip, cur)?;

    Ok((
        tramp_rip,
        call_ret_rip,
        serve_loop_rip,
        expected_stack_top,
        live_nic_base,
        live_content_base,
    ))
}

fn decode_serve_loop_trampoline(
    pe: &PeSections,
    symbols: &[(u64, String)],
    is_ap: bool,
) -> Result<(u64, u64, u64, u64, u64, u64), String> {
    let sym_name = if is_ap {
        "uws_ap_enter_serve_loop"
    } else {
        "uws_enter_serve_loop"
    };
    decode_serve_loop_trampoline_named(pe, symbols, sym_name, "10serve_loop", is_ap)
}

/// Decode and structurally verify `uws_enter_serve_loop`.
pub fn decode_enter_serve_loop_trampoline(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<(u64, u64, u64, u64, u64, u64), String> {
    decode_serve_loop_trampoline(pe, symbols, false)
}

/// Decode and structurally verify `uws_ap_enter_serve_loop`.
pub fn decode_ap_enter_serve_loop_trampoline(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<(u64, u64, u64, u64, u64, u64), String> {
    decode_serve_loop_trampoline(pe, symbols, true)
}

/// Resolve the return RIP right after `call serve_loop` inside `uws_enter_serve_loop`.
pub fn resolve_enter_serve_loop_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _, _) = decode_serve_loop_trampoline(pe, symbols, false)?;
    Ok(call_ret_rip)
}

/// Resolve the return RIP right after `call serve_loop` inside `uws_ap_enter_serve_loop`.
pub fn resolve_ap_enter_serve_loop_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _, _) = decode_serve_loop_trampoline(pe, symbols, true)?;
    Ok(call_ret_rip)
}

/// Certify `uws_enter_serve_loop` -> `serve_loop` through frozen `check_m2_bundle` (+ `IF=true & DF=true`).
pub fn verify_enter_serve_loop_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sl_layout: &OwnedSteadyStateLayout,
    sl_funcs: &[OwnedFuncCert],
    sl_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    verify_serve_loop_trampoline_m2_named(
        pe,
        symbols,
        sl_layout,
        sl_funcs,
        sl_irq_idx,
        "uws_enter_serve_loop",
        "10serve_loop",
        false,
    )
}

/// Certify `uws_ap_enter_serve_loop` -> `serve_loop` through frozen `check_m2_bundle` (+ `IF=true & DF=true`).
pub fn verify_ap_enter_serve_loop_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sl_layout: &OwnedSteadyStateLayout,
    sl_funcs: &[OwnedFuncCert],
    sl_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    verify_serve_loop_trampoline_m2_named(
        pe,
        symbols,
        sl_layout,
        sl_funcs,
        sl_irq_idx,
        "uws_ap_enter_serve_loop",
        "10serve_loop",
        true,
    )
}

/// Resolve the return RIP right after `call frontend_serve_loop` inside `uws_enter_frontend_serve_loop`.
pub fn resolve_enter_frontend_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _, _) = decode_serve_loop_trampoline_named(
        pe,
        symbols,
        "uws_enter_frontend_serve_loop",
        "19frontend_serve_loop",
        false,
    )?;
    Ok(call_ret_rip)
}

/// Resolve the return RIP right after `call frontend_serve_loop` inside `uws_ap_enter_frontend_serve_loop`.
pub fn resolve_ap_enter_frontend_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _, _) = decode_serve_loop_trampoline_named(
        pe,
        symbols,
        "uws_ap_enter_frontend_serve_loop",
        "19frontend_serve_loop",
        true,
    )?;
    Ok(call_ret_rip)
}

/// Certify `uws_enter_frontend_serve_loop` -> `frontend_serve_loop` through frozen `check_m2_bundle`.
pub fn verify_enter_frontend_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    fe_layout: &OwnedSteadyStateLayout,
    fe_funcs: &[OwnedFuncCert],
    fe_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    verify_serve_loop_trampoline_m2_named(
        pe,
        symbols,
        fe_layout,
        fe_funcs,
        fe_irq_idx,
        "uws_enter_frontend_serve_loop",
        "19frontend_serve_loop",
        false,
    )
}

/// Certify `uws_ap_enter_frontend_serve_loop` -> `frontend_serve_loop` through frozen `check_m2_bundle`.
pub fn verify_ap_enter_frontend_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    fe_layout: &OwnedSteadyStateLayout,
    fe_funcs: &[OwnedFuncCert],
    fe_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    verify_serve_loop_trampoline_m2_named(
        pe,
        symbols,
        fe_layout,
        fe_funcs,
        fe_irq_idx,
        "uws_ap_enter_frontend_serve_loop",
        "19frontend_serve_loop",
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_serve_loop_trampoline_m2_named(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sl_layout: &OwnedSteadyStateLayout,
    sl_funcs: &[OwnedFuncCert],
    sl_irq_idx: Option<u16>,
    sym_name: &str,
    target_fn_substr: &str,
    is_ap: bool,
) -> Result<TrampolineCertSummary, String> {
    let (tramp_rip, call_ret_rip, serve_loop_rip, stack_top, nic_base, content_base) =
        decode_serve_loop_trampoline_named(pe, symbols, sym_name, target_fn_substr, is_ap)?;

    if sl_layout.run_network_rip != serve_loop_rip {
        return Err(format!(
            "{sym_name} serve_loop RIP mismatch: {serve_loop_rip:#x} != layout {:#x}",
            sl_layout.run_network_rip
        ));
    }
    if sl_layout.stack_top != stack_top {
        return Err(format!(
            "{sym_name} stack_top mismatch: {stack_top:#x} != layout {:#x}",
            sl_layout.stack_top
        ));
    }
    if sl_layout.sentinel_rip != call_ret_rip {
        return Err(format!(
            "{sym_name} call_ret_rip {call_ret_rip:#x} != serve_loop layout sentinel_rip {:#x}",
            sl_layout.sentinel_rip
        ));
    }
    let Some(sl_root) = sl_funcs.first() else {
        return Err("empty serve_loop M2 bundle".to_string());
    };
    if sl_root.entry_rip != serve_loop_rip {
        return Err("serve_loop M2 bundle funcs[0] is not serve_loop".to_string());
    }
    if sl_root.alt_exit.is_some() {
        return Err("serve_loop M2 bundle unexpectedly has alt_exit".to_string());
    }
    if sl_root.num_func_vars != 1 {
        return Err(format!(
            "serve_loop M2 bundle expected 1 func var (`not_after_unix`), got {}",
            sl_root.num_func_vars
        ));
    }
    if sl_root.num_exit_vars > sl_root.num_func_vars {
        return Err(format!(
            "serve_loop M2 bundle has unexpected extra exit vars: {} > {}",
            sl_root.num_exit_vars, sl_root.num_func_vars
        ));
    }

    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    if placement.nic_base != nic_base || placement.content_base != content_base {
        return Err(format!(
            "{sym_name} arg bases ({nic_base:#x}, {content_base:#x}) != placement ({:#x}, {:#x})",
            placement.nic_base, placement.content_base
        ));
    }

    let sl_efn = sl_root.entry_func_node_len as usize;
    let sl_fn_len = sl_root.func_nodes.len();

    // Build trampoline `FuncCert` reusing `sl_root`'s entry DAG & regions (with `regions[0]`
    // extended to `stack_top` and `regions[1]` dropped because the trampoline never returns).
    let mut tramp_dag =
        SymDag::from_nodes(sl_root.num_func_vars, sl_root.func_nodes[..sl_efn].to_vec());
    let c0_node = tramp_dag.const_u64(0);
    let non_isr_floor = placement.non_isr_stack_floor();
    let full_stack_len = stack_top - non_isr_floor;
    let full_stack_len_n = tramp_dag.const_u64(full_stack_len);
    let ret_addr_node = tramp_dag.const_u64(call_ret_rip);
    let non_isr_floor_n = tramp_dag.const_u64(non_isr_floor);
    let stack_top_n = tramp_dag.const_u64(stack_top);
    let v_rsp_var = tramp_dag.alloc_var();
    let v_rsp_n = tramp_dag.var(v_rsp_var);

    let mut tramp_preconds = sl_root.preconditions.clone();
    let mut tramp_precond_steps = sl_root.precond_steps.clone();
    let lo_idx = tramp_preconds.len() as u16;
    let c_lo = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: non_isr_floor_n,
        b: v_rsp_n,
    };
    tramp_preconds.push(c_lo);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_lo,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: lo_idx },
    });
    let hi_idx = tramp_preconds.len() as u16;
    let c_hi = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: v_rsp_n,
        b: stack_top_n,
    };
    tramp_preconds.push(c_hi);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_hi,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: hi_idx },
    });

    let mut tramp_regions = sl_root.regions.clone();
    tramp_regions[0].len_node = full_stack_len_n;
    let mut tramp_region_invs = sl_root.region_invs.clone();
    for inv in &mut tramp_region_invs {
        if inv.region_idx >= 2 {
            inv.region_idx -= 1;
        }
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region, ..
        } = &mut inv.kind
        {
            if *target_region >= 2 {
                *target_region -= 1;
            }
        }
    }
    let mut tramp_overrides = sl_root.entry_overrides.clone();
    for ov in &mut tramp_overrides {
        if ov.region_idx >= 2 {
            ov.region_idx -= 1;
        }
    }
    tramp_regions.remove(1);

    let mut tramp_ctx = ProofCtx::new(tramp_preconds.clone());
    tramp_ctx.steps = tramp_precond_steps;
    uws_ct_explorer::explorer::prove_all_func_regions_valid(
        &mut tramp_dag,
        &mut tramp_ctx,
        &tramp_regions,
        pe.rdata_base,
        &pe.rdata,
    )?;
    for inv in &mut tramp_region_invs {
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region,
            min_rem_const_node,
            target_len_bound_step,
            ..
        } = &mut inv.kind
        {
            let tgt_len_n = tramp_regions[*target_region as usize].len_node;
            if let Some(st) = tramp_ctx.prove_ule(&mut tramp_dag, *min_rem_const_node, tgt_len_n) {
                *target_len_bound_step = st;
            }
        }
    }
    let tramp_precond_steps = tramp_ctx.steps;

    let find_var_node = |nodes: &[SymNode], v: u16| -> Result<u16, String> {
        nodes
            .iter()
            .position(|n| matches!(*n, SymNode::Var(idx) if idx == v))
            .map(|i| i as u16)
            .ok_or_else(|| format!("missing SymNode::Var({v}) in {sym_name} trampoline DAG"))
    };
    let mut tramp_var_subst = Vec::with_capacity(tramp_dag.num_vars as usize);
    for v in 0..tramp_dag.num_vars {
        tramp_var_subst.push(find_var_node(&tramp_dag.nodes, v)?);
    }
    let v_not_after_n = tramp_var_subst[0];
    let callee_var_subst: Vec<u16> = if is_ap {
        vec![c0_node]
    } else {
        vec![v_not_after_n]
    };
    let callee_node_map: Vec<u16> = if is_ap {
        uws_ct_explorer::explorer::embed_nodes_into_dag(
            &sl_root.func_nodes,
            sl_efn,
            &callee_var_subst,
            &mut tramp_dag,
        )?
    } else {
        (0..sl_efn as u16).collect()
    };
    let mut full_cal_nm: Vec<u16> = callee_node_map.clone();
    let mut callee_exit_node_map: Vec<u16> = Vec::with_capacity(sl_fn_len - sl_efn);
    if sl_fn_len > sl_efn {
        let embedded = uws_ct_explorer::explorer::embed_nodes_into_dag(
            &sl_root.func_nodes,
            sl_fn_len,
            &callee_var_subst,
            &mut tramp_dag,
        )?;
        for &m in &embedded[sl_efn..sl_fn_len] {
            callee_exit_node_map.push(m);
            full_cal_nm.push(m);
        }
    }

    let mapped_post: Vec<uws_x86_ct::symbolic::domain::Constraint> = sl_root
        .postconditions
        .iter()
        .map(|c| uws_x86_ct::symbolic::domain::map_constraint_exec(*c, &full_cal_nm))
        .collect();
    let mut ud2_assumptions = tramp_preconds.clone();
    ud2_assumptions.extend_from_slice(&mapped_post);
    let ud2_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = ud2_assumptions
        .iter()
        .enumerate()
        .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
            out,
            rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
        })
        .collect();
    let ud2_false_step = ud2_steps
        .iter()
        .position(|st| matches!(st.out, uws_x86_ct::symbolic::domain::Constraint::Ne { a, b } if a == b))
        .ok_or_else(|| {
            format!(
                "serve_loop M2 bundle postconditions do not contain a syntactic contradiction (`Ne(x, x)`): {:?}",
                sl_root.postconditions
            )
        })? as u16;
    let mut ud2_regs = [AbsByte::Secret; 128];
    for slot in 32..40usize {
        ud2_regs[slot] = match sl_root.exit_core.regs[slot] {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(c) => AbsByte::Const(c),
            AbsByte::Param(_) | AbsByte::CallerXmm(_) => AbsByte::Secret,
            AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                node: full_cal_nm[node as usize],
                byte_idx,
            },
        };
    }
    let ud2_blk = OwnedBlockCert {
        num_vars: tramp_dag.num_vars,
        num_entry_vars: tramp_dag.num_vars,
        num_entry_assumptions: ud2_assumptions.len() as u16,
        fresh_vars: Vec::new(),
        entry_node_len: tramp_dag.nodes.len() as u16,
        nodes: tramp_dag.nodes.clone(),
        assumptions: ud2_assumptions,
        entry_core: SymCoreState {
            regs: ud2_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip: call_ret_rip,
        },
        entry_overrides: Vec::new(),
        steps: ud2_steps,
        inst_hints: Vec::new(),
        term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
            false_step: ud2_false_step,
            alt_step: None,
        }),
    };

    let make_tramp_block = |if_flag: AbsFlag, df_flag: AbsFlag| -> Result<OwnedBlockCert, String> {
        let mut b_dag = SymDag::from_nodes(tramp_dag.num_vars, tramp_dag.nodes.clone());
        let b_assumptions = tramp_preconds.clone();
        let mut b_ctx = ProofCtx::new(b_assumptions.clone());
        b_ctx.import_premises_and_saturate(&mut b_dag);
        let mut b_fresh = Vec::new();

        let mut init_regs = [AbsByte::Secret; 128];
        write_reg_local(
            &mut init_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(v_rsp_n),
        );
        if !is_ap {
            write_reg_local(
                &mut init_regs,
                REG_RCX,
                Width::W64,
                true,
                uws_ct_dag::dag::abs_word_from_node(v_not_after_n),
            );
        }
        let entry_core = SymCoreState {
            regs: init_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: df_flag,
                if_flag,
            },
            rip: tramp_rip,
        };
        let mut core = entry_core;
        let mut ov_buf = vec![
            TrackedMemByte {
                region_idx: 0,
                off: 0,
                val: AbsByte::Secret,
            };
            uws_x86_ct::symbolic::step::MAX_OVERRIDES
        ];
        let mut ov_len = tramp_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&tramp_overrides);

        let mut inst_hints = Vec::with_capacity(6);
        let mut cur_var = tramp_dag.num_vars;
        for _ in 0..6 {
            let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
            let hint = build_inst_hint(
                &mut b_dag,
                &mut b_ctx,
                &mut b_fresh,
                &mut Vec::new(),
                &tramp_regions,
                &tramp_region_invs,
                pe.rdata_base,
                &pe.rdata,
                &core,
                &ov_buf[..ov_len],
                inst,
                inst_len,
                true,
                false,
                false,
            )?;
            let bctx = StepBlockCtx {
                num_entry_vars: tramp_dag.num_vars,
                fresh_vars: &b_fresh,
                region_invs: &tramp_region_invs,
            };
            let mut bound_load = None;
            if !step_sym_inst(
                &b_dag.nodes,
                b_dag.num_vars,
                &tramp_regions,
                &b_ctx.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &mut ov_buf,
                &mut ov_len,
                bctx,
                &mut cur_var,
                &mut bound_load,
                inst,
                inst_len as u64,
                &hint,
            ) {
                return Err(format!(
                    "{sym_name} step_sym_inst failed on {inst:?} @ {:#x}",
                    core.rip
                ));
            }
            inst_hints.push(hint);
        }

        if core.flags.if_flag != AbsFlag::Const(false) || core.flags.df != AbsFlag::Const(false) {
            return Err(format!(
                "{sym_name} failed to clear IF/DF before call: if={:?}, df={:?}",
                core.flags.if_flag, core.flags.df
            ));
        }
        let (call_inst, call_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
        let X86Inst::Call { target } = call_inst else {
            return Err(format!(
                "{sym_name} inst[6] expected Call, got {call_inst:?}"
            ));
        };
        if target != serve_loop_rip {
            return Err(format!(
                "{sym_name} Call target {target:#x} != {serve_loop_rip:#x}"
            ));
        }
        let fallthrough = core.rip.wrapping_add(call_len as u64);
        if fallthrough != call_ret_rip {
            return Err(format!("{sym_name} fallthrough mismatch"));
        }

        let aw_rsp = read_reg_local(&core.regs, REG_RSP, Width::W64, true);
        let rsp_hint = b_ctx
            .prove_word_pub_masked(&mut b_dag, &aw_rsp, Width::W64)
            .ok_or_else(|| format!("{sym_name} RSP not public before call"))?;
        let new_rsp_val = stack_top - 8;
        let eight_n = b_dag.const_u64(8);
        let new_rsp_raw_node = b_dag.intern(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: rsp_hint.node,
            b: eight_n,
            cf_in: uws_x86_ct::symbolic::domain::AbsFlagPub::Const(false),
        });
        let new_rsp_node = b_dag.const_u64(new_rsp_val);
        let new_rsp_eq_step = b_ctx.prove_eq(&mut b_dag, new_rsp_raw_node, new_rsp_node);
        let push_mem = b_ctx
            .prove_mem_access(
                &mut b_dag,
                &tramp_regions,
                pe.rdata_base,
                &pe.rdata,
                &core.regs,
                MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp: -8,
                    rip_rel: false,
                },
                fallthrough,
                Width::W64,
                false,
            )
            .ok_or_else(|| format!("{sym_name} push_mem proof failed"))?;

        let callee_precond_proofs: Vec<u16> = (0..sl_root.preconditions.len())
            .map(|pi| {
                let mc = uws_x86_ct::symbolic::domain::map_constraint_exec(
                    sl_root.preconditions[pi],
                    &callee_node_map,
                );
                b_ctx
                    .steps
                    .iter()
                    .position(|st| st.out == mc)
                    .map(|idx| idx as u16)
                    .ok_or_else(|| format!("missing premise step for serve_loop precond[{pi}]"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let mut region_binds = Vec::with_capacity(sl_root.regions.len());
        let caller_sb_0 = b_dag.addr_offset(tramp_regions[0].base_node, 0);
        let base_eq_0 = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[sl_root.regions[0].base_node as usize],
            caller_sb_0,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: caller_sb_0,
            base_eq_step: base_eq_0,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        let ret_off_in_caller = stack_top - 8 - non_isr_floor;
        let caller_ret_base = b_dag.addr_offset(tramp_regions[0].base_node, ret_off_in_caller);
        let ret_base_eq = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[sl_root.regions[1].base_node as usize],
            caller_ret_base,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(ret_off_in_caller as u32),
            sub_off_node: None,
            sub_base_add_node: caller_ret_base,
            base_eq_step: ret_base_eq,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        for ci in 2..sl_root.regions.len() {
            let caller_r = (ci - 1) as u8;
            let caller_base_add = b_dag.addr_offset(tramp_regions[caller_r as usize].base_node, 0);
            let base_eq = b_ctx.prove_eq(
                &mut b_dag,
                callee_node_map[sl_root.regions[ci].base_node as usize],
                caller_base_add,
            );
            region_binds.push(CalleeRegionBind {
                caller_region_idx: caller_r,
                const_sub_off: Some(0),
                sub_off_node: None,
                sub_base_add_node: caller_base_add,
                base_eq_step: base_eq,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            });
        }

        let mut post_push_regs = core.regs;
        write_reg_local(
            &mut post_push_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(new_rsp_node),
        );
        let mut entry_reg_eq_steps = [None; 128];
        for slot in 0..128usize {
            let cal_b = sl_root.entry_core.regs[slot];
            let cur_b = post_push_regs[slot];
            if let (
                AbsByte::PubExpr {
                    node: cn,
                    byte_idx: cb,
                },
                AbsByte::PubExpr {
                    node: hn,
                    byte_idx: hb,
                },
            ) = (cal_b, cur_b)
            {
                let mapped_cn = callee_node_map[cn as usize];
                if cb == hb && mapped_cn != hn {
                    entry_reg_eq_steps[slot] = b_ctx.prove_eq(&mut b_dag, hn, mapped_cn);
                }
            }
        }
        for reg in [REG_RCX, REG_RDX, REG_RSP, uws_ct_dag::dag::REG_R8] {
            let base_slot = (reg as usize) * 8;
            let mut expected: u64 = 0;
            let mut all_const = true;
            for k in 0..8usize {
                if let AbsByte::Const(bk) = sl_root.entry_core.regs[base_slot + k] {
                    expected |= (bk as u64) << (8 * k);
                } else {
                    all_const = false;
                }
            }
            if all_const {
                let exp_n = b_dag.const_u64(expected);
                for k in 0..8usize {
                    if let AbsByte::PubExpr { node: hn, byte_idx } = post_push_regs[base_slot + k] {
                        if byte_idx as usize == k && hn != exp_n {
                            entry_reg_eq_steps[base_slot + k] =
                                b_ctx.prove_eq(&mut b_dag, hn, exp_n);
                        }
                    }
                }
            }
        }

        let ret_const_n = b_dag.const_u64(call_ret_rip);
        let mapped_ret_n = callee_node_map[sl_root.ret_addr_node as usize];
        let ret_addr_eq_step = b_ctx.prove_eq(&mut b_dag, mapped_ret_n, ret_const_n);

        let mut edge_hyps = tramp_preconds.clone();
        let mut edge_hyp_sources: Vec<Option<u16>> =
            Vec::with_capacity(tramp_preconds.len() + mapped_post.len());
        for (pi, &pc) in tramp_preconds.iter().enumerate() {
            let si = b_ctx
                .steps
                .iter()
                .position(|st| st.out == pc)
                .ok_or_else(|| format!("missing step for tramp_precond[{pi}]"))?
                as u16;
            edge_hyp_sources.push(Some(si));
        }
        for &mc in &mapped_post {
            edge_hyps.push(mc);
            edge_hyp_sources.push(None);
        }
        let edge_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = edge_hyps
            .iter()
            .enumerate()
            .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
                out,
                rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
            })
            .collect();
        let assumption_proofs: Vec<u16> = (0..ud2_blk.assumptions.len() as u16).collect();
        let ret_edge = OwnedEdgeCert {
            target_block: 1,
            var_subst: tramp_var_subst.clone(),
            node_map: (0..tramp_dag.nodes.len() as u16).collect(),
            edge_hyps,
            edge_hyp_sources,
            edge_steps,
            assumption_proofs,
            reg_eq_steps: [None; 128],
            flag_eq_steps: [None; 8],
            ov_eq_steps: Vec::new(),
        };
        let call_cert = OwnedCallCert {
            callee_idx: 1,
            rsp_hint,
            new_rsp_raw_node,
            new_rsp_node,
            new_rsp_eq_step,
            push_mem,
            ret_addr_const_node: ret_const_n,
            ret_addr_eq_step,
            callee_var_subst: callee_var_subst.clone(),
            callee_node_map: callee_node_map.clone(),
            callee_precond_proofs,
            entry_reg_eq_steps,
            entry_flag_eq_steps: [None; 8],
            entry_ov_eq_steps: vec![None; sl_root.entry_overrides.len()],
            region_binds,
            exit_mem_transfers: Vec::<CalleeMemTransfer>::new(),
            callee_exit_var_nodes: Vec::new(),
            callee_exit_node_map: callee_exit_node_map.clone(),
            ret_edge,
            alt_ret: None,
        };

        let blk = OwnedBlockCert {
            num_vars: tramp_dag.num_vars,
            num_entry_vars: tramp_dag.num_vars,
            num_entry_assumptions: b_assumptions.len() as u16,
            fresh_vars: b_fresh,
            entry_node_len: tramp_dag.nodes.len() as u16,
            nodes: b_dag.nodes,
            assumptions: b_assumptions,
            entry_core,
            entry_overrides: tramp_overrides.clone(),
            steps: b_ctx.steps,
            inst_hints,
            term: OwnedTermCert::Call(Box::new(call_cert)),
        };
        Ok(blk)
    };

    let blk0 = make_tramp_block(AbsFlag::Const(false), AbsFlag::Secret)?;
    let blk_if_true = make_tramp_block(AbsFlag::Const(true), AbsFlag::Const(true))?;
    let tramp_entry_core = blk0.entry_core;
    let tramp_cert = OwnedFuncCert {
        name: sym_name.to_string(),
        entry_rip: tramp_rip,
        expected_irq_rip: Some(sl_layout.isr_entry_rip),
        isr_frame_region: None,
        num_func_vars: tramp_dag.num_vars,
        num_exit_vars: tramp_dag.num_vars,
        entry_func_node_len: tramp_dag.nodes.len() as u16,
        ret_addr_node,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds.clone(),
        precond_steps: tramp_precond_steps,
        postconditions: Vec::new(),
        regions: tramp_regions.clone(),
        region_invs: tramp_region_invs.clone(),
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides.clone(),
        exit_core: tramp_entry_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        blocks: vec![blk0, ud2_blk],
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
    };

    let mut combined = Vec::with_capacity(1 + sl_funcs.len());
    combined.push(tramp_cert);
    let mut shifted = sl_funcs.to_vec();
    shift_bundle_func_indices(&mut shifted, 1);
    combined.extend(shifted);
    let combined_irq_idx = sl_irq_idx.map(|i| i + 1);

    let tramp_layout = OwnedSteadyStateLayout {
        stack_top,
        run_network_rip: tramp_rip,
        isr_entry_rip: sl_layout.isr_entry_rip,
        sentinel_rip: call_ret_rip,
        num_func_vars: tramp_dag.num_vars,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds,
        regions: tramp_regions,
        region_invs: tramp_region_invs,
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides,
    };

    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        &tramp_layout,
        &combined,
        combined_irq_idx,
    ) {
        let diag = crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 0)
            .err()
            .or_else(|| {
                crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 1).err()
            })
            .unwrap_or_else(|| {
                diagnose_owned_bundle(
                    pe.code_base,
                    &pe.code,
                    pe.rdata_base,
                    &pe.rdata,
                    call_ret_rip,
                    &combined,
                )
            });
        return Err(format!(
            "frozen `check_m2_bundle` REJECTED `{sym_name}` -> `serve_loop` bundle: {diag}"
        ));
    }

    combined[0].blocks.push(blk_if_true);
    let block_vecs: Vec<Vec<BlockCert<'_>>> = combined
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = combined
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| build_single_func_ref(f, blks))
        .collect();
    if !check_func_wf_exec(&func_refs[0], pe.rdata_base, &pe.rdata)
        || !check_symbolic_block_cert(
            &func_refs,
            None,
            0,
            2,
            &[],
            &pe.code,
            pe.code_base,
            pe.rdata_base,
            &pe.rdata,
            SymbolicPolicy::M2,
        )
    {
        return Err(format!(
            "Verus `check_symbolic_block_cert` REJECTED `{sym_name}` with IF=true, DF=true"
        ));
    }

    Ok(TrampolineCertSummary {
        entry_rip: tramp_rip,
        call_ret_rip,
        run_network_rip: serve_loop_rip,
        stack_top,
        nic_base,
        content_base,
        combined_num_funcs: combined.len(),
        if_true_df_true_verified: true,
    })
}

/// Decode and structurally verify `uws_ap_enter_pod_vault_loop`:
/// ```asm
/// cli
/// cld
/// lea rsp, [rip + KERNEL_STACK + 528384]
/// lea rcx, [rip + LIVE_CONTENT]
/// call pod_vault_worker_loop
/// ud2
/// ```
pub fn decode_ap_enter_pod_vault_trampoline(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<(u64, u64, u64, u64, u64), String> {
    let sym_name = "uws_ap_enter_pod_vault_loop";
    let tramp_rip = find_symbol_exact_or_contains(symbols, sym_name, sym_name)?;
    let vault_rip = find_symbol_vma(symbols, "21pod_vault_worker_loop")?;
    let (kstack_base, _) =
        find_static_exact_or_contains(symbols, "KERNEL_STACK", "KERNEL_STACK", 0)?;
    let (live_content_base, _) =
        find_static_exact_or_contains(symbols, "LIVE_CONTENT", "LIVE_CONTENT", 0)?;
    let expected_stack_top = kstack_base.wrapping_add(KERNEL_STACK_TOP_OFFSET);

    let mut cur = tramp_rip;
    let mut insts: Vec<(u64, X86Inst, usize, u64)> = Vec::with_capacity(6);
    for _ in 0..6 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, cur)?;
        let next = cur.wrapping_add(len as u64);
        insts.push((cur, inst, len, next));
        cur = next;
    }

    if !matches!(insts[0].1, X86Inst::Cli) {
        return Err(format!(
            "{sym_name}[0]: expected `cli`, got {:?}",
            insts[0].1
        ));
    }
    if !matches!(insts[1].1, X86Inst::Cld) {
        return Err(format!(
            "{sym_name}[1]: expected `cld`, got {:?}",
            insts[1].1
        ));
    }
    let check_lea_rip_rel = |idx: usize, expected_reg: u8, expected_target: u64, what: &str| {
        match insts[idx].1 {
            X86Inst::Lea { dst_reg, addr, .. }
                if dst_reg == expected_reg
                    && addr.rip_rel
                    && addr.base.is_none()
                    && addr.index.is_none() =>
            {
                let target = insts[idx].3.wrapping_add(addr.disp as u64);
                if target != expected_target {
                    return Err(format!(
                        "{sym_name}[{idx}] ({what}): target {target:#x} != expected {expected_target:#x}"
                    ));
                }
                Ok(())
            }
            other => Err(format!(
                "{sym_name}[{idx}] ({what}): expected RIP-relative `lea`, got {other:?}"
            )),
        }
    };
    check_lea_rip_rel(2, REG_RSP, expected_stack_top, "RSP = kernel_stack_top")?;
    check_lea_rip_rel(3, REG_RCX, live_content_base, "RCX = &LIVE_CONTENT")?;
    let call_ret_rip = match insts[4].1 {
        X86Inst::Call { target } if target == vault_rip => insts[4].3,
        other => {
            return Err(format!(
                "{sym_name}[4]: expected `call pod_vault_worker_loop` ({vault_rip:#x}), got {other:?}"
            ));
        }
    };
    if !matches!(insts[5].1, X86Inst::Ud2) {
        return Err(format!(
            "{sym_name}[5]: expected `ud2`, got {:?}",
            insts[5].1
        ));
    }
    check_code_range_reloc_free(pe, sym_name, tramp_rip, cur)?;
    Ok((
        tramp_rip,
        call_ret_rip,
        vault_rip,
        expected_stack_top,
        live_content_base,
    ))
}

/// Resolve the return RIP right after `call pod_vault_worker_loop` inside `uws_ap_enter_pod_vault_loop`.
pub fn resolve_ap_enter_pod_vault_trampoline_ret_rip(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let (_, call_ret_rip, _, _, _) = decode_ap_enter_pod_vault_trampoline(pe, symbols)?;
    Ok(call_ret_rip)
}

/// Certify `uws_ap_enter_pod_vault_loop` -> `pod_vault_worker_loop` through frozen
/// `check_m2_bundle` (+ `IF=true & DF=true`), with ZERO NIC/network memory in the layout.
pub fn verify_ap_enter_pod_vault_trampoline_m2(
    pe: &PeSections,
    symbols: &[(u64, String)],
    v_layout: &OwnedSteadyStateLayout,
    v_funcs: &[OwnedFuncCert],
    v_irq_idx: Option<u16>,
) -> Result<TrampolineCertSummary, String> {
    let sym_name = "uws_ap_enter_pod_vault_loop";
    let (tramp_rip, call_ret_rip, vault_rip, stack_top, content_base) =
        decode_ap_enter_pod_vault_trampoline(pe, symbols)?;

    if v_layout.run_network_rip != vault_rip {
        return Err(format!(
            "{sym_name} vault RIP mismatch: {vault_rip:#x} != layout {:#x}",
            v_layout.run_network_rip
        ));
    }
    if v_layout.stack_top != stack_top {
        return Err(format!(
            "{sym_name} stack_top mismatch: {stack_top:#x} != layout {:#x}",
            v_layout.stack_top
        ));
    }
    if v_layout.sentinel_rip != call_ret_rip {
        return Err(format!(
            "{sym_name} call_ret_rip {call_ret_rip:#x} != layout sentinel_rip {:#x}",
            v_layout.sentinel_rip
        ));
    }
    let Some(v_root) = v_funcs.first() else {
        return Err("empty pod_vault_worker_loop M2 bundle".to_string());
    };
    if v_root.entry_rip != vault_rip {
        return Err("pod_vault_worker_loop M2 bundle funcs[0] mismatch".to_string());
    }
    if v_root.alt_exit.is_some() {
        return Err("pod_vault_worker_loop M2 bundle unexpectedly has alt_exit".to_string());
    }
    if v_root.num_func_vars != 0 {
        return Err(format!(
            "pod_vault_worker_loop M2 bundle expected 0 func vars, got {}",
            v_root.num_func_vars
        ));
    }

    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    if placement.content_base != content_base {
        return Err(format!(
            "{sym_name} content_base ({content_base:#x}) != placement ({:#x})",
            placement.content_base
        ));
    }

    let v_efn = v_root.entry_func_node_len as usize;
    let v_fn_len = v_root.func_nodes.len();
    let mut tramp_dag = SymDag::from_nodes(0, v_root.func_nodes[..v_efn].to_vec());
    let non_isr_floor = placement.non_isr_stack_floor();
    let full_stack_len = stack_top - non_isr_floor;
    let full_stack_len_n = tramp_dag.const_u64(full_stack_len);
    let ret_addr_node = tramp_dag.const_u64(call_ret_rip);
    let non_isr_floor_n = tramp_dag.const_u64(non_isr_floor);
    let stack_top_n = tramp_dag.const_u64(stack_top);
    let v_rsp_var = tramp_dag.alloc_var();
    let v_rsp_n = tramp_dag.var(v_rsp_var);

    let mut tramp_preconds = v_root.preconditions.clone();
    let mut tramp_precond_steps = v_root.precond_steps.clone();
    let lo_idx = tramp_preconds.len() as u16;
    let c_lo = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: non_isr_floor_n,
        b: v_rsp_n,
    };
    tramp_preconds.push(c_lo);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_lo,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: lo_idx },
    });
    let hi_idx = tramp_preconds.len() as u16;
    let c_hi = uws_x86_ct::symbolic::domain::Constraint::Ule {
        a: v_rsp_n,
        b: stack_top_n,
    };
    tramp_preconds.push(c_hi);
    tramp_precond_steps.push(uws_x86_ct::symbolic::domain::VerifiedStep {
        out: c_hi,
        rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: hi_idx },
    });

    let mut tramp_regions = v_root.regions.clone();
    tramp_regions[0].len_node = full_stack_len_n;
    let mut tramp_region_invs = v_root.region_invs.clone();
    for inv in &mut tramp_region_invs {
        if inv.region_idx >= 2 {
            inv.region_idx -= 1;
        }
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region, ..
        } = &mut inv.kind
        {
            if *target_region >= 2 {
                *target_region -= 1;
            }
        }
    }
    let mut tramp_overrides = v_root.entry_overrides.clone();
    for ov in &mut tramp_overrides {
        if ov.region_idx >= 2 {
            ov.region_idx -= 1;
        }
    }
    tramp_regions.remove(1);

    let mut tramp_ctx = ProofCtx::new(tramp_preconds.clone());
    tramp_ctx.steps = tramp_precond_steps;
    uws_ct_explorer::explorer::prove_all_func_regions_valid(
        &mut tramp_dag,
        &mut tramp_ctx,
        &tramp_regions,
        pe.rdata_base,
        &pe.rdata,
    )?;
    for inv in &mut tramp_region_invs {
        if let uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
            target_region,
            min_rem_const_node,
            target_len_bound_step,
            ..
        } = &mut inv.kind
        {
            let tgt_len_n = tramp_regions[*target_region as usize].len_node;
            if let Some(st) = tramp_ctx.prove_ule(&mut tramp_dag, *min_rem_const_node, tgt_len_n) {
                *target_len_bound_step = st;
            }
        }
    }
    let tramp_precond_steps = tramp_ctx.steps;

    let tramp_var_subst: Vec<u16> = vec![v_rsp_n];
    let callee_var_subst: Vec<u16> = Vec::new();
    let callee_node_map: Vec<u16> = (0..v_efn as u16).collect();
    let mut full_cal_nm: Vec<u16> = callee_node_map.clone();
    let mut callee_exit_node_map: Vec<u16> = Vec::with_capacity(v_fn_len - v_efn);
    if v_fn_len > v_efn {
        let embedded = uws_ct_explorer::explorer::embed_nodes_into_dag(
            &v_root.func_nodes,
            v_fn_len,
            &callee_var_subst,
            &mut tramp_dag,
        )?;
        for &m in &embedded[v_efn..v_fn_len] {
            callee_exit_node_map.push(m);
            full_cal_nm.push(m);
        }
    }

    let mapped_post: Vec<uws_x86_ct::symbolic::domain::Constraint> = v_root
        .postconditions
        .iter()
        .map(|c| uws_x86_ct::symbolic::domain::map_constraint_exec(*c, &full_cal_nm))
        .collect();
    let mut ud2_assumptions = tramp_preconds.clone();
    ud2_assumptions.extend_from_slice(&mapped_post);
    let ud2_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = ud2_assumptions
        .iter()
        .enumerate()
        .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
            out,
            rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
        })
        .collect();
    let ud2_false_step = ud2_steps
        .iter()
        .position(
            |st| matches!(st.out, uws_x86_ct::symbolic::domain::Constraint::Ne { a, b } if a == b),
        )
        .ok_or_else(|| {
            format!(
                "pod_vault_worker_loop M2 bundle postconditions lack contradiction: {:?}",
                v_root.postconditions
            )
        })? as u16;
    let mut ud2_regs = [AbsByte::Secret; 128];
    for slot in 32..40usize {
        ud2_regs[slot] = match v_root.exit_core.regs[slot] {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(c) => AbsByte::Const(c),
            AbsByte::Param(_) | AbsByte::CallerXmm(_) => AbsByte::Secret,
            AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                node: full_cal_nm[node as usize],
                byte_idx,
            },
        };
    }
    let ud2_blk = OwnedBlockCert {
        num_vars: tramp_dag.num_vars,
        num_entry_vars: tramp_dag.num_vars,
        num_entry_assumptions: ud2_assumptions.len() as u16,
        fresh_vars: Vec::new(),
        entry_node_len: tramp_dag.nodes.len() as u16,
        nodes: tramp_dag.nodes.clone(),
        assumptions: ud2_assumptions,
        entry_core: SymCoreState {
            regs: ud2_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip: call_ret_rip,
        },
        entry_overrides: Vec::new(),
        steps: ud2_steps,
        inst_hints: Vec::new(),
        term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
            false_step: ud2_false_step,
            alt_step: None,
        }),
    };

    let make_tramp_block = |if_flag: AbsFlag, df_flag: AbsFlag| -> Result<OwnedBlockCert, String> {
        let mut b_dag = SymDag::from_nodes(tramp_dag.num_vars, tramp_dag.nodes.clone());
        let b_assumptions = tramp_preconds.clone();
        let mut b_ctx = ProofCtx::new(b_assumptions.clone());
        b_ctx.import_premises_and_saturate(&mut b_dag);
        let mut b_fresh = Vec::new();

        let mut init_regs = [AbsByte::Secret; 128];
        write_reg_local(
            &mut init_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(v_rsp_n),
        );
        let entry_core = SymCoreState {
            regs: init_regs,
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: df_flag,
                if_flag,
            },
            rip: tramp_rip,
        };
        let mut core = entry_core;
        let mut ov_buf = vec![
            TrackedMemByte {
                region_idx: 0,
                off: 0,
                val: AbsByte::Secret,
            };
            uws_x86_ct::symbolic::step::MAX_OVERRIDES
        ];
        let mut ov_len = tramp_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&tramp_overrides);

        let mut inst_hints = Vec::with_capacity(4);
        let mut cur_var = tramp_dag.num_vars;
        for _ in 0..4 {
            let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
            let hint = build_inst_hint(
                &mut b_dag,
                &mut b_ctx,
                &mut b_fresh,
                &mut Vec::new(),
                &tramp_regions,
                &tramp_region_invs,
                pe.rdata_base,
                &pe.rdata,
                &core,
                &ov_buf[..ov_len],
                inst,
                inst_len,
                true,
                false,
                false,
            )?;
            let bctx = StepBlockCtx {
                num_entry_vars: tramp_dag.num_vars,
                fresh_vars: &b_fresh,
                region_invs: &tramp_region_invs,
            };
            let mut bound_load = None;
            if !step_sym_inst(
                &b_dag.nodes,
                b_dag.num_vars,
                &tramp_regions,
                &b_ctx.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &mut ov_buf,
                &mut ov_len,
                bctx,
                &mut cur_var,
                &mut bound_load,
                inst,
                inst_len as u64,
                &hint,
            ) {
                return Err(format!(
                    "{sym_name} step_sym_inst failed on {inst:?} @ {:#x}",
                    core.rip
                ));
            }
            inst_hints.push(hint);
        }

        if core.flags.if_flag != AbsFlag::Const(false) || core.flags.df != AbsFlag::Const(false) {
            return Err(format!("{sym_name} failed to clear IF/DF before call"));
        }
        let (call_inst, call_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
        let X86Inst::Call { target } = call_inst else {
            return Err(format!(
                "{sym_name} inst[4] expected Call, got {call_inst:?}"
            ));
        };
        if target != vault_rip {
            return Err(format!(
                "{sym_name} Call target {target:#x} != {vault_rip:#x}"
            ));
        }
        let fallthrough = core.rip.wrapping_add(call_len as u64);
        if fallthrough != call_ret_rip {
            return Err(format!("{sym_name} fallthrough mismatch"));
        }

        let aw_rsp = read_reg_local(&core.regs, REG_RSP, Width::W64, true);
        let rsp_hint = b_ctx
            .prove_word_pub_masked(&mut b_dag, &aw_rsp, Width::W64)
            .ok_or_else(|| format!("{sym_name} RSP not public before call"))?;
        let new_rsp_val = stack_top - 8;
        let eight_n = b_dag.const_u64(8);
        let new_rsp_raw_node = b_dag.intern(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: rsp_hint.node,
            b: eight_n,
            cf_in: uws_x86_ct::symbolic::domain::AbsFlagPub::Const(false),
        });
        let new_rsp_node = b_dag.const_u64(new_rsp_val);
        let new_rsp_eq_step = b_ctx.prove_eq(&mut b_dag, new_rsp_raw_node, new_rsp_node);
        let push_mem = b_ctx
            .prove_mem_access(
                &mut b_dag,
                &tramp_regions,
                pe.rdata_base,
                &pe.rdata,
                &core.regs,
                MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp: -8,
                    rip_rel: false,
                },
                fallthrough,
                Width::W64,
                false,
            )
            .ok_or_else(|| format!("{sym_name} push_mem proof failed"))?;

        let callee_precond_proofs: Vec<u16> = (0..v_root.preconditions.len())
            .map(|pi| {
                let mc = uws_x86_ct::symbolic::domain::map_constraint_exec(
                    v_root.preconditions[pi],
                    &callee_node_map,
                );
                b_ctx
                    .steps
                    .iter()
                    .position(|st| st.out == mc)
                    .map(|idx| idx as u16)
                    .ok_or_else(|| format!("missing premise step for vault precond[{pi}]"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let mut region_binds = Vec::with_capacity(v_root.regions.len());
        let caller_sb_0 = b_dag.addr_offset(tramp_regions[0].base_node, 0);
        let base_eq_0 = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[v_root.regions[0].base_node as usize],
            caller_sb_0,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: caller_sb_0,
            base_eq_step: base_eq_0,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        let ret_off_in_caller = stack_top - 8 - non_isr_floor;
        let caller_ret_base = b_dag.addr_offset(tramp_regions[0].base_node, ret_off_in_caller);
        let ret_base_eq = b_ctx.prove_eq(
            &mut b_dag,
            callee_node_map[v_root.regions[1].base_node as usize],
            caller_ret_base,
        );
        region_binds.push(CalleeRegionBind {
            caller_region_idx: 0,
            const_sub_off: Some(ret_off_in_caller as u32),
            sub_off_node: None,
            sub_base_add_node: caller_ret_base,
            base_eq_step: ret_base_eq,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
        for ci in 2..v_root.regions.len() {
            let caller_r = (ci - 1) as u8;
            let caller_base_add = b_dag.addr_offset(tramp_regions[caller_r as usize].base_node, 0);
            let base_eq = b_ctx.prove_eq(
                &mut b_dag,
                callee_node_map[v_root.regions[ci].base_node as usize],
                caller_base_add,
            );
            region_binds.push(CalleeRegionBind {
                caller_region_idx: caller_r,
                const_sub_off: Some(0),
                sub_off_node: None,
                sub_base_add_node: caller_base_add,
                base_eq_step: base_eq,
                sub_end_add_node: 0,
                end_no_ovf_step: None,
                end_bound_step: None,
                sub_stride_slot: None,
            });
        }

        let mut post_push_regs = core.regs;
        write_reg_local(
            &mut post_push_regs,
            REG_RSP,
            Width::W64,
            true,
            uws_ct_dag::dag::abs_word_from_node(new_rsp_node),
        );
        let mut entry_reg_eq_steps = [None; 128];
        for reg in [REG_RCX, REG_RSP] {
            let base_slot = (reg as usize) * 8;
            let mut expected: u64 = 0;
            let mut all_const = true;
            for k in 0..8usize {
                if let AbsByte::Const(bk) = v_root.entry_core.regs[base_slot + k] {
                    expected |= (bk as u64) << (8 * k);
                } else {
                    all_const = false;
                }
            }
            if all_const {
                let exp_n = b_dag.const_u64(expected);
                for k in 0..8usize {
                    if let AbsByte::PubExpr { node: hn, byte_idx } = post_push_regs[base_slot + k] {
                        if byte_idx as usize == k && hn != exp_n {
                            entry_reg_eq_steps[base_slot + k] =
                                b_ctx.prove_eq(&mut b_dag, hn, exp_n);
                        }
                    }
                }
            }
        }

        let ret_const_n = b_dag.const_u64(call_ret_rip);
        let mapped_ret_n = callee_node_map[v_root.ret_addr_node as usize];
        let ret_addr_eq_step = b_ctx.prove_eq(&mut b_dag, mapped_ret_n, ret_const_n);

        let mut edge_hyps = tramp_preconds.clone();
        let mut edge_hyp_sources: Vec<Option<u16>> =
            Vec::with_capacity(tramp_preconds.len() + mapped_post.len());
        for (pi, &pc) in tramp_preconds.iter().enumerate() {
            let si = b_ctx
                .steps
                .iter()
                .position(|st| st.out == pc)
                .ok_or_else(|| format!("missing step for tramp_precond[{pi}]"))?
                as u16;
            edge_hyp_sources.push(Some(si));
        }
        for &mc in &mapped_post {
            edge_hyps.push(mc);
            edge_hyp_sources.push(None);
        }
        let edge_steps: Vec<uws_x86_ct::symbolic::domain::VerifiedStep> = edge_hyps
            .iter()
            .enumerate()
            .map(|(i, &out)| uws_x86_ct::symbolic::domain::VerifiedStep {
                out,
                rule: uws_x86_ct::symbolic::domain::ProofRule::Premise { idx: i as u16 },
            })
            .collect();
        let assumption_proofs: Vec<u16> = (0..ud2_blk.assumptions.len() as u16).collect();
        let ret_edge = OwnedEdgeCert {
            target_block: 1,
            var_subst: tramp_var_subst.clone(),
            node_map: (0..tramp_dag.nodes.len() as u16).collect(),
            edge_hyps,
            edge_hyp_sources,
            edge_steps,
            assumption_proofs,
            reg_eq_steps: [None; 128],
            flag_eq_steps: [None; 8],
            ov_eq_steps: Vec::new(),
        };
        let call_cert = OwnedCallCert {
            callee_idx: 1,
            rsp_hint,
            new_rsp_raw_node,
            new_rsp_node,
            new_rsp_eq_step,
            push_mem,
            ret_addr_const_node: ret_const_n,
            ret_addr_eq_step,
            callee_var_subst: callee_var_subst.clone(),
            callee_node_map: callee_node_map.clone(),
            callee_precond_proofs,
            entry_reg_eq_steps,
            entry_flag_eq_steps: [None; 8],
            entry_ov_eq_steps: vec![None; v_root.entry_overrides.len()],
            region_binds,
            exit_mem_transfers: Vec::<CalleeMemTransfer>::new(),
            callee_exit_var_nodes: Vec::new(),
            callee_exit_node_map: callee_exit_node_map.clone(),
            ret_edge,
            alt_ret: None,
        };

        Ok(OwnedBlockCert {
            num_vars: tramp_dag.num_vars,
            num_entry_vars: tramp_dag.num_vars,
            num_entry_assumptions: b_assumptions.len() as u16,
            fresh_vars: b_fresh,
            entry_node_len: tramp_dag.nodes.len() as u16,
            nodes: b_dag.nodes,
            assumptions: b_assumptions,
            entry_core,
            entry_overrides: tramp_overrides.clone(),
            steps: b_ctx.steps,
            inst_hints,
            term: OwnedTermCert::Call(Box::new(call_cert)),
        })
    };

    let blk0 = make_tramp_block(AbsFlag::Const(false), AbsFlag::Secret)?;
    let blk_if_true = make_tramp_block(AbsFlag::Const(true), AbsFlag::Const(true))?;
    let tramp_entry_core = blk0.entry_core;
    let tramp_cert = OwnedFuncCert {
        name: sym_name.to_string(),
        entry_rip: tramp_rip,
        expected_irq_rip: Some(v_layout.isr_entry_rip),
        isr_frame_region: None,
        num_func_vars: tramp_dag.num_vars,
        num_exit_vars: tramp_dag.num_vars,
        entry_func_node_len: tramp_dag.nodes.len() as u16,
        ret_addr_node,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds.clone(),
        precond_steps: tramp_precond_steps,
        postconditions: Vec::new(),
        regions: tramp_regions.clone(),
        region_invs: tramp_region_invs.clone(),
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides.clone(),
        exit_core: tramp_entry_core,
        exit_overrides: Vec::new(),
        alt_exit: None,
        blocks: vec![blk0, ud2_blk],
        uses_simd: false,
        block_entry_ymms: Vec::new(),
        exit_ymm: None,
    };

    let mut combined = Vec::with_capacity(1 + v_funcs.len());
    combined.push(tramp_cert);
    let mut shifted = v_funcs.to_vec();
    shift_bundle_func_indices(&mut shifted, 1);
    combined.extend(shifted);
    let combined_irq_idx = v_irq_idx.map(|i| i + 1);

    let tramp_layout = OwnedSteadyStateLayout {
        stack_top,
        run_network_rip: tramp_rip,
        isr_entry_rip: v_layout.isr_entry_rip,
        sentinel_rip: call_ret_rip,
        num_func_vars: tramp_dag.num_vars,
        func_nodes: tramp_dag.nodes.clone(),
        preconditions: tramp_preconds,
        regions: tramp_regions,
        region_invs: tramp_region_invs,
        entry_core: tramp_entry_core,
        entry_overrides: tramp_overrides,
    };

    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        &tramp_layout,
        &combined,
        combined_irq_idx,
    ) {
        let diag = crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 0)
            .err()
            .or_else(|| {
                crate::boundaries::check_safety_block_exec_mirror(pe, &combined[0], 1).err()
            })
            .unwrap_or_else(|| {
                diagnose_owned_bundle(
                    pe.code_base,
                    &pe.code,
                    pe.rdata_base,
                    &pe.rdata,
                    call_ret_rip,
                    &combined,
                )
            });
        return Err(format!(
            "frozen `check_m2_bundle` REJECTED `{sym_name}` -> `pod_vault_worker_loop` bundle: {diag}"
        ));
    }

    combined[0].blocks.push(blk_if_true);
    let block_vecs: Vec<Vec<BlockCert<'_>>> = combined
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = combined
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| build_single_func_ref(f, blks))
        .collect();
    if !check_func_wf_exec(&func_refs[0], pe.rdata_base, &pe.rdata)
        || !check_symbolic_block_cert(
            &func_refs,
            None,
            0,
            2,
            &[],
            &pe.code,
            pe.code_base,
            pe.rdata_base,
            &pe.rdata,
            SymbolicPolicy::M2,
        )
    {
        return Err(format!(
            "Verus `check_symbolic_block_cert` REJECTED `{sym_name}` with IF=true, DF=true"
        ));
    }

    Ok(TrampolineCertSummary {
        entry_rip: tramp_rip,
        call_ret_rip,
        run_network_rip: vault_rip,
        stack_top,
        nic_base: 0,
        content_base,
        combined_num_funcs: combined.len(),
        if_true_df_true_verified: true,
    })
}
