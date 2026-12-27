//! Bottom-up stack budget computation from the static x86-64 call graph.
//!
//! Replaces the hand-maintained per-module `max_stack_bytes` table by computing each
//! contracted module's worst-case stack frame depth (including internal non-boundary callees,
//! Win64 `__chkstk` allocations, tail calls, `Hlt` ISR frames, and `8`-byte `call` return
//! addresses) in post-order over the acyclic call graph, and enforcing the 128 KiB whole-image
//! headroom floor.

use std::collections::{HashMap, HashSet, VecDeque};

use uws_x86_ct::isa::model::{AluOp, Operand, RegOrMem, Width, X86Inst};

use super::super::steady_state::is_dead_panic_symbol;
use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::explorer::decode_at_rip;

/// Whole-image 512 KiB stack size and mandatory 128 KiB headroom floor.
pub const KERNEL_STACK_BYTES: u32 = 512 * 1024;
pub const MIN_HEADROOM_BYTES: u32 = 128 * 1024;
pub const ISR_RESERVE_BYTES: u32 = 128;

#[derive(Default)]
struct FnStackProfile {
    /// Maximum RSP-relative stack depth inside `f` (excluding `call` return address).
    max_own_depth: u32,
    /// Whether `f` executes `Hlt` (requiring `ISR_RESERVE_BYTES` headroom).
    has_hlt: bool,
    /// `(target_rip, rsp_depth_before_edge, is_tail_jmp)` for every direct `Call` or tail `Jmp`.
    edges: Vec<(u64, u32, bool)>,
}

fn is_chkstk_symbol(symbols: &[(u64, String)], rip: u64) -> bool {
    symbols.iter().any(|(addr, name)| {
        *addr == rip
            && (name.contains("__chkstk")
                || name.contains("___chkstk_ms")
                || name.contains("__rust_probestack"))
    })
}

fn analyze_fn_stack(
    pe: &PeSections,
    entry_rip: u64,
    known_fn_rips: &HashSet<u64>,
) -> FnStackProfile {
    let mut prof = FnStackProfile::default();
    let mut best_depth: HashMap<u64, u32> = HashMap::new();
    let mut queue: VecDeque<(u64, u32)> = VecDeque::new();
    best_depth.insert(entry_rip, 0);
    queue.push_back((entry_rip, 0));

    while let Some((mut rip, mut depth)) = queue.pop_front() {
        let mut last_rax_imm: Option<u32> = None;
        loop {
            if rip < pe.code_base {
                break;
            }
            let off = (rip - pe.code_base) as usize;
            if off >= pe.code.len() {
                break;
            }
            let Ok((inst, inst_len)) = decode_at_rip(pe.code_base, &pe.code, rip) else {
                break;
            };
            let next_rip = rip + (inst_len as u64);

            match inst {
                X86Inst::Push { .. } => {
                    depth = depth.saturating_add(8);
                    last_rax_imm = None;
                }
                X86Inst::Pop { .. } => {
                    depth = depth.saturating_sub(8);
                    last_rax_imm = None;
                }
                X86Inst::AluBin {
                    bin_op: AluOp::Sub,
                    width: Width::W64,
                    dst: RegOrMem::Reg(4), // RSP
                    src_op: Operand::Imm(imm),
                    ..
                } => {
                    depth = depth.saturating_add(imm as u32);
                    last_rax_imm = None;
                }
                X86Inst::AluBin {
                    bin_op: AluOp::Add,
                    width: Width::W64,
                    dst: RegOrMem::Reg(4), // RSP
                    src_op: Operand::Imm(imm),
                    ..
                } => {
                    depth = depth.saturating_sub(imm as u32);
                    last_rax_imm = None;
                }
                X86Inst::AluBin {
                    bin_op: AluOp::Sub,
                    width: Width::W64,
                    dst: RegOrMem::Reg(4),   // RSP
                    src_op: Operand::Reg(0), // RAX (`sub rsp, rax` after `__chkstk`)
                    ..
                } => {
                    if let Some(imm) = last_rax_imm.take() {
                        depth = depth.saturating_add(imm);
                    }
                }
                X86Inst::Mov {
                    dst: RegOrMem::Reg(0), // RAX / EAX
                    src_op: Operand::Imm(imm),
                    ..
                } => {
                    last_rax_imm = Some(imm as u32);
                }
                X86Inst::Call { target } => {
                    prof.edges.push((target, depth, false));
                    prof.max_own_depth = prof.max_own_depth.max(depth.saturating_add(8));
                    rip = next_rip;
                    continue;
                }
                X86Inst::Hlt => {
                    prof.has_hlt = true;
                    prof.max_own_depth = prof.max_own_depth.max(depth);
                    break;
                }
                X86Inst::Ret | X86Inst::Ud2 => {
                    prof.max_own_depth = prof.max_own_depth.max(depth);
                    break;
                }
                X86Inst::Jmp { target } => {
                    prof.max_own_depth = prof.max_own_depth.max(depth);
                    if target != entry_rip && known_fn_rips.contains(&target) {
                        prof.edges.push((target, depth, true));
                    } else if best_depth.get(&target).copied().is_none_or(|d| depth > d) {
                        best_depth.insert(target, depth);
                        queue.push_back((target, depth));
                    }
                    break;
                }
                X86Inst::Jcc { target, .. } => {
                    prof.max_own_depth = prof.max_own_depth.max(depth);
                    if best_depth.get(&target).copied().is_none_or(|d| depth > d) {
                        best_depth.insert(target, depth);
                        queue.push_back((target, depth));
                    }
                    rip = next_rip;
                    continue;
                }
                _ => {
                    last_rax_imm = None;
                }
            }
            prof.max_own_depth = prof.max_own_depth.max(depth);
            rip = next_rip;
        }
    }
    prof
}

/// Compute bottom-up stack budgets (in bytes, 16-byte aligned + 256 B margin at boundaries)
/// for every contracted boundary RIP and `run_network_rip`.
pub fn compute_bottom_up_stack_budgets(
    pe: &PeSections,
    symbols: &[(u64, String)],
    boundary_rips: &HashSet<u64>,
    run_network_rip: u64,
) -> Result<HashMap<u64, u32>, String> {
    let known_fn_rips: HashSet<u64> = symbols.iter().map(|(a, _)| *a).collect();
    let mut profiles: HashMap<u64, FnStackProfile> = HashMap::new();
    let mut work: VecDeque<u64> = VecDeque::new();
    work.push_back(run_network_rip);
    for &r in boundary_rips {
        work.push_back(r);
    }

    while let Some(rip) = work.pop_front() {
        if profiles.contains_key(&rip)
            || is_dead_panic_symbol(symbols, rip)
            || is_chkstk_symbol(symbols, rip)
        {
            continue;
        }
        let prof = analyze_fn_stack(pe, rip, &known_fn_rips);
        for &(target, _, _) in &prof.edges {
            if !profiles.contains_key(&target)
                && !is_dead_panic_symbol(symbols, target)
                && !is_chkstk_symbol(symbols, target)
            {
                work.push_back(target);
            }
        }
        profiles.insert(rip, prof);
    }

    let mut memo: HashMap<u64, u32> = HashMap::new();
    let mut visiting: HashSet<u64> = HashSet::new();

    fn dfs(
        rip: u64,
        symbols: &[(u64, String)],
        boundary_rips: &HashSet<u64>,
        run_network_rip: u64,
        profiles: &HashMap<u64, FnStackProfile>,
        memo: &mut HashMap<u64, u32>,
        visiting: &mut HashSet<u64>,
    ) -> Result<u32, String> {
        if is_dead_panic_symbol(symbols, rip) || is_chkstk_symbol(symbols, rip) {
            return Ok(0);
        }
        if let Some(&b) = memo.get(&rip) {
            return Ok(b);
        }
        if !visiting.insert(rip) {
            return Err(format!("cycle in static call graph at {rip:#x}"));
        }
        let prof = profiles
            .get(&rip)
            .ok_or_else(|| format!("missing stack profile for {rip:#x}"))?;
        let mut max_depth = prof.max_own_depth;
        if prof.has_hlt {
            max_depth = max_depth.saturating_add(ISR_RESERVE_BYTES);
        }
        for &(target, depth_at_edge, is_tail_jmp) in &prof.edges {
            let callee_budget = dfs(
                target,
                symbols,
                boundary_rips,
                run_network_rip,
                profiles,
                memo,
                visiting,
            )?;
            let ret_bytes = if is_tail_jmp { 0 } else { 8 };
            let bucket_slack = if !boundary_rips.contains(&target) && callee_budget >= 6_144 {
                2_048
            } else {
                0
            };
            let total = depth_at_edge
                .saturating_add(ret_bytes)
                .saturating_add(callee_budget)
                .saturating_add(bucket_slack);
            max_depth = max_depth.max(total);
        }
        visiting.remove(&rip);
        let budget = if boundary_rips.contains(&rip) || rip == run_network_rip {
            (max_depth + 256).div_ceil(16) * 16
        } else {
            max_depth
        };
        memo.insert(rip, budget);
        Ok(budget)
    }

    let mut out = HashMap::new();
    let root_budget = dfs(
        run_network_rip,
        symbols,
        boundary_rips,
        run_network_rip,
        &profiles,
        &mut memo,
        &mut visiting,
    )?;
    if root_budget.saturating_add(ISR_RESERVE_BYTES) > KERNEL_STACK_BYTES - MIN_HEADROOM_BYTES {
        return Err(format!(
            "bottom-up root stack budget {root_budget} B violates 128 KiB headroom floor (max {} B)",
            KERNEL_STACK_BYTES - MIN_HEADROOM_BYTES - ISR_RESERVE_BYTES
        ));
    }
    out.insert(run_network_rip, root_budget);
    for &r in boundary_rips {
        let b = dfs(
            r,
            symbols,
            boundary_rips,
            run_network_rip,
            &profiles,
            &mut memo,
            &mut visiting,
        )?;
        out.insert(r, b);
    }
    Ok(out)
}
