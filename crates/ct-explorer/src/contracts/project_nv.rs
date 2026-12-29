//! Sound projection of a full-nonvolatile-mask M2 `CompositionalUnitCert` to a subset `nv_mask`.
//!
//! Instead of re-exploring and re-certifying a module for every subset of caller-live
//! callee-saved registers (`nv_mask`), we certify each `(rip, variant)` once at its full
//! `preserved_nonvol_mask()` and project it to any subset `target_nv_mask`, verifying the
//! projected unit with `check_partial_module_bundle` (frozen `uws-x86-ct`).

use crate::contracts::DEFAULT_STEADY_STATE_SENTINEL_RIP;
use crate::contracts::rsp_bounds::check_safety_func_stack_ok_mirror;
use crate::explorer::{
    OwnedAltExitSpec, OwnedBlockCert, OwnedBlockReleaseCert, OwnedCallReleaseCert,
    OwnedFuncReleaseCert, OwnedInstReleaseCert, check_partial_secrecy_bundle,
    diagnose_owned_bundle,
};
use uws_x86_ct::isa::model::ReleasePointSpec;
use uws_x86_ct::symbolic::block::check_symbolic_block_cert;
use uws_x86_ct::symbolic::cert::{
    BlockCert, FuncCert, M3CallRangeBind, M3EdgeRangeMap, M3ExitRangeTransfer,
    M3RepStridedCopyCert, PubMemRange, PubRangeAccessCert, PubRangeOp, PubRangeSurviveCert,
    PubRangeWriteCert, ReleaseWitness, SymbolicPolicy, check_func_wf_exec,
};

use std::collections::{HashMap, HashSet};

use uws_x86_ct::isa::model::{MemAddr, Operand, RegOrMem, Width, X86Inst};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FreshLoadBind, FreshVarDecl,
    MAX_BLOCK_NODES, ProofRule, SymNode, TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::{
    InstCertHint, MAX_OVERRIDES, MemAccessCert, PubOpHint, SingleTracePromote, StepBlockCtx,
    is_ext_nonterm_inst, step_sym_ext_inst, step_sym_hw_rng_single_trace, step_sym_inst,
};

use super::rsp_bounds::{
    ensure_safety_func_stack_steps, ensure_safety_rsp_bounds_in_func, replay_apply_st_promote,
};
use super::types::{
    BoundaryCallEdge, BoundaryContractTable, CompositionalUnitCert, DeclaredFnSpec,
    WIN64_NONVOLATILE_REGS,
};
use crate::explorer::{OwnedEdgeCert, OwnedFuncCert, OwnedTermCert, decode_at_rip};
use uws_ct_dag::pe::PeSections;

fn flag_uses_dropped(f: AbsFlagPub, dropped: &HashSet<u16>) -> bool {
    match f {
        AbsFlagPub::Const(_) => false,
        AbsFlagPub::Sym(node) => dropped.contains(&node),
    }
}

fn compute_dropped_nodes(nodes: &[SymNode], dropped_vars: &HashSet<u16>) -> HashSet<u16> {
    let mut dropped = HashSet::new();
    if dropped_vars.is_empty() {
        return dropped;
    }
    for (idx, &node) in nodes.iter().enumerate() {
        let is_drop = match node {
            SymNode::Var(v) => dropped_vars.contains(&v),
            SymNode::UnaryVal { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::UnaryFlag { a, .. } => dropped.contains(&a),
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                dropped.contains(&dst) || dropped.contains(&src) || dropped.contains(&cnt)
            }
            SymNode::AluVal { a, b, cf_in, .. } => {
                dropped.contains(&a) || dropped.contains(&b) || flag_uses_dropped(cf_in, &dropped)
            }
            SymNode::AluFlag { a, b, cf_in, .. } => {
                dropped.contains(&a) || dropped.contains(&b) || flag_uses_dropped(cf_in, &dropped)
            }
            SymNode::MulLo { a, b, .. }
            | SymNode::MulHi { a, b, .. }
            | SymNode::MulOvf { a, b, .. } => dropped.contains(&a) || dropped.contains(&b),
            SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                dropped.contains(&lo) || dropped.contains(&hi) || dropped.contains(&div)
            }
            SymNode::BitSetVal { a, bit_off, .. } | SymNode::BtCf { a, bit_off, .. } => {
                dropped.contains(&a) || dropped.contains(&bit_off)
            }
            SymNode::SetccVal { cond } => flag_uses_dropped(cond, &dropped),
            SymNode::ShiftVal { a, cnt, .. } | SymNode::ShiftFlag { a, cnt, .. } => {
                dropped.contains(&a) || dropped.contains(&cnt)
            }
            SymNode::AddrVal { base, index, .. } => {
                base.is_some_and(|x| dropped.contains(&x))
                    || index.is_some_and(|x| dropped.contains(&x))
            }
            SymNode::LoadPub { addr, .. } => dropped.contains(&addr),
            SymNode::Ite { cond, t_val, f_val } => {
                flag_uses_dropped(cond, &dropped)
                    || dropped.contains(&t_val)
                    || dropped.contains(&f_val)
            }
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => [b0, b1, b2, b3, b4, b5, b6, b7].iter().any(|b| match *b {
                AbsBytePub::SymByte { node, .. } => dropped.contains(&node),
                AbsBytePub::Const(_) => false,
            }),
            SymNode::CondCode {
                cf, pf, zf, sf, of, ..
            } => [cf, pf, zf, sf, of].iter().any(|f| match *f {
                AbsFlag::Sym(n) => dropped.contains(&n),
                AbsFlag::Secret | AbsFlag::Const(_) => false,
            }),
            SymNode::Const(_) => false,
        };
        if is_drop {
            dropped.insert(idx as u16);
        }
    }
    dropped
}

fn constraint_uses_dropped(c: &Constraint, dropped: &HashSet<u16>) -> bool {
    match *c {
        Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } => {
            dropped.contains(&a) || dropped.contains(&b)
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            dropped.contains(&b1)
                || dropped.contains(&l1)
                || dropped.contains(&b2)
                || dropped.contains(&l2)
        }
        Constraint::DivValid { lo, hi, div, .. } => {
            dropped.contains(&lo) || dropped.contains(&hi) || dropped.contains(&div)
        }
        Constraint::FlagEq { flag_node, .. } => dropped.contains(&flag_node),
    }
}

fn scrub_regs(regs: &mut [AbsByte; 128], dropped_nodes: &HashSet<u16>) {
    for b in regs.iter_mut() {
        if let AbsByte::PubExpr { node, .. } = *b {
            if dropped_nodes.contains(&node) {
                *b = AbsByte::Secret;
            }
        }
    }
}

fn ov_uses_dropped(ov: &TrackedMemByte, dropped_nodes: &HashSet<u16>) -> bool {
    matches!(ov.val, AbsByte::PubExpr { node, .. } if dropped_nodes.contains(&node))
}

fn pub_mem_range_uses_dropped(pr: &PubMemRange, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&pr.off_node) || dropped.contains(&pr.len_node)
}

fn mem_access_uses_dropped(mc: &MemAccessCert, dropped: &HashSet<u16>) -> bool {
    mc.base_node.is_some_and(|n| dropped.contains(&n))
        || mc.index_node.is_some_and(|n| dropped.contains(&n))
        || dropped.contains(&mc.raw_addr_node)
        || dropped.contains(&mc.addr_node)
        || dropped.contains(&mc.off_node)
        || dropped.contains(&mc.off_add_node)
        || dropped.contains(&mc.wb_add_node)
        || mc.load_pub_node.is_some_and(|n| dropped.contains(&n))
        || mc.sub_range.is_some_and(|sr| {
            dropped.contains(&sr.lo_const_node) || dropped.contains(&sr.hi_const_node)
        })
        || mc
            .stride_slot
            .is_some_and(|ss| dropped.contains(&ss.idx_node) || dropped.contains(&ss.mul_node))
        || mc.inv_val_cert.is_some_and(|iv| {
            dropped.contains(&iv.val_node)
                || dropped.contains(&iv.lo_const_node)
                || dropped.contains(&iv.hi_const_node)
                || dropped.contains(&iv.ptr_off_node)
                || dropped.contains(&iv.ptr_end_node)
        })
}

fn release_witness_uses_dropped(rw: &ReleaseWitness, dropped: &HashSet<u16>) -> bool {
    match rw {
        ReleaseWitness::Reg { var_node, .. } => dropped.contains(var_node),
        ReleaseWitness::MemSlice {
            rsp_hint,
            ptr_node,
            ptr_slot_mem,
            off_node,
            off_add_node,
            len_node,
            len_slot_mem,
            end_add_node,
            ..
        } => {
            rsp_hint.is_some_and(|h| dropped.contains(&h.node))
                || dropped.contains(ptr_node)
                || ptr_slot_mem
                    .as_ref()
                    .is_some_and(|mc| mem_access_uses_dropped(mc, dropped))
                || dropped.contains(off_node)
                || dropped.contains(off_add_node)
                || dropped.contains(len_node)
                || len_slot_mem
                    .as_ref()
                    .is_some_and(|mc| mem_access_uses_dropped(mc, dropped))
                || dropped.contains(end_add_node)
        }
    }
}

fn pub_range_access_uses_dropped(pr: &PubRangeAccessCert, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&pr.access_end_node) || dropped.contains(&pr.range_end_node)
}

fn pub_range_survive_uses_dropped(ps: &PubRangeSurviveCert, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&ps.w_end_node) || dropped.contains(&ps.pr_end_node)
}

fn pub_range_write_uses_dropped(pw: &PubRangeWriteCert, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&pw.new_off_node)
        || dropped.contains(&pw.new_len_node)
        || dropped.contains(&pw.write_off_node)
        || dropped.contains(&pw.write_len_node)
        || dropped.contains(&pw.write_end_node)
        || dropped.contains(&pw.old_end_node)
        || dropped.contains(&pw.new_end_node)
}

fn pub_range_op_uses_dropped(op: &PubRangeOp, dropped: &HashSet<u16>) -> bool {
    match op {
        PubRangeOp::Merge {
            new_off_node,
            new_len_node,
            end_a_node,
            end_b_node,
            new_end_node,
            ..
        } => {
            dropped.contains(new_off_node)
                || dropped.contains(new_len_node)
                || dropped.contains(end_a_node)
                || dropped.contains(end_b_node)
                || dropped.contains(new_end_node)
        }
        PubRangeOp::PromoteOvs {
            new_off_node,
            new_len_node,
            const_end_node,
            ..
        } => {
            dropped.contains(new_off_node)
                || dropped.contains(new_len_node)
                || dropped.contains(const_end_node)
        }
    }
}

fn edge_range_map_uses_dropped(em: &M3EdgeRangeMap, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&em.dst_end_node) || dropped.contains(&em.src_end_node)
}

fn call_range_bind_uses_dropped(cb: &M3CallRangeBind, dropped: &HashSet<u16>) -> bool {
    cb.shifted_off_node.is_some_and(|n| dropped.contains(&n))
        || dropped.contains(&cb.callee_end_node)
        || dropped.contains(&cb.caller_end_node)
}

fn exit_range_transfer_uses_dropped(et: &M3ExitRangeTransfer, dropped: &HashSet<u16>) -> bool {
    dropped.contains(&et.caller_off_node)
        || dropped.contains(&et.caller_len_node)
        || et.callee_end_node.is_some_and(|n| dropped.contains(&n))
}

fn rep_strided_copy_uses_dropped(rc: &M3RepStridedCopyCert, dropped: &HashSet<u16>) -> bool {
    rc.slot_cert
        .is_some_and(|ss| dropped.contains(&ss.idx_node) || dropped.contains(&ss.mul_node))
        || dropped.contains(&rc.slot_base_node)
        || dropped.contains(&rc.rel_off_node)
        || dropped.contains(&rc.win_lo_const_node)
        || dropped.contains(&rc.rel_end_node)
        || dropped.contains(&rc.win_hi_const_node)
        || dropped.contains(&rc.dst_off_add_node)
        || dropped.contains(&rc.src_delta_const_node)
        || dropped.contains(&rc.src_align_add_node)
}

fn m3_inst_uses_dropped(ic: &OwnedInstReleaseCert, dropped: &HashSet<u16>) -> bool {
    ic.releases
        .iter()
        .any(|r| release_witness_uses_dropped(r, dropped))
        || ic
            .pub_range_load
            .as_ref()
            .is_some_and(|pr| pub_range_access_uses_dropped(pr, dropped))
        || ic
            .pub_range_write
            .as_ref()
            .is_some_and(|pw| pub_range_write_uses_dropped(pw, dropped))
        || ic
            .secret_store_survive
            .iter()
            .any(|ps| pub_range_survive_uses_dropped(ps, dropped))
}

fn m3_call_uses_dropped(cc: &OwnedCallReleaseCert, dropped: &HashSet<u16>) -> bool {
    cc.pre_releases
        .iter()
        .any(|r| release_witness_uses_dropped(r, dropped))
        || cc
            .region_pub_binds
            .iter()
            .flatten()
            .any(|cb| call_range_bind_uses_dropped(cb, dropped))
        || cc
            .entry_range_binds
            .iter()
            .flatten()
            .any(|cb| call_range_bind_uses_dropped(cb, dropped))
        || cc
            .exit_range_transfers
            .iter()
            .any(|et| exit_range_transfer_uses_dropped(et, dropped))
        || cc
            .ret_edge_ranges
            .iter()
            .any(|em| edge_range_map_uses_dropped(em, dropped))
        || cc
            .post_call_pub_range_ops
            .iter()
            .any(|op| pub_range_op_uses_dropped(op, dropped))
        || cc
            .alt_exit_range_transfers
            .iter()
            .any(|et| exit_range_transfer_uses_dropped(et, dropped))
        || cc
            .alt_ret_edge_ranges
            .iter()
            .any(|em| edge_range_map_uses_dropped(em, dropped))
        || cc
            .alt_post_call_pub_range_ops
            .iter()
            .any(|op| pub_range_op_uses_dropped(op, dropped))
}

fn m3_block_uses_dropped(mb: &OwnedBlockReleaseCert, dropped: &HashSet<u16>) -> bool {
    mb.entry_pub_ranges
        .iter()
        .any(|pr| pub_mem_range_uses_dropped(pr, dropped))
        || mb
            .inst_certs
            .iter()
            .any(|ic| m3_inst_uses_dropped(ic, dropped))
        || mb
            .term_releases
            .iter()
            .any(|r| release_witness_uses_dropped(r, dropped))
        || mb
            .term_pub_range_load
            .as_ref()
            .is_some_and(|pr| pub_range_access_uses_dropped(pr, dropped))
        || mb
            .term_pub_range_write
            .as_ref()
            .is_some_and(|pw| pub_range_write_uses_dropped(pw, dropped))
        || mb
            .term_rep_strided_copy
            .as_ref()
            .is_some_and(|rc| rep_strided_copy_uses_dropped(rc, dropped))
        || mb
            .term_pub_range_ops
            .iter()
            .any(|op| pub_range_op_uses_dropped(op, dropped))
        || mb
            .edge_ranges
            .iter()
            .any(|em| edge_range_map_uses_dropped(em, dropped))
        || mb
            .edge2_ranges
            .iter()
            .any(|em| edge_range_map_uses_dropped(em, dropped))
        || mb
            .call_cert
            .as_ref()
            .is_some_and(|cc| m3_call_uses_dropped(cc, dropped))
        || mb
            .exit_ranges
            .iter()
            .any(|em| edge_range_map_uses_dropped(em, dropped))
}

fn for_each_edge_ref<'a>(term: &'a OwnedTermCert, mut f: impl FnMut(&'a OwnedEdgeCert)) {
    match term {
        OwnedTermCert::Jmp(e) | OwnedTermCert::Fallthrough { edge: e, .. } => f(e),
        OwnedTermCert::Jcc {
            taken_edge,
            not_taken_edge,
            ..
        } => {
            if let Some(e) = taken_edge {
                f(e);
            }
            if let Some(e) = not_taken_edge {
                f(e);
            }
        }
        OwnedTermCert::Call(cc) => {
            f(&cc.ret_edge);
            if let Some(ref alt) = cc.alt_ret {
                f(&alt.ret_edge);
            }
        }
        OwnedTermCert::Rep(rc) => {
            if let Some(ref e) = rc.done_edge {
                f(e);
            }
            if let Some(ref e) = rc.loop_edge {
                f(e);
            }
        }
        OwnedTermCert::Hlt(hc) => {
            f(&hc.stay_edge);
            if let Some(ref irq) = hc.irq {
                f(&irq.resume_edge);
            }
        }
        OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_) | OwnedTermCert::Ud2Unreachable(_) => {}
    }
}

fn for_each_edge_mut(term: &mut OwnedTermCert, mut f: impl FnMut(&mut OwnedEdgeCert)) {
    match term {
        OwnedTermCert::Jmp(e) | OwnedTermCert::Fallthrough { edge: e, .. } => f(e),
        OwnedTermCert::Jcc {
            taken_edge,
            not_taken_edge,
            ..
        } => {
            if let Some(e) = taken_edge {
                f(e);
            }
            if let Some(e) = not_taken_edge {
                f(e);
            }
        }
        OwnedTermCert::Call(cc) => {
            f(&mut cc.ret_edge);
            if let Some(alt) = &mut cc.alt_ret {
                f(&mut alt.ret_edge);
            }
        }
        OwnedTermCert::Rep(rc) => {
            if let Some(e) = &mut rc.done_edge {
                f(e);
            }
            if let Some(e) = &mut rc.loop_edge {
                f(e);
            }
        }
        OwnedTermCert::Hlt(hc) => {
            f(&mut hc.stay_edge);
            if let Some(irq) = &mut hc.irq {
                f(&mut irq.resume_edge);
            }
        }
        OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_) | OwnedTermCert::Ud2Unreachable(_) => {}
    }
}

fn scrub_inst_hint(hint: &mut InstCertHint, bn_dropped: &HashSet<u16>) {
    if hint.op1_pub.is_some_and(|p| bn_dropped.contains(&p.node)) {
        hint.op1_pub = None;
    }
    if hint.op2_pub.is_some_and(|p| bn_dropped.contains(&p.node)) {
        hint.op2_pub = None;
    }
    if hint.op3_pub.is_some_and(|p| bn_dropped.contains(&p.node)) {
        hint.op3_pub = None;
    }
    if hint.res_node.is_some_and(|n| bn_dropped.contains(&n)) {
        hint.res_node = None;
    }
    if hint.res_hi_node.is_some_and(|n| bn_dropped.contains(&n)) {
        hint.res_hi_node = None;
    }
    if hint.aux_node.is_some_and(|n| bn_dropped.contains(&n)) {
        hint.aux_node = None;
        hint.aux_step = None;
    }
    for f in &mut hint.flag_nodes {
        if f.is_some_and(|n| bn_dropped.contains(&n)) {
            *f = None;
        }
    }
    if matches!(
        hint.st_promote,
        Some(SingleTracePromote::Flag { var_node, .. } | SingleTracePromote::Reg { var_node, .. })
            if bn_dropped.contains(&var_node)
    ) {
        hint.st_promote = None;
    }
}

fn scrub_edge(
    edge: &mut OwnedEdgeCert,
    dst_entry_regs: &[AbsByte; 128],
    dst_kept_ov_indices: &[usize],
) {
    for b in 0..128usize {
        if dst_entry_regs[b] == AbsByte::Secret {
            edge.reg_eq_steps[b] = None;
        }
    }
    let filtered_ovs: Vec<Option<u16>> = dst_kept_ov_indices
        .iter()
        .map(|&old_i| edge.ov_eq_steps[old_i])
        .collect();
    edge.ov_eq_steps = filtered_ovs;
}

struct ProjEnv<'a> {
    table: &'a BoundaryContractTable,
    orig_internals: &'a HashMap<u16, OwnedFuncCert>,
    orig_m3_internals: Option<&'a HashMap<u16, OwnedFuncReleaseCert>>,
    orig_stubs: &'a HashMap<u16, (u64, usize, u16)>,
    local_isr_idx: Option<u16>,
    new_internals: HashMap<u16, OwnedFuncCert>,
    new_m3_internals: HashMap<u16, OwnedFuncReleaseCert>,
    new_stubs: HashMap<u16, (u64, usize, u16)>,
    internal_proj_cache: HashMap<(u16, Vec<u16>), u16>,
    stub_proj_cache: HashMap<(u64, usize, u16), u16>,
    next_local_idx: u16,
}

impl<'a> ProjEnv<'a> {
    fn alloc_idx(&mut self) -> Result<u16, String> {
        let idx = self.next_local_idx;
        self.next_local_idx = self
            .next_local_idx
            .checked_add(1)
            .ok_or_else(|| "project_nv: local callee index overflow".to_string())?;
        Ok(idx)
    }

    fn project_func(
        &mut self,
        func: &mut OwnedFuncCert,
        m3_func: Option<&OwnedFuncReleaseCert>,
        dropped_vars: &HashSet<u16>,
        is_root: bool,
    ) -> Result<(), String> {
        if dropped_vars.is_empty() {
            return Ok(());
        }
        let fn_dropped = compute_dropped_nodes(&func.func_nodes, dropped_vars);
        if func
            .preconditions
            .iter()
            .any(|c| constraint_uses_dropped(c, &fn_dropped))
            || func
                .postconditions
                .iter()
                .any(|c| constraint_uses_dropped(c, &fn_dropped))
            || func
                .regions
                .iter()
                .any(|r| fn_dropped.contains(&r.base_node) || fn_dropped.contains(&r.len_node))
            || fn_dropped.contains(&func.ret_addr_node)
        {
            return Err("dropped var referenced in func spec".to_string());
        }
        if let Some(mf) = m3_func {
            if mf.blocks.len() != func.blocks.len() {
                return Err("m3_func block count mismatch".to_string());
            }
            if mf
                .entry_pub_ranges
                .iter()
                .any(|pr| pub_mem_range_uses_dropped(pr, &fn_dropped))
                || mf
                    .exit_pub_ranges
                    .iter()
                    .any(|pr| pub_mem_range_uses_dropped(pr, &fn_dropped))
                || mf
                    .alt_exit_pub_ranges
                    .iter()
                    .any(|pr| pub_mem_range_uses_dropped(pr, &fn_dropped))
            {
                return Err("dropped var referenced in m3 func pub_ranges".to_string());
            }
        }
        if (!is_root || m3_func.is_some())
            && (func
                .entry_overrides
                .iter()
                .any(|o| ov_uses_dropped(o, &fn_dropped))
                || func
                    .exit_overrides
                    .iter()
                    .any(|o| ov_uses_dropped(o, &fn_dropped)))
        {
            return Err("dropped var referenced in func overrides".to_string());
        }

        scrub_regs(&mut func.entry_core.regs, &fn_dropped);
        scrub_regs(&mut func.exit_core.regs, &fn_dropped);
        if let Some(ref mut alt) = func.alt_exit {
            if alt
                .exit_overrides
                .iter()
                .any(|o| ov_uses_dropped(o, &fn_dropped))
            {
                return Err("dropped var referenced in alt_exit_overrides".to_string());
            }
            scrub_regs(&mut alt.exit_core.regs, &fn_dropped);
        }

        let n_blocks = func.blocks.len();
        if n_blocks == 0 {
            return Ok(());
        }
        let mut block_dropped_vars: Vec<HashSet<u16>> = vec![HashSet::new(); n_blocks];
        block_dropped_vars[0] = dropped_vars.clone();

        let mut changed = true;
        while changed {
            changed = false;
            for bi in 0..n_blocks {
                if block_dropped_vars[bi].is_empty() {
                    continue;
                }
                let bn_dropped =
                    compute_dropped_nodes(&func.blocks[bi].nodes, &block_dropped_vars[bi]);
                let mut edges: Vec<(u16, Vec<u16>)> = Vec::new();
                for_each_edge_ref(&func.blocks[bi].term, |e| {
                    edges.push((e.target_block, e.var_subst.clone()));
                });
                for (dst, var_subst) in edges {
                    let dst_i = dst as usize;
                    for (vi, &src_n) in var_subst.iter().enumerate() {
                        if bn_dropped.contains(&src_n)
                            && block_dropped_vars[dst_i].insert(vi as u16)
                        {
                            changed = true;
                        }
                    }
                }
            }
        }

        let mut block_dropped_nodes: Vec<HashSet<u16>> = Vec::with_capacity(n_blocks);
        let mut kept_ov_indices: Vec<Vec<usize>> = Vec::with_capacity(n_blocks);
        for bi in 0..n_blocks {
            let bn_dropped = compute_dropped_nodes(&func.blocks[bi].nodes, &block_dropped_vars[bi]);
            if let Some(mf) = m3_func {
                if !bn_dropped.is_empty() && m3_block_uses_dropped(&mf.blocks[bi], &bn_dropped) {
                    return Err(format!("dropped var referenced in m3 block[{bi}]"));
                }
            }
            scrub_regs(&mut func.blocks[bi].entry_core.regs, &bn_dropped);
            let mut kept = Vec::with_capacity(func.blocks[bi].entry_overrides.len());
            let mut new_ovs = Vec::with_capacity(func.blocks[bi].entry_overrides.len());
            for (oi, ov) in func.blocks[bi].entry_overrides.iter().enumerate() {
                if !ov_uses_dropped(ov, &bn_dropped) {
                    kept.push(oi);
                    new_ovs.push(*ov);
                }
            }
            func.blocks[bi].entry_overrides = new_ovs;
            block_dropped_nodes.push(bn_dropped);
            kept_ov_indices.push(kept);
        }

        let block_entry_regs: Vec<[AbsByte; 128]> =
            func.blocks.iter().map(|b| b.entry_core.regs).collect();
        let func_exit_regs = func.exit_core.regs;
        let func_alt_exit_regs = func.alt_exit.as_ref().map(|a| a.exit_core.regs);

        for bi in 0..n_blocks {
            let bn_dropped = &block_dropped_nodes[bi];
            for h in &mut func.blocks[bi].inst_hints {
                scrub_inst_hint(h, bn_dropped);
            }
            for_each_edge_mut(&mut func.blocks[bi].term, |e| {
                let dst = e.target_block as usize;
                scrub_edge(e, &block_entry_regs[dst], &kept_ov_indices[dst]);
            });

            match &mut func.blocks[bi].term {
                OwnedTermCert::Fallthrough { last_hint, .. } => {
                    scrub_inst_hint(last_hint, bn_dropped);
                }
                OwnedTermCert::Ret(rc) => {
                    let exit_regs = if rc.use_alt_exit {
                        func_alt_exit_regs.unwrap_or(func_exit_regs)
                    } else {
                        func_exit_regs
                    };
                    for b in 0..128usize {
                        if exit_regs[b] == AbsByte::Secret {
                            rc.exit_reg_eq_steps[b] = None;
                        }
                    }
                }
                OwnedTermCert::Call(cc) => {
                    let mut callee_dropped: HashSet<u16> = HashSet::new();
                    for (vi, &caller_n) in cc.callee_var_subst.iter().enumerate() {
                        if bn_dropped.contains(&caller_n) {
                            callee_dropped.insert(vi as u16);
                        }
                    }
                    if !callee_dropped.is_empty() {
                        let old_idx = cc.callee_idx;
                        if self.local_isr_idx == Some(old_idx) {
                            return Err("dropped var passed to ISR".to_string());
                        } else if let Some(&(b_rip, b_var, b_nv)) = self.orig_stubs.get(&old_idx) {
                            let contract = self
                                .table
                                .lookup_by_rip(b_rip)
                                .ok_or_else(|| format!("unknown boundary stub {b_rip:#x}"))?;
                            let b_spec = contract
                                .spec_variant(b_var)
                                .ok_or_else(|| format!("unknown stub variant {b_var}"))?;
                            let proj_b_spec = b_spec.project_nonvol_mask(b_nv);
                            let mut drop_r_mask: u16 = 0;
                            for &v_id in &callee_dropped {
                                let mut matched_r: Option<u8> = None;
                                for &r in &WIN64_NONVOLATILE_REGS {
                                    if (b_nv & (1u16 << r)) != 0
                                        && b_spec.is_pure_preserved_nonvol_reg(r)
                                    {
                                        if let AbsByte::PubExpr { node, byte_idx: 0 } =
                                            proj_b_spec.entry_core.regs[(r as usize) * 8]
                                        {
                                            if proj_b_spec.func_nodes.get(node as usize)
                                                == Some(&SymNode::Var(v_id))
                                            {
                                                matched_r = Some(r);
                                                break;
                                            }
                                        }
                                    }
                                }
                                let Some(r) = matched_r else {
                                    return Err(format!(
                                        "dropped var {v_id} in stub `{}` is not a pure nonvol reg",
                                        contract.id.name()
                                    ));
                                };
                                drop_r_mask |= 1u16 << r;
                                let base = (r as usize) * 8;
                                for k in 0..8usize {
                                    cc.entry_reg_eq_steps[base + k] = None;
                                }
                            }
                            let new_b_nv = b_nv & !drop_r_mask;
                            let new_idx = if new_b_nv == b_nv {
                                old_idx
                            } else if let Some(&existing) =
                                self.stub_proj_cache.get(&(b_rip, b_var, new_b_nv))
                            {
                                existing
                            } else {
                                let idx = self.alloc_idx()?;
                                self.new_stubs.insert(idx, (b_rip, b_var, new_b_nv));
                                self.stub_proj_cache.insert((b_rip, b_var, new_b_nv), idx);
                                idx
                            };
                            cc.callee_idx = new_idx;
                        } else if let Some(orig_callee) = self.orig_internals.get(&old_idx) {
                            let mut sorted_vars: Vec<u16> =
                                callee_dropped.iter().copied().collect();
                            sorted_vars.sort_unstable();
                            let cache_key = (old_idx, sorted_vars);
                            let new_idx =
                                if let Some(&existing) = self.internal_proj_cache.get(&cache_key) {
                                    existing
                                } else {
                                    let mut cloned = orig_callee.clone();
                                    let orig_m3_callee = self
                                        .orig_m3_internals
                                        .map(|m| {
                                            m.get(&old_idx).ok_or_else(|| {
                                                format!("missing m3 internal callee {old_idx}")
                                            })
                                        })
                                        .transpose()?;
                                    self.project_func(
                                        &mut cloned,
                                        orig_m3_callee,
                                        &callee_dropped,
                                        false,
                                    )?;
                                    let idx = self.alloc_idx()?;
                                    let callee_entry_regs = cloned.entry_core.regs;
                                    self.new_internals.insert(idx, cloned);
                                    if let Some(mc) = orig_m3_callee {
                                        self.new_m3_internals.insert(idx, mc.clone());
                                    }
                                    self.internal_proj_cache.insert(cache_key, idx);
                                    for b in 0..128usize {
                                        if callee_entry_regs[b] == AbsByte::Secret {
                                            cc.entry_reg_eq_steps[b] = None;
                                        }
                                    }
                                    idx
                                };
                            if let Some(proj_callee) = self.new_internals.get(&new_idx) {
                                for b in 0..128usize {
                                    if proj_callee.entry_core.regs[b] == AbsByte::Secret {
                                        cc.entry_reg_eq_steps[b] = None;
                                    }
                                }
                            }
                            cc.callee_idx = new_idx;
                        } else {
                            return Err(format!("dangling callee_idx {old_idx}"));
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

fn mem_addr_regs(addr: MemAddr) -> u16 {
    let mut mask = 0u16;
    if let Some(b) = addr.base {
        if b < 16 {
            mask |= 1u16 << b;
        }
    }
    if let Some((i, _)) = addr.index {
        if i < 16 {
            mask |= 1u16 << i;
        }
    }
    mask
}

fn reg_or_mem_regs(rm: RegOrMem) -> u16 {
    match rm {
        RegOrMem::Reg(r) if r < 16 => 1u16 << r,
        RegOrMem::Reg(_) => 0,
        RegOrMem::Mem(a) => mem_addr_regs(a),
    }
}

fn operand_regs(op: Operand) -> u16 {
    match op {
        Operand::Reg(r) if r < 16 => 1u16 << r,
        Operand::Reg(_) | Operand::Imm(_) => 0,
        Operand::Mem(a) => mem_addr_regs(a),
    }
}

/// Conservative bitmask of architectural GPRs read or written by `inst`.
fn inst_mentioned_regs(inst: X86Inst) -> u16 {
    use uws_x86_ct::isa::model::MulForm;
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Ud2 => 0,
        X86Inst::Mov { dst, src_op, .. } | X86Inst::AluBin { dst, src_op, .. } => {
            reg_or_mem_regs(dst) | operand_regs(src_op)
        }
        X86Inst::Movzx { dst_reg, src, .. }
        | X86Inst::Movsx { dst_reg, src, .. }
        | X86Inst::Cmovcc { dst_reg, src, .. } => {
            let d = if dst_reg < 16 { 1u16 << dst_reg } else { 0 };
            d | reg_or_mem_regs(src)
        }
        X86Inst::Lea { dst_reg, addr, .. } => {
            let d = if dst_reg < 16 { 1u16 << dst_reg } else { 0 };
            d | mem_addr_regs(addr)
        }
        X86Inst::AluUnary { dst, .. } | X86Inst::Shift { dst, .. } | X86Inst::Setcc { dst, .. } => {
            reg_or_mem_regs(dst)
        }
        X86Inst::DoubleShift { dst, src_reg, .. }
        | X86Inst::Xadd { dst, src_reg, .. }
        | X86Inst::Cmpxchg { dst, src_reg, .. } => {
            let s = if src_reg < 16 { 1u16 << src_reg } else { 0 };
            s | reg_or_mem_regs(dst)
        }
        X86Inst::BitTest { base, bit_off, .. } => reg_or_mem_regs(base) | operand_regs(bit_off),
        X86Inst::Mul { form, .. } => match form {
            MulForm::OneOp { src } => (1u16 << 0) | (1u16 << 2) | reg_or_mem_regs(src),
            MulForm::TwoOp { dst_reg, src } | MulForm::ThreeOp { dst_reg, src, .. } => {
                let d = if dst_reg < 16 { 1u16 << dst_reg } else { 0 };
                d | reg_or_mem_regs(src)
            }
        },
        X86Inst::Bswap { reg, .. }
        | X86Inst::Pop { dst_reg: reg }
        | X86Inst::Rdrand { dst_reg: reg, .. }
        | X86Inst::Rdseed { dst_reg: reg, .. } => {
            if reg < 16 {
                1u16 << reg
            } else {
                0
            }
        }
        X86Inst::Push { src_op } => (1u16 << 4) | operand_regs(src_op),
        X86Inst::Xchg { reg, rm, .. } => {
            let r = if reg < 16 { 1u16 << reg } else { 0 };
            r | reg_or_mem_regs(rm)
        }
        X86Inst::Cdqe { .. } => 1u16 << 0,
        X86Inst::Cqo { .. } => (1u16 << 0) | (1u16 << 2),
        X86Inst::Leave => (1u16 << 4) | (1u16 << 5),
        _ => u16::MAX,
    }
}

fn remap_abs_flag_pub(f: AbsFlagPub, remap: &impl Fn(u16) -> u16) -> AbsFlagPub {
    match f {
        AbsFlagPub::Const(b) => AbsFlagPub::Const(b),
        AbsFlagPub::Sym(n) => AbsFlagPub::Sym(remap(n)),
    }
}

fn remap_abs_flag(f: AbsFlag, remap: &impl Fn(u16) -> u16) -> AbsFlag {
    match f {
        AbsFlag::Const(b) => AbsFlag::Const(b),
        AbsFlag::Secret => AbsFlag::Secret,
        AbsFlag::Sym(n) => AbsFlag::Sym(remap(n)),
    }
}

fn remap_abs_byte_pub(b: AbsBytePub, remap: &impl Fn(u16) -> u16) -> AbsBytePub {
    match b {
        AbsBytePub::Const(c) => AbsBytePub::Const(c),
        AbsBytePub::SymByte { node, byte_idx } => AbsBytePub::SymByte {
            node: remap(node),
            byte_idx,
        },
    }
}

fn remap_abs_byte(b: AbsByte, remap: &impl Fn(u16) -> u16) -> AbsByte {
    match b {
        AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
            node: remap(node),
            byte_idx,
        },
        other => other,
    }
}

fn remap_regs_array(regs: &mut [AbsByte; 128], remap: &impl Fn(u16) -> u16) {
    for b in regs.iter_mut() {
        *b = remap_abs_byte(*b, remap);
    }
}

fn remap_sym_node(
    node: SymNode,
    old_ev: u16,
    old_vid_to_j: &HashMap<u16, u16>,
    k_u16: u16,
    remap: &impl Fn(u16) -> u16,
) -> SymNode {
    match node {
        SymNode::Const(c) => SymNode::Const(c),
        SymNode::Var(v) => {
            if v >= old_ev {
                SymNode::Var(v + k_u16)
            } else if let Some(&j) = old_vid_to_j.get(&v) {
                SymNode::Var(old_ev + j)
            } else {
                SymNode::Var(v)
            }
        }
        SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in,
        } => SymNode::AluVal {
            bin_op,
            w,
            a: remap(a),
            b: remap(b),
            cf_in: remap_abs_flag_pub(cf_in, remap),
        },
        SymNode::UnaryVal { un_op, w, a } => SymNode::UnaryVal {
            un_op,
            w,
            a: remap(a),
        },
        SymNode::ShiftVal { sh_op, w, a, cnt } => SymNode::ShiftVal {
            sh_op,
            w,
            a: remap(a),
            cnt: remap(cnt),
        },
        SymNode::DoubleShiftVal {
            left,
            w,
            dst,
            src,
            cnt,
        } => SymNode::DoubleShiftVal {
            left,
            w,
            dst: remap(dst),
            src: remap(src),
            cnt: remap(cnt),
        },
        SymNode::SignExt { src_w, dst_w, a } => SymNode::SignExt {
            src_w,
            dst_w,
            a: remap(a),
        },
        SymNode::CqoVal { w, a } => SymNode::CqoVal { w, a: remap(a) },
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => SymNode::AddrVal {
            base: base.map(remap),
            index: index.map(remap),
            scale,
            disp,
            mask,
        },
        SymNode::MulLo { signed, w, a, b } => SymNode::MulLo {
            signed,
            w,
            a: remap(a),
            b: remap(b),
        },
        SymNode::MulHi { signed, w, a, b } => SymNode::MulHi {
            signed,
            w,
            a: remap(a),
            b: remap(b),
        },
        SymNode::DivQuot {
            signed,
            w,
            lo,
            hi,
            div,
        } => SymNode::DivQuot {
            signed,
            w,
            lo: remap(lo),
            hi: remap(hi),
            div: remap(div),
        },
        SymNode::DivRem {
            signed,
            w,
            lo,
            hi,
            div,
        } => SymNode::DivRem {
            signed,
            w,
            lo: remap(lo),
            hi: remap(hi),
            div: remap(div),
        },
        SymNode::BitSetVal { w, a, bit_off } => SymNode::BitSetVal {
            w,
            a: remap(a),
            bit_off: remap(bit_off),
        },
        SymNode::Ite { cond, t_val, f_val } => SymNode::Ite {
            cond: remap_abs_flag_pub(cond, remap),
            t_val: remap(t_val),
            f_val: remap(f_val),
        },
        SymNode::SetccVal { cond } => SymNode::SetccVal {
            cond: remap_abs_flag_pub(cond, remap),
        },
        SymNode::LoadPub { addr, w } => SymNode::LoadPub {
            addr: remap(addr),
            w,
        },
        SymNode::PackBytes {
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
        } => SymNode::PackBytes {
            b0: remap_abs_byte_pub(b0, remap),
            b1: remap_abs_byte_pub(b1, remap),
            b2: remap_abs_byte_pub(b2, remap),
            b3: remap_abs_byte_pub(b3, remap),
            b4: remap_abs_byte_pub(b4, remap),
            b5: remap_abs_byte_pub(b5, remap),
            b6: remap_abs_byte_pub(b6, remap),
            b7: remap_abs_byte_pub(b7, remap),
        },
        SymNode::AluFlag {
            bin_op,
            w,
            a,
            b,
            cf_in,
            which,
        } => SymNode::AluFlag {
            bin_op,
            w,
            a: remap(a),
            b: remap(b),
            cf_in: remap_abs_flag_pub(cf_in, remap),
            which,
        },
        SymNode::UnaryFlag { un_op, w, a, which } => SymNode::UnaryFlag {
            un_op,
            w,
            a: remap(a),
            which,
        },
        SymNode::ShiftFlag {
            sh_op,
            w,
            a,
            cnt,
            which,
        } => SymNode::ShiftFlag {
            sh_op,
            w,
            a: remap(a),
            cnt: remap(cnt),
            which,
        },
        SymNode::DoubleShiftFlag {
            left,
            w,
            dst,
            src,
            cnt,
            which,
        } => SymNode::DoubleShiftFlag {
            left,
            w,
            dst: remap(dst),
            src: remap(src),
            cnt: remap(cnt),
            which,
        },
        SymNode::MulOvf { signed, w, a, b } => SymNode::MulOvf {
            signed,
            w,
            a: remap(a),
            b: remap(b),
        },
        SymNode::BtCf { w, a, bit_off } => SymNode::BtCf {
            w,
            a: remap(a),
            bit_off: remap(bit_off),
        },
        SymNode::CondCode {
            cc,
            cf,
            pf,
            zf,
            sf,
            of,
        } => SymNode::CondCode {
            cc,
            cf: remap_abs_flag(cf, remap),
            pf: remap_abs_flag(pf, remap),
            zf: remap_abs_flag(zf, remap),
            sf: remap_abs_flag(sf, remap),
            of: remap_abs_flag(of, remap),
        },
    }
}

fn remap_constraint(c: &mut Constraint, remap: &impl Fn(u16) -> u16) {
    match c {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } => {
            *a = remap(*a);
            *b = remap(*b);
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            *b1 = remap(*b1);
            *l1 = remap(*l1);
            *b2 = remap(*b2);
            *l2 = remap(*l2);
        }
        Constraint::FlagEq { flag_node, .. } => {
            *flag_node = remap(*flag_node);
        }
        Constraint::DivValid { lo, hi, div, .. } => {
            *lo = remap(*lo);
            *hi = remap(*hi);
            *div = remap(*div);
        }
    }
}

fn remap_verified_step(s: &mut VerifiedStep, remap: &impl Fn(u16) -> u16) {
    remap_constraint(&mut s.out, remap);
    match &mut s.rule {
        ProofRule::SuccPredOrder { const_node, .. } => {
            *const_node = remap(*const_node);
        }
        ProofRule::RingAddrId { aux_node } => {
            *aux_node = aux_node.map(remap);
        }
        ProofRule::RdataFiniteCheck { var_node, .. } => {
            *var_node = remap(*var_node);
        }
        _ => {}
    }
}

fn remap_mem_access(mc: &mut MemAccessCert, remap: &impl Fn(u16) -> u16) {
    mc.base_node = mc.base_node.map(remap);
    mc.index_node = mc.index_node.map(remap);
    mc.raw_addr_node = remap(mc.raw_addr_node);
    mc.addr_node = remap(mc.addr_node);
    mc.off_node = remap(mc.off_node);
    mc.off_add_node = remap(mc.off_add_node);
    mc.wb_add_node = remap(mc.wb_add_node);
    mc.load_pub_node = mc.load_pub_node.map(remap);
    if let Some(ref mut sr) = mc.sub_range {
        sr.lo_const_node = remap(sr.lo_const_node);
        sr.hi_const_node = remap(sr.hi_const_node);
    }
    if let Some(ref mut ss) = mc.stride_slot {
        ss.idx_node = remap(ss.idx_node);
        ss.mul_node = remap(ss.mul_node);
    }
    if let Some(ref mut iv) = mc.inv_val_cert {
        iv.val_node = remap(iv.val_node);
        iv.lo_const_node = remap(iv.lo_const_node);
        iv.hi_const_node = remap(iv.hi_const_node);
        iv.ptr_off_node = remap(iv.ptr_off_node);
        iv.ptr_end_node = remap(iv.ptr_end_node);
    }
}

fn remap_pub_op_hint(op: &mut PubOpHint, remap: &impl Fn(u16) -> u16) {
    op.node = remap(op.node);
}

fn remap_inst_hint(h: &mut InstCertHint, remap: &impl Fn(u16) -> u16) {
    if let Some(ref mut mc) = h.mem_dst {
        remap_mem_access(mc, remap);
    }
    if let Some(ref mut mc) = h.mem_src {
        remap_mem_access(mc, remap);
    }
    if let Some(ref mut op) = h.op1_pub {
        remap_pub_op_hint(op, remap);
    }
    if let Some(ref mut op) = h.op2_pub {
        remap_pub_op_hint(op, remap);
    }
    if let Some(ref mut op) = h.op3_pub {
        remap_pub_op_hint(op, remap);
    }
    h.res_node = h.res_node.map(remap);
    h.res_hi_node = h.res_hi_node.map(remap);
    h.aux_node = h.aux_node.map(remap);
    for f in &mut h.flag_nodes {
        *f = f.map(remap);
    }
    if let Some(ref mut prom) = h.st_promote {
        match prom {
            SingleTracePromote::Flag { var_node, .. }
            | SingleTracePromote::Reg { var_node, .. } => {
                *var_node = remap(*var_node);
            }
        }
    }
}

fn remap_fresh_var_decl(d: &mut FreshVarDecl, remap: &impl Fn(u16) -> u16) {
    if let FreshVarDecl::RegionInv {
        var_node,
        lo_const_node,
        hi_const_node,
        ptr_off_node,
        ptr_end_node,
        ..
    } = d
    {
        *var_node = remap(*var_node);
        *lo_const_node = remap(*lo_const_node);
        *hi_const_node = remap(*hi_const_node);
        *ptr_off_node = remap(*ptr_off_node);
        *ptr_end_node = remap(*ptr_end_node);
    }
}

fn remap_edge(
    e: &mut OwnedEdgeCert,
    num_func_vars: usize,
    efn_len: u16,
    k_u16: u16,
    remap: &impl Fn(u16) -> u16,
) {
    for v in &mut e.var_subst[num_func_vars..] {
        *v = remap(*v);
    }
    for j in 0..k_u16 {
        e.var_subst.push(efn_len + j);
    }
    let efn_u = efn_len as usize;
    let mut new_nm = Vec::with_capacity(e.node_map.len() + k_u16 as usize);
    new_nm.extend_from_slice(&e.node_map[..efn_u]);
    for j in 0..k_u16 {
        new_nm.push(efn_len + j);
    }
    for &m in &e.node_map[efn_u..] {
        new_nm.push(remap(m));
    }
    e.node_map = new_nm;
    for h in &mut e.edge_hyps {
        remap_constraint(h, remap);
    }
    for s in &mut e.edge_steps {
        remap_verified_step(s, remap);
    }
}

fn remap_term(
    term: &mut OwnedTermCert,
    num_func_vars: usize,
    efn_len: u16,
    k_u16: u16,
    promoted_regs: &[u8],
    remap: &impl Fn(u16) -> u16,
) {
    match term {
        OwnedTermCert::Jmp(e) => remap_edge(e, num_func_vars, efn_len, k_u16, remap),
        OwnedTermCert::Jcc {
            cond_node,
            taken_edge,
            not_taken_edge,
            ..
        } => {
            *cond_node = cond_node.map(remap);
            if let Some(e) = taken_edge {
                remap_edge(e, num_func_vars, efn_len, k_u16, remap);
            }
            if let Some(e) = not_taken_edge {
                remap_edge(e, num_func_vars, efn_len, k_u16, remap);
            }
        }
        OwnedTermCert::Fallthrough { last_hint, edge } => {
            remap_inst_hint(last_hint, remap);
            remap_edge(edge, num_func_vars, efn_len, k_u16, remap);
        }
        OwnedTermCert::Ret(rc) => {
            remap_pub_op_hint(&mut rc.rsp_hint, remap);
            remap_mem_access(&mut rc.ret_mem, remap);
            rc.new_rsp_raw_node = remap(rc.new_rsp_raw_node);
            rc.new_rsp_node = remap(rc.new_rsp_node);
            for v in &mut rc.exit_extra_var_subst {
                *v = remap(*v);
            }
            for m in &mut rc.exit_extra_node_map {
                *m = remap(*m);
            }
            for &r in promoted_regs {
                let base = (r as usize) * 8;
                for k in 0..8usize {
                    rc.exit_reg_eq_steps[base + k] = None;
                }
            }
        }
        OwnedTermCert::Call(cc) => {
            remap_pub_op_hint(&mut cc.rsp_hint, remap);
            cc.new_rsp_raw_node = remap(cc.new_rsp_raw_node);
            cc.new_rsp_node = remap(cc.new_rsp_node);
            remap_mem_access(&mut cc.push_mem, remap);
            cc.ret_addr_const_node = remap(cc.ret_addr_const_node);
            for v in &mut cc.callee_var_subst {
                *v = remap(*v);
            }
            for m in &mut cc.callee_node_map {
                *m = remap(*m);
            }
            for rb in &mut cc.region_binds {
                rb.sub_off_node = rb.sub_off_node.map(remap);
                rb.sub_base_add_node = remap(rb.sub_base_add_node);
                rb.sub_end_add_node = remap(rb.sub_end_add_node);
                if let Some(ref mut ss) = rb.sub_stride_slot {
                    ss.idx_node = remap(ss.idx_node);
                    ss.mul_node = remap(ss.mul_node);
                }
            }
            for v in &mut cc.callee_exit_var_nodes {
                *v = remap(*v);
            }
            for m in &mut cc.callee_exit_node_map {
                *m = remap(*m);
            }
            remap_edge(&mut cc.ret_edge, num_func_vars, efn_len, k_u16, remap);
            if let Some(ref mut alt) = cc.alt_ret {
                for v in &mut alt.callee_exit_var_nodes {
                    *v = remap(*v);
                }
                for m in &mut alt.callee_exit_node_map {
                    *m = remap(*m);
                }
                remap_edge(&mut alt.ret_edge, num_func_vars, efn_len, k_u16, remap);
            }
        }
        OwnedTermCert::Rep(rc) => {
            remap_pub_op_hint(&mut rc.rcx_hint, remap);
            rc.zero_node = remap(rc.zero_node);
            if let Some(ref mut e) = rc.done_edge {
                remap_edge(e, num_func_vars, efn_len, k_u16, remap);
            }
            for h in &mut rc.body_hyps {
                remap_constraint(h, remap);
            }
            for s in &mut rc.body_steps {
                remap_verified_step(s, remap);
            }
            if let Some(ref mut h) = rc.rsi_hint {
                remap_pub_op_hint(h, remap);
            }
            if let Some(ref mut h) = rc.rdi_hint {
                remap_pub_op_hint(h, remap);
            }
            if let Some(ref mut m) = rc.src_mem {
                remap_mem_access(m, remap);
            }
            if let Some(ref mut m) = rc.dst_mem {
                remap_mem_access(m, remap);
            }
            rc.new_rsi_raw_node = remap(rc.new_rsi_raw_node);
            rc.new_rsi_node = remap(rc.new_rsi_node);
            rc.new_rdi_raw_node = remap(rc.new_rdi_raw_node);
            rc.new_rdi_node = remap(rc.new_rdi_node);
            rc.new_rcx_raw_node = remap(rc.new_rcx_raw_node);
            rc.new_rcx_node = remap(rc.new_rcx_node);
            if let Some(ref mut e) = rc.loop_edge {
                remap_edge(e, num_func_vars, efn_len, k_u16, remap);
            }
        }
        OwnedTermCert::Hlt(hc) => {
            remap_edge(&mut hc.stay_edge, num_func_vars, efn_len, k_u16, remap);
            if let Some(ref mut irq) = hc.irq {
                remap_pub_op_hint(&mut irq.rsp_hint, remap);
                irq.sp_off_raw_node = remap(irq.sp_off_raw_node);
                irq.sp_bound_const_node = remap(irq.sp_bound_const_node);
                remap_edge(&mut irq.resume_edge, num_func_vars, efn_len, k_u16, remap);
            }
        }
        OwnedTermCert::Iretq(ic) => {
            remap_pub_op_hint(&mut ic.rsp_hint, remap);
            ic.cs_const_node = remap(ic.cs_const_node);
            ic.ss_const_node = remap(ic.ss_const_node);
            remap_mem_access(&mut ic.frame_rip_mem, remap);
            remap_mem_access(&mut ic.frame_cs_mem, remap);
            remap_mem_access(&mut ic.frame_rflags_mem, remap);
            remap_mem_access(&mut ic.frame_rsp_mem, remap);
            remap_pub_op_hint(&mut ic.new_rsp_hint, remap);
            remap_mem_access(&mut ic.frame_ss_mem, remap);
        }
        OwnedTermCert::Ud2Unreachable(_) => {}
    }
}

/// Promote dropped pure non-volatile registers in `root_cert.blocks[0]` via `SingleTracePromote::Reg`
/// before their first use, threading the promoted fresh variables through `blocks[1..]` as extra
/// block-entry variables. Returns any remaining unpromoted `old_vid`s (only possible if a dropped
/// reg is unused in `blocks[0]` and `blocks[0]` has no free `st_promote` slots before its first
/// existing fresh var).
fn promote_dropped_nonvol_regs(
    pe: &PeSections,
    root_cert: &mut OwnedFuncCert,
    dropped_regs: &[(u8, u16, u16)],
) -> Result<HashSet<u16>, String> {
    if dropped_regs.is_empty() {
        return Ok(HashSet::new());
    }
    if root_cert.blocks.is_empty() {
        return Err("empty root_cert.blocks".to_string());
    }
    let dropped_nodes: HashSet<u16> = dropped_regs.iter().map(|&(_, n, _)| n).collect();
    if root_cert
        .preconditions
        .iter()
        .any(|c| constraint_uses_dropped(c, &dropped_nodes))
        || root_cert
            .postconditions
            .iter()
            .any(|c| constraint_uses_dropped(c, &dropped_nodes))
        || root_cert
            .regions
            .iter()
            .any(|r| dropped_nodes.contains(&r.base_node) || dropped_nodes.contains(&r.len_node))
        || dropped_nodes.contains(&root_cert.ret_addr_node)
        || root_cert
            .entry_overrides
            .iter()
            .any(|o| ov_uses_dropped(o, &dropped_nodes))
        || root_cert
            .exit_overrides
            .iter()
            .any(|o| ov_uses_dropped(o, &dropped_nodes))
        || root_cert.alt_exit.as_ref().is_some_and(|alt| {
            alt.postconditions
                .iter()
                .any(|c| constraint_uses_dropped(c, &dropped_nodes))
                || alt
                    .exit_overrides
                    .iter()
                    .any(|o| ov_uses_dropped(o, &dropped_nodes))
        })
    {
        return Err("dropped reg referenced in func spec".to_string());
    }

    for blk in &root_cert.blocks {
        let mut has_b0_edge = false;
        for_each_edge_ref(&blk.term, |e| {
            if e.target_block == 0 {
                has_b0_edge = true;
            }
        });
        if has_b0_edge {
            return Err("back-edge to block[0]".to_string());
        }
    }

    // Replay block[0] to decode instructions and locate `first_existing_fv_idx`.
    let b0 = &root_cert.blocks[0];
    let mut core = b0.entry_core;
    let mut ov_buf = [TrackedMemByte {
        region_idx: 0,
        off: 0,
        val: AbsByte::Secret,
    }; MAX_OVERRIDES];
    let mut ov_len = b0.entry_overrides.len();
    if ov_len > MAX_OVERRIDES {
        return Err("b0 entry_overrides exceeds MAX_OVERRIDES".to_string());
    }
    ov_buf[..ov_len].copy_from_slice(&b0.entry_overrides);
    let mut cur_var = b0.num_entry_vars;
    let bctx = StepBlockCtx {
        num_entry_vars: b0.num_entry_vars,
        fresh_vars: &b0.fresh_vars,
        region_invs: &root_cert.region_invs,
    };
    let mut decoded_insts = Vec::with_capacity(b0.inst_hints.len());
    let mut first_existing_fv_idx = b0.inst_hints.len();
    for (idx, hint) in b0.inst_hints.iter().enumerate() {
        let prev_var = cur_var;
        let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
        decoded_insts.push(inst);
        if let Some(prom) = hint.st_promote {
            replay_apply_st_promote(&mut core, &mut cur_var, prom);
        }
        let mut bound_load: Option<FreshLoadBind> = None;
        let is_st_hw_rng = matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
            && hint.res_hi_node.is_some();
        let ok = if is_st_hw_rng {
            step_sym_hw_rng_single_trace(
                &b0.nodes,
                b0.num_vars,
                &root_cert.regions,
                &b0.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                bctx,
                &mut cur_var,
                inst,
                inst_len as u64,
                hint,
            )
        } else if is_ext_nonterm_inst(inst) {
            step_sym_ext_inst(
                &b0.nodes,
                b0.num_vars,
                &root_cert.regions,
                &b0.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                bctx,
                &mut cur_var,
                inst,
                inst_len as u64,
                hint,
            )
        } else {
            step_sym_inst(
                &b0.nodes,
                b0.num_vars,
                &root_cert.regions,
                &b0.steps,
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
                hint,
            )
        };
        if !ok {
            return Err(format!("b0 replay failed at inst[{idx}]"));
        }
        if cur_var > prev_var && first_existing_fv_idx == b0.inst_hints.len() {
            first_existing_fv_idx = idx;
        }
    }

    let inst_regs: Vec<u16> = decoded_insts
        .iter()
        .map(|&inst| inst_mentioned_regs(inst))
        .collect();
    let mut with_first_use: Vec<(usize, u8, u16, u16)> = dropped_regs
        .iter()
        .map(|&(r, old_node, old_vid)| {
            let first_use = inst_regs
                .iter()
                .position(|&m| (m & (1u16 << r)) != 0)
                .unwrap_or(usize::MAX);
            (first_use, r, old_node, old_vid)
        })
        .collect();
    with_first_use.sort_unstable_by_key(|&(fu, r, _, _)| (fu, r));

    let mut used_slots: HashSet<usize> = HashSet::new();
    let mut promotes: Vec<(usize, u8, u16, u16)> = Vec::new();
    let mut unpromoted_dropped_vars: HashSet<u16> = HashSet::new();

    for (first_use, r, old_node, old_vid) in with_first_use {
        let max_slot = first_use.min(first_existing_fv_idx.saturating_sub(1));
        let chosen = if first_existing_fv_idx == 0 {
            None
        } else {
            (0..=max_slot)
                .find(|&s| !used_slots.contains(&s) && b0.inst_hints[s].st_promote.is_none())
        };
        if let Some(slot) = chosen {
            used_slots.insert(slot);
            promotes.push((slot, r, old_node, old_vid));
        } else if first_use < usize::MAX {
            return Err(format!(
                "no free pre-use slot in b0 for r{r} (first_use={first_use}, first_existing_fv={first_existing_fv_idx})"
            ));
        } else {
            unpromoted_dropped_vars.insert(old_vid);
        }
    }

    if promotes.is_empty() {
        return Ok(unpromoted_dropped_vars);
    }

    promotes.sort_unstable_by_key(|&(slot, _, _, _)| slot);
    let k_usize = promotes.len();
    let k_u16 = k_usize as u16;
    let efn_len = root_cert.entry_func_node_len;
    let efn_u = efn_len as usize;
    let num_func_vars = root_cert.num_func_vars as usize;

    for blk in &root_cert.blocks {
        if (blk.num_vars as usize) + k_usize > 65534 || blk.nodes.len() + k_usize > MAX_BLOCK_NODES
        {
            return Err("block node/var budget overflow on promotion".to_string());
        }
    }

    let mut old_node_to_new: HashMap<u16, u16> = HashMap::with_capacity(k_usize);
    let mut old_vid_to_j: HashMap<u16, u16> = HashMap::with_capacity(k_usize);
    let mut promoted_regs: Vec<u8> = Vec::with_capacity(k_usize);
    for (j, &(_, r, old_node, old_vid)) in promotes.iter().enumerate() {
        old_node_to_new.insert(old_node, efn_len + j as u16);
        old_vid_to_j.insert(old_vid, j as u16);
        promoted_regs.push(r);
    }
    let remap = |n: u16| -> u16 {
        if let Some(&nn) = old_node_to_new.get(&n) {
            nn
        } else if n >= efn_len {
            n + k_u16
        } else {
            n
        }
    };

    for &r in &promoted_regs {
        let base = (r as usize) * 8;
        for k in 0..8usize {
            root_cert.entry_core.regs[base + k] = AbsByte::Secret;
            root_cert.exit_core.regs[base + k] = AbsByte::Secret;
            if let Some(ref mut alt) = root_cert.alt_exit {
                alt.exit_core.regs[base + k] = AbsByte::Secret;
            }
        }
    }

    for (bi, blk) in root_cert.blocks.iter_mut().enumerate() {
        let old_ev = blk.num_entry_vars;
        let mut new_nodes = Vec::with_capacity(blk.nodes.len() + k_usize);
        new_nodes.extend_from_slice(&blk.nodes[..efn_u]);
        for j in 0..k_u16 {
            new_nodes.push(SymNode::Var(old_ev + j));
        }
        for &node in &blk.nodes[efn_u..] {
            new_nodes.push(remap_sym_node(node, old_ev, &old_vid_to_j, k_u16, &remap));
        }
        blk.nodes = new_nodes;

        for fv in &mut blk.fresh_vars {
            remap_fresh_var_decl(fv, &remap);
        }

        if bi == 0 {
            let mut new_fv = vec![FreshVarDecl::Unconstrained; k_usize];
            new_fv.extend(blk.fresh_vars.iter().copied());
            blk.fresh_vars = new_fv;
            blk.num_vars += k_u16;
            for &r in &promoted_regs {
                let base = (r as usize) * 8;
                for k in 0..8usize {
                    blk.entry_core.regs[base + k] = AbsByte::Secret;
                }
            }
            for c in &mut blk.assumptions[blk.num_entry_assumptions as usize..] {
                remap_constraint(c, &remap);
            }
        } else {
            blk.num_entry_vars += k_u16;
            blk.num_vars += k_u16;
            blk.entry_node_len += k_u16;
            remap_regs_array(&mut blk.entry_core.regs, &remap);
            blk.entry_core.flags.cf = remap_abs_flag(blk.entry_core.flags.cf, &remap);
            blk.entry_core.flags.pf = remap_abs_flag(blk.entry_core.flags.pf, &remap);
            blk.entry_core.flags.af = remap_abs_flag(blk.entry_core.flags.af, &remap);
            blk.entry_core.flags.zf = remap_abs_flag(blk.entry_core.flags.zf, &remap);
            blk.entry_core.flags.sf = remap_abs_flag(blk.entry_core.flags.sf, &remap);
            blk.entry_core.flags.of = remap_abs_flag(blk.entry_core.flags.of, &remap);
            for ov in &mut blk.entry_overrides {
                ov.val = remap_abs_byte(ov.val, &remap);
            }
            for c in &mut blk.assumptions {
                remap_constraint(c, &remap);
            }
        }

        for s in &mut blk.steps {
            remap_verified_step(s, &remap);
        }
        for h in &mut blk.inst_hints {
            remap_inst_hint(h, &remap);
        }
        if bi == 0 {
            for (j, &(slot, r, _, _)) in promotes.iter().enumerate() {
                blk.inst_hints[slot].st_promote = Some(SingleTracePromote::Reg {
                    reg: r,
                    width: Width::W64,
                    var_node: efn_len + j as u16,
                });
            }
        }
        remap_term(
            &mut blk.term,
            num_func_vars,
            efn_len,
            k_u16,
            &promoted_regs,
            &remap,
        );
    }

    Ok(unpromoted_dropped_vars)
}

/// Attempt to project `full_unit` (certified at `full_unit.key.2`) to `target_nv_mask`,
/// verifying the projected partial unit with frozen `check_partial_module_bundle`.
pub fn try_project_unit_nonvol_mask(
    pe: &PeSections,
    table: &BoundaryContractTable,
    isr_cert: &OwnedFuncCert,
    full_unit: &CompositionalUnitCert,
    base_spec: &DeclaredFnSpec,
    target_nv_mask: u16,
    m2_stack_top: Option<u64>,
) -> Result<CompositionalUnitCert, String> {
    let full_nv = full_unit.key.2;
    if target_nv_mask == full_nv {
        return Ok(full_unit.clone());
    }
    if (target_nv_mask & !full_nv) != 0 {
        return Err(format!(
            "target_nv_mask {target_nv_mask:#x} is not a subset of {full_nv:#x}"
        ));
    }

    let mut dropped_regs: Vec<(u8, u16, u16)> = Vec::new();
    for &r in &WIN64_NONVOLATILE_REGS {
        if (full_nv & (1u16 << r)) != 0
            && (target_nv_mask & (1u16 << r)) == 0
            && base_spec.is_pure_preserved_nonvol_reg(r)
        {
            if let AbsByte::PubExpr { node, byte_idx: 0 } =
                full_unit.root_cert.entry_core.regs[(r as usize) * 8]
            {
                if node == 0 || node >= full_unit.root_cert.entry_func_node_len {
                    return Err(format!(
                        "root nonvol reg r{r} node {node} out of entry range"
                    ));
                }
                if let Some(&SymNode::Var(vid)) = full_unit.root_cert.func_nodes.get(node as usize)
                {
                    dropped_regs.push((r, node, vid));
                } else {
                    return Err(format!("root nonvol reg r{r} node {node} is not Var"));
                }
            } else {
                return Err(format!("root nonvol reg r{r} is not PubExpr"));
            }
        }
    }

    let mut root_cert = full_unit.root_cert.clone();
    let unpromoted_dropped_vars = promote_dropped_nonvol_regs(pe, &mut root_cert, &dropped_regs)?;

    if unpromoted_dropped_vars.is_empty() {
        let max_existing = full_unit
            .internal_callees
            .keys()
            .chain(full_unit.stub_targets.keys())
            .chain(full_unit.local_isr_idx.iter())
            .copied()
            .max()
            .unwrap_or(0);
        let total_funcs = (max_existing as usize) + 1;
        let mut partial_funcs: Vec<Option<OwnedFuncCert>> = vec![None; total_funcs];
        partial_funcs[0] = Some(root_cert);
        let mut stub_indices: HashSet<u16> = HashSet::new();
        let mut stub_specs: HashMap<u16, DeclaredFnSpec> = HashMap::new();
        for (&fi, f) in &full_unit.internal_callees {
            partial_funcs[fi as usize] = Some(f.clone());
        }
        if let Some(isr_fi) = full_unit.local_isr_idx {
            partial_funcs[isr_fi as usize] = Some(isr_cert.clone());
        }
        for (&fi, &(rip, variant, nv_mask)) in &full_unit.stub_targets {
            stub_indices.insert(fi);
            let contract = table
                .lookup_by_rip(rip)
                .ok_or_else(|| format!("unknown boundary stub {rip:#x}"))?;
            let spec = contract
                .spec_variant(variant)
                .ok_or_else(|| format!("unknown stub variant {variant}"))?
                .project_nonvol_mask(nv_mask);
            partial_funcs[fi as usize] = Some(spec.to_wf_stub_cert_for_partial_check());
            stub_specs.insert(fi, spec);
        }
        let partial_funcs: Vec<OwnedFuncCert> = partial_funcs
            .into_iter()
            .map(|o| o.ok_or_else(|| "missing func slot in partial_funcs".to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        check_partial_module_bundle(pe, &partial_funcs, &stub_indices, &stub_specs, m2_stack_top)?;
        let mut iter = partial_funcs.into_iter();
        let proj_root = iter.next().unwrap();
        let mut boundary_calls = full_unit.boundary_calls.clone();
        for bc in &mut boundary_calls {
            bc.caller_name = proj_root.name.clone();
        }
        return Ok(CompositionalUnitCert {
            key: (full_unit.key.0, full_unit.key.1, target_nv_mask),
            name: proj_root.name.clone(),
            root_cert: proj_root,
            internal_callees: full_unit.internal_callees.clone(),
            stub_targets: full_unit.stub_targets.clone(),
            local_isr_idx: full_unit.local_isr_idx,
            boundary_calls,
            declared_spec: Some(base_spec.project_nonvol_mask(target_nv_mask)),
            m3_root_cert: None,
            m3_internal_callees: HashMap::new(),
        });
    }

    let max_existing = full_unit
        .internal_callees
        .keys()
        .chain(full_unit.stub_targets.keys())
        .chain(full_unit.local_isr_idx.iter())
        .copied()
        .max()
        .unwrap_or(0);

    let mut env = ProjEnv {
        table,
        orig_internals: &full_unit.internal_callees,
        orig_m3_internals: None,
        orig_stubs: &full_unit.stub_targets,
        local_isr_idx: full_unit.local_isr_idx,
        new_internals: full_unit.internal_callees.clone(),
        new_m3_internals: HashMap::new(),
        new_stubs: full_unit.stub_targets.clone(),
        internal_proj_cache: HashMap::new(),
        stub_proj_cache: HashMap::new(),
        next_local_idx: max_existing + 1,
    };

    env.project_func(&mut root_cert, None, &unpromoted_dropped_vars, true)?;

    // Prune unreachable internal callees / stubs and re-index densely in topological order
    // (0 = root, then reachable internal callees in reverse postorder, then stubs, then ISR).
    let mut reachable_callees: HashSet<u16> = HashSet::new();
    let mut visited_funcs: HashSet<u16> = HashSet::new();
    let mut internal_postorder: Vec<u16> = Vec::new();
    fn dfs_topo(
        fi: u16,
        root: &OwnedFuncCert,
        internals: &HashMap<u16, OwnedFuncCert>,
        visited: &mut HashSet<u16>,
        reachable: &mut HashSet<u16>,
        postorder: &mut Vec<u16>,
    ) {
        if !visited.insert(fi) {
            return;
        }
        let fref = if fi == 0 {
            root
        } else if let Some(f) = internals.get(&fi) {
            f
        } else {
            return;
        };
        let mut callees: Vec<u16> = Vec::new();
        for blk in &fref.blocks {
            if let OwnedTermCert::Call(cc) = &blk.term {
                let ci = cc.callee_idx;
                reachable.insert(ci);
                if internals.contains_key(&ci) && !callees.contains(&ci) {
                    callees.push(ci);
                }
            }
        }
        callees.sort_unstable();
        for ci in callees {
            dfs_topo(ci, root, internals, visited, reachable, postorder);
        }
        if fi != 0 {
            postorder.push(fi);
        }
    }
    dfs_topo(
        0,
        &root_cert,
        &env.new_internals,
        &mut visited_funcs,
        &mut reachable_callees,
        &mut internal_postorder,
    );
    internal_postorder.reverse();

    let mut old_to_new: HashMap<u16, u16> = HashMap::new();
    old_to_new.insert(0, 0);
    let mut next_idx = 1u16;
    for old_ci in internal_postorder {
        old_to_new.insert(old_ci, next_idx);
        next_idx += 1;
    }
    let mut reach_other: Vec<u16> = reachable_callees
        .iter()
        .copied()
        .filter(|ci| !old_to_new.contains_key(ci))
        .collect();
    reach_other.sort_unstable();
    for old_ci in reach_other {
        old_to_new.insert(old_ci, next_idx);
        next_idx += 1;
    }

    let rewrite_calls = |func: &mut OwnedFuncCert| {
        for blk in &mut func.blocks {
            if let OwnedTermCert::Call(cc) = &mut blk.term {
                cc.callee_idx = old_to_new[&cc.callee_idx];
            }
        }
    };
    rewrite_calls(&mut root_cert);

    let total_funcs = next_idx as usize;
    let mut partial_funcs: Vec<Option<OwnedFuncCert>> = vec![None; total_funcs];
    partial_funcs[0] = Some(root_cert.clone());

    let mut internal_callees: HashMap<u16, OwnedFuncCert> = HashMap::new();
    let mut stub_targets: HashMap<u16, (u64, usize, u16)> = HashMap::new();
    let mut stub_indices: HashSet<u16> = HashSet::new();
    let mut stub_specs: HashMap<u16, DeclaredFnSpec> = HashMap::new();
    let mut local_isr_idx: Option<u16> = None;

    for (&old_ci, &new_ci) in &old_to_new {
        if old_ci == 0 {
            continue;
        }
        if env.local_isr_idx == Some(old_ci) {
            local_isr_idx = Some(new_ci);
            partial_funcs[new_ci as usize] = Some(isr_cert.clone());
        } else if let Some(&(rip, variant, nv_mask)) = env.new_stubs.get(&old_ci) {
            stub_targets.insert(new_ci, (rip, variant, nv_mask));
            stub_indices.insert(new_ci);
            let contract = table
                .lookup_by_rip(rip)
                .ok_or_else(|| format!("unknown boundary stub {rip:#x}"))?;
            let spec = contract
                .spec_variant(variant)
                .ok_or_else(|| format!("unknown stub variant {variant}"))?
                .project_nonvol_mask(nv_mask);
            partial_funcs[new_ci as usize] = Some(spec.to_wf_stub_cert_for_partial_check());
            stub_specs.insert(new_ci, spec);
        } else if let Some(mut f) = env.new_internals.remove(&old_ci) {
            rewrite_calls(&mut f);
            partial_funcs[new_ci as usize] = Some(f.clone());
            internal_callees.insert(new_ci, f);
        } else {
            return Err(format!("missing projected callee {old_ci}"));
        }
    }

    let mut partial_funcs: Vec<OwnedFuncCert> = partial_funcs
        .into_iter()
        .map(|o| o.ok_or_else(|| "missing func slot in partial_funcs".to_string()))
        .collect::<Result<Vec<_>, _>>()?;

    for (idx, func) in partial_funcs.iter_mut().enumerate() {
        let fi = idx as u16;
        if stub_indices.contains(&fi) || local_isr_idx == Some(fi) {
            continue;
        }
        ensure_safety_rsp_bounds_in_func(pe, func)?;
        if let Some(stack_top) = m2_stack_top {
            ensure_safety_func_stack_steps(func, stack_top)?;
        }
    }

    check_partial_module_bundle(pe, &partial_funcs, &stub_indices, &stub_specs, m2_stack_top)?;

    let mut iter = partial_funcs.into_iter().enumerate();
    let (_, proj_root) = iter.next().unwrap();
    for (idx, func) in iter {
        let fi = idx as u16;
        if !stub_indices.contains(&fi) && local_isr_idx != Some(fi) {
            internal_callees.insert(fi, func);
        }
    }
    let mut boundary_calls: Vec<BoundaryCallEdge> = Vec::new();
    let mut seen_stubs: HashSet<(u64, usize, u16)> = HashSet::new();
    for &(rip, variant, nv_mask) in stub_targets.values() {
        if seen_stubs.insert((rip, variant, nv_mask)) {
            if let Some(c) = table.lookup_by_rip(rip) {
                if let Some(sp) = c.spec_variant(variant) {
                    boundary_calls.push(BoundaryCallEdge {
                        caller_name: proj_root.name.clone(),
                        callee_id: c.id,
                        callee_rip: rip,
                        spec_variant: variant,
                        nonvol_mask: nv_mask,
                        caller_stack_len: base_spec.max_stack_bytes,
                        call_stack_headroom: 0,
                        callee_max_stack_bytes: sp.max_stack_bytes,
                    });
                }
            }
        }
    }

    Ok(CompositionalUnitCert {
        key: (full_unit.key.0, full_unit.key.1, target_nv_mask),
        name: proj_root.name.clone(),
        root_cert: proj_root,
        internal_callees,
        stub_targets,
        local_isr_idx,
        boundary_calls,
        declared_spec: Some(base_spec.project_nonvol_mask(target_nv_mask)),
        m3_root_cert: None,
        m3_internal_callees: HashMap::new(),
    })
}

/// Attempt to project a full-`nv_mask` M3 `CompositionalUnitCert` (with `m3_root_cert` and
/// `m3_internal_callees`) to `target_nv_mask` by scrubbing dropped pure preserved non-volatile
/// registers without introducing `SingleTracePromote` (which M3 forbids), verifying the projected
/// unit fail-closed with `check_partial_secrecy_bundle`.
#[allow(clippy::too_many_arguments)]
pub fn try_project_secrecy_unit_nonvol_mask(
    pe: &PeSections,
    table: &BoundaryContractTable,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    full_unit: &CompositionalUnitCert,
    base_spec: &DeclaredFnSpec,
    target_nv_mask: u16,
) -> Result<CompositionalUnitCert, String> {
    let full_nv = full_unit.key.2;
    if target_nv_mask == full_nv {
        return Ok(full_unit.clone());
    }
    if (target_nv_mask & !full_nv) != 0 {
        return Err(format!(
            "target_nv_mask {target_nv_mask:#x} is not a subset of {full_nv:#x}"
        ));
    }
    let m3_root = full_unit
        .m3_root_cert
        .as_ref()
        .ok_or_else(|| "full M3 unit missing m3_root_cert".to_string())?;

    let mut dropped_vars: HashSet<u16> = HashSet::new();
    for &r in &WIN64_NONVOLATILE_REGS {
        if (full_nv & (1u16 << r)) != 0
            && (target_nv_mask & (1u16 << r)) == 0
            && base_spec.is_pure_preserved_nonvol_reg(r)
        {
            if let AbsByte::PubExpr { node, byte_idx: 0 } =
                full_unit.root_cert.entry_core.regs[(r as usize) * 8]
            {
                if node == 0 || node >= full_unit.root_cert.entry_func_node_len {
                    return Err(format!(
                        "root nonvol reg r{r} node {node} out of entry range"
                    ));
                }
                if let Some(&SymNode::Var(vid)) = full_unit.root_cert.func_nodes.get(node as usize)
                {
                    dropped_vars.insert(vid);
                } else {
                    return Err(format!("root nonvol reg r{r} node {node} is not Var"));
                }
            } else {
                return Err(format!("root nonvol reg r{r} is not PubExpr"));
            }
        }
    }
    if dropped_vars.is_empty() {
        return Err("no pure preserved nonvol regs dropped".to_string());
    }

    let max_existing = full_unit
        .internal_callees
        .keys()
        .chain(full_unit.stub_targets.keys())
        .chain(full_unit.local_isr_idx.iter())
        .copied()
        .max()
        .unwrap_or(0);

    let mut root_cert = full_unit.root_cert.clone();
    let mut env = ProjEnv {
        table,
        orig_internals: &full_unit.internal_callees,
        orig_m3_internals: Some(&full_unit.m3_internal_callees),
        orig_stubs: &full_unit.stub_targets,
        local_isr_idx: full_unit.local_isr_idx,
        new_internals: full_unit.internal_callees.clone(),
        new_m3_internals: full_unit.m3_internal_callees.clone(),
        new_stubs: full_unit.stub_targets.clone(),
        internal_proj_cache: HashMap::new(),
        stub_proj_cache: HashMap::new(),
        next_local_idx: max_existing + 1,
    };

    env.project_func(&mut root_cert, Some(m3_root), &dropped_vars, true)?;

    let mut m3_root_proj = m3_root.clone();
    let mut m3_internals_proj = env.new_m3_internals;
    // Drop/trim any `PubRangeOp::PromoteOvs` whose `StackFrame` slice lost a saved non-volatile
    // register override when `dropped_vars` were scrubbed to `AbsByte::Secret`.
    repair_m3_promote_ovs(pe, rps, &mut root_cert, &mut m3_root_proj);
    for (&old_ci, f) in env.new_internals.iter_mut() {
        if let Some(mf) = m3_internals_proj.get_mut(&old_ci) {
            repair_m3_promote_ovs(pe, rps, f, mf);
        }
    }
    env.new_m3_internals = m3_internals_proj;

    // Prune unreachable internal callees / stubs and re-index densely in topological order.
    let mut reachable_callees: HashSet<u16> = HashSet::new();
    let mut visited_funcs: HashSet<u16> = HashSet::new();
    let mut internal_postorder: Vec<u16> = Vec::new();
    fn dfs_topo_m3(
        fi: u16,
        root: &OwnedFuncCert,
        internals: &HashMap<u16, OwnedFuncCert>,
        visited: &mut HashSet<u16>,
        reachable: &mut HashSet<u16>,
        postorder: &mut Vec<u16>,
    ) {
        if !visited.insert(fi) {
            return;
        }
        let fref = if fi == 0 {
            root
        } else if let Some(f) = internals.get(&fi) {
            f
        } else {
            return;
        };
        let mut callees: Vec<u16> = Vec::new();
        for blk in &fref.blocks {
            if let OwnedTermCert::Call(cc) = &blk.term {
                let ci = cc.callee_idx;
                reachable.insert(ci);
                if internals.contains_key(&ci) && !callees.contains(&ci) {
                    callees.push(ci);
                }
            }
        }
        callees.sort_unstable();
        for ci in callees {
            dfs_topo_m3(ci, root, internals, visited, reachable, postorder);
        }
        if fi != 0 {
            postorder.push(fi);
        }
    }
    dfs_topo_m3(
        0,
        &root_cert,
        &env.new_internals,
        &mut visited_funcs,
        &mut reachable_callees,
        &mut internal_postorder,
    );
    internal_postorder.reverse();

    let mut old_to_new: HashMap<u16, u16> = HashMap::new();
    old_to_new.insert(0, 0);
    let mut next_idx = 1u16;
    for old_ci in internal_postorder {
        old_to_new.insert(old_ci, next_idx);
        next_idx += 1;
    }
    let mut reach_other: Vec<u16> = reachable_callees
        .iter()
        .copied()
        .filter(|ci| !old_to_new.contains_key(ci))
        .collect();
    reach_other.sort_unstable();
    for old_ci in reach_other {
        old_to_new.insert(old_ci, next_idx);
        next_idx += 1;
    }

    let rewrite_calls = |func: &mut OwnedFuncCert| {
        for blk in &mut func.blocks {
            if let OwnedTermCert::Call(cc) = &mut blk.term {
                cc.callee_idx = old_to_new[&cc.callee_idx];
            }
        }
    };
    rewrite_calls(&mut root_cert);

    let total_funcs = next_idx as usize;
    let mut partial_funcs: Vec<Option<OwnedFuncCert>> = vec![None; total_funcs];
    let mut partial_m3_funcs: Vec<Option<OwnedFuncReleaseCert>> = vec![None; total_funcs];
    let mut wf_stub_owned: Vec<Option<(OwnedFuncCert, OwnedFuncReleaseCert)>> =
        vec![None; total_funcs];
    partial_funcs[0] = Some(root_cert.clone());
    partial_m3_funcs[0] = Some(m3_root_proj.clone());

    let mut internal_callees: HashMap<u16, OwnedFuncCert> = HashMap::new();
    let mut m3_internal_callees: HashMap<u16, OwnedFuncReleaseCert> = HashMap::new();
    let mut stub_targets: HashMap<u16, (u64, usize, u16)> = HashMap::new();
    let mut stub_indices: HashSet<u16> = HashSet::new();
    let mut local_isr_idx: Option<u16> = None;

    for (&old_ci, &new_ci) in &old_to_new {
        if old_ci == 0 {
            continue;
        }
        if env.local_isr_idx == Some(old_ci) {
            local_isr_idx = Some(new_ci);
            partial_funcs[new_ci as usize] = Some(isr_cert.clone());
            partial_m3_funcs[new_ci as usize] = Some(isr_m3_cert.clone());
        } else if let Some(&(rip, variant, nv_mask)) = env.new_stubs.get(&old_ci) {
            stub_targets.insert(new_ci, (rip, variant, nv_mask));
            stub_indices.insert(new_ci);
            let contract = table
                .lookup_by_rip(rip)
                .ok_or_else(|| format!("unknown boundary stub {rip:#x}"))?;
            let spec = contract
                .spec_variant(variant)
                .ok_or_else(|| format!("unknown stub variant {variant}"))?
                .project_nonvol_mask(nv_mask);
            let wf_fn = spec.to_wf_stub_cert_for_partial_check();
            let wf_m3 = spec.to_wf_stub_release_cert_for_partial_check();
            partial_funcs[new_ci as usize] = Some(wf_fn.clone());
            partial_m3_funcs[new_ci as usize] = Some(wf_m3.clone());
            wf_stub_owned[new_ci as usize] = Some((wf_fn, wf_m3));
        } else if let Some(mut f) = env.new_internals.remove(&old_ci) {
            let mf = env
                .new_m3_internals
                .remove(&old_ci)
                .ok_or_else(|| format!("missing projected m3 callee {old_ci}"))?;
            rewrite_calls(&mut f);
            partial_funcs[new_ci as usize] = Some(f.clone());
            partial_m3_funcs[new_ci as usize] = Some(mf.clone());
            internal_callees.insert(new_ci, f);
            m3_internal_callees.insert(new_ci, mf);
        } else {
            return Err(format!("missing projected callee {old_ci}"));
        }
    }

    let partial_funcs: Vec<OwnedFuncCert> = partial_funcs
        .into_iter()
        .map(|o| o.ok_or_else(|| "missing func slot in M3 partial_funcs".to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let partial_m3_funcs: Vec<OwnedFuncReleaseCert> = partial_m3_funcs
        .into_iter()
        .map(|o| o.ok_or_else(|| "missing m3 func slot in M3 partial_m3_funcs".to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let wf_stub_refs: Vec<Option<(&OwnedFuncCert, &OwnedFuncReleaseCert)>> = wf_stub_owned
        .iter()
        .map(|o| o.as_ref().map(|(f, m)| (f, m)))
        .collect();

    check_partial_secrecy_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        rps,
        &partial_funcs,
        &partial_m3_funcs,
        &stub_indices,
        &wf_stub_refs,
    )?;

    let mut boundary_calls: Vec<BoundaryCallEdge> = Vec::new();
    let mut seen_stubs: HashSet<(u64, usize, u16)> = HashSet::new();
    for &(rip, variant, nv_mask) in stub_targets.values() {
        if seen_stubs.insert((rip, variant, nv_mask)) {
            if let Some(c) = table.lookup_by_rip(rip) {
                if let Some(sp) = c.spec_variant(variant) {
                    boundary_calls.push(BoundaryCallEdge {
                        caller_name: root_cert.name.clone(),
                        callee_id: c.id,
                        callee_rip: rip,
                        spec_variant: variant,
                        nonvol_mask: nv_mask,
                        caller_stack_len: base_spec.max_stack_bytes,
                        call_stack_headroom: 0,
                        callee_max_stack_bytes: sp.max_stack_bytes,
                    });
                }
            }
        }
    }

    Ok(CompositionalUnitCert {
        key: (full_unit.key.0, full_unit.key.1, target_nv_mask),
        name: root_cert.name.clone(),
        root_cert,
        internal_callees,
        stub_targets,
        local_isr_idx,
        boundary_calls,
        declared_spec: Some(base_spec.project_nonvol_mask(target_nv_mask)),
        m3_root_cert: Some(m3_root_proj),
        m3_internal_callees,
    })
}

fn find_or_push_const(nodes: &mut Vec<SymNode>, val: u64) -> Option<u16> {
    if let Some(pos) = nodes.iter().position(|n| *n == SymNode::Const(val)) {
        return u16::try_from(pos).ok();
    }
    if nodes.len() >= MAX_BLOCK_NODES {
        return None;
    }
    let idx = u16::try_from(nodes.len()).ok()?;
    nodes.push(SymNode::Const(val));
    Some(idx)
}

fn remap_mem_access_ref(mc: &mut MemAccessCert, remap: &impl Fn(u16) -> u16) {
    remap_mem_access(mc, remap);
}

fn remap_release_witness(rw: &mut ReleaseWitness, remap: &impl Fn(u16) -> u16) {
    match rw {
        ReleaseWitness::Reg { var_node, .. } => *var_node = remap(*var_node),
        ReleaseWitness::MemSlice {
            rsp_hint,
            ptr_node,
            ptr_slot_mem,
            off_node,
            off_add_node,
            len_node,
            len_slot_mem,
            end_add_node,
            ..
        } => {
            if let Some(h) = rsp_hint {
                remap_pub_op_hint(h, remap);
            }
            *ptr_node = remap(*ptr_node);
            if let Some(mc) = ptr_slot_mem {
                remap_mem_access_ref(mc, remap);
            }
            *off_node = remap(*off_node);
            *off_add_node = remap(*off_add_node);
            *len_node = remap(*len_node);
            if let Some(mc) = len_slot_mem {
                remap_mem_access_ref(mc, remap);
            }
            *end_add_node = remap(*end_add_node);
        }
    }
}

fn remap_pub_range_op(op: &mut PubRangeOp, remap: &impl Fn(u16) -> u16) {
    match op {
        PubRangeOp::Merge {
            new_off_node,
            new_len_node,
            end_a_node,
            end_b_node,
            new_end_node,
            ..
        } => {
            *new_off_node = remap(*new_off_node);
            *new_len_node = remap(*new_len_node);
            *end_a_node = remap(*end_a_node);
            *end_b_node = remap(*end_b_node);
            *new_end_node = remap(*new_end_node);
        }
        PubRangeOp::PromoteOvs {
            new_off_node,
            new_len_node,
            const_end_node,
            ..
        } => {
            *new_off_node = remap(*new_off_node);
            *new_len_node = remap(*new_len_node);
            *const_end_node = remap(*const_end_node);
        }
    }
}

fn remap_m3_edge_range_map(em: &mut M3EdgeRangeMap, remap: &impl Fn(u16) -> u16) {
    em.dst_end_node = remap(em.dst_end_node);
    em.src_end_node = remap(em.src_end_node);
}

fn remap_m3_block(mb: &mut OwnedBlockReleaseCert, remap: &impl Fn(u16) -> u16) {
    for pr in &mut mb.entry_pub_ranges {
        pr.off_node = remap(pr.off_node);
        pr.len_node = remap(pr.len_node);
    }
    for ic in &mut mb.inst_certs {
        for r in &mut ic.releases {
            remap_release_witness(r, remap);
        }
        if let Some(ref mut pr) = ic.pub_range_load {
            pr.access_end_node = remap(pr.access_end_node);
            pr.range_end_node = remap(pr.range_end_node);
        }
        if let Some(ref mut pw) = ic.pub_range_write {
            pw.new_off_node = remap(pw.new_off_node);
            pw.new_len_node = remap(pw.new_len_node);
            pw.write_off_node = remap(pw.write_off_node);
            pw.write_len_node = remap(pw.write_len_node);
            pw.write_end_node = remap(pw.write_end_node);
            pw.old_end_node = remap(pw.old_end_node);
            pw.new_end_node = remap(pw.new_end_node);
        }
        for ps in &mut ic.secret_store_survive {
            ps.w_end_node = remap(ps.w_end_node);
            ps.pr_end_node = remap(ps.pr_end_node);
        }
    }
    for r in &mut mb.term_releases {
        remap_release_witness(r, remap);
    }
    if let Some(ref mut pr) = mb.term_pub_range_load {
        pr.access_end_node = remap(pr.access_end_node);
        pr.range_end_node = remap(pr.range_end_node);
    }
    if let Some(ref mut pw) = mb.term_pub_range_write {
        pw.new_off_node = remap(pw.new_off_node);
        pw.new_len_node = remap(pw.new_len_node);
        pw.write_off_node = remap(pw.write_off_node);
        pw.write_len_node = remap(pw.write_len_node);
        pw.write_end_node = remap(pw.write_end_node);
        pw.old_end_node = remap(pw.old_end_node);
        pw.new_end_node = remap(pw.new_end_node);
    }
    if let Some(ref mut rc) = mb.term_rep_strided_copy {
        if let Some(ref mut ss) = rc.slot_cert {
            ss.idx_node = remap(ss.idx_node);
            ss.mul_node = remap(ss.mul_node);
        }
        rc.slot_base_node = remap(rc.slot_base_node);
        rc.rel_off_node = remap(rc.rel_off_node);
        rc.win_lo_const_node = remap(rc.win_lo_const_node);
        rc.rel_end_node = remap(rc.rel_end_node);
        rc.win_hi_const_node = remap(rc.win_hi_const_node);
        rc.dst_off_add_node = remap(rc.dst_off_add_node);
        rc.src_delta_const_node = remap(rc.src_delta_const_node);
        rc.src_align_add_node = remap(rc.src_align_add_node);
    }
    for op in &mut mb.term_pub_range_ops {
        remap_pub_range_op(op, remap);
    }
    for em in &mut mb.edge_ranges {
        remap_m3_edge_range_map(em, remap);
    }
    for em in &mut mb.edge2_ranges {
        remap_m3_edge_range_map(em, remap);
    }
    for em in &mut mb.exit_ranges {
        remap_m3_edge_range_map(em, remap);
    }
    if let Some(ref mut cc) = mb.call_cert {
        for r in &mut cc.pre_releases {
            remap_release_witness(r, remap);
        }
        for cb in cc.region_pub_binds.iter_mut().flatten() {
            cb.shifted_off_node = cb.shifted_off_node.map(remap);
            cb.callee_end_node = remap(cb.callee_end_node);
            cb.caller_end_node = remap(cb.caller_end_node);
        }
        for cb in cc.entry_range_binds.iter_mut().flatten() {
            cb.shifted_off_node = cb.shifted_off_node.map(remap);
            cb.callee_end_node = remap(cb.callee_end_node);
            cb.caller_end_node = remap(cb.caller_end_node);
        }
        for et in &mut cc.exit_range_transfers {
            et.caller_off_node = remap(et.caller_off_node);
            et.caller_len_node = remap(et.caller_len_node);
            et.callee_end_node = et.callee_end_node.map(remap);
        }
        for em in &mut cc.ret_edge_ranges {
            remap_m3_edge_range_map(em, remap);
        }
        for op in &mut cc.post_call_pub_range_ops {
            remap_pub_range_op(op, remap);
        }
        for et in &mut cc.alt_exit_range_transfers {
            et.caller_off_node = remap(et.caller_off_node);
            et.caller_len_node = remap(et.caller_len_node);
            et.callee_end_node = et.callee_end_node.map(remap);
        }
        for em in &mut cc.alt_ret_edge_ranges {
            remap_m3_edge_range_map(em, remap);
        }
        for op in &mut cc.alt_post_call_pub_range_ops {
            remap_pub_range_op(op, remap);
        }
    }
}

/// Find `SymNode::Const(val)` within `func.blocks[di].nodes[..entry_node_len]`, or insert it
/// at `entry_node_len` (shifting all internal nodes of `di` up by 1 and inserting the matching
/// constant node into every incoming edge's `node_map`).
fn find_or_insert_entry_const(
    func: &mut OwnedFuncCert,
    m3_func: &mut OwnedFuncReleaseCert,
    di: usize,
    val: u64,
) -> Option<u16> {
    let enl = func.blocks[di].entry_node_len as usize;
    if let Some(pos) = func.blocks[di].nodes[..enl]
        .iter()
        .position(|n| *n == SymNode::Const(val))
    {
        return u16::try_from(pos).ok();
    }
    if func.blocks[di].nodes.len() >= MAX_BLOCK_NODES {
        return None;
    }
    let insert_at = func.blocks[di].entry_node_len;
    let insert_u = insert_at as usize;
    let empty_vids: HashMap<u16, u16> = HashMap::new();
    let num_func_vars = func.num_func_vars as usize;
    let efn_len = func.entry_func_node_len;

    // Ensure every predecessor block can supply `Const(val)` in `node_map`.
    let n_blocks = func.blocks.len();
    for pi in 0..n_blocks {
        let mut hits = false;
        for_each_edge_ref(&func.blocks[pi].term, |e| {
            if e.target_block as usize == di {
                hits = true;
            }
        });
        if hits && find_or_push_const(&mut func.blocks[pi].nodes, val).is_none() {
            return None;
        }
    }
    for pi in 0..n_blocks {
        let mut hits = false;
        for_each_edge_ref(&func.blocks[pi].term, |e| {
            if e.target_block as usize == di {
                hits = true;
            }
        });
        if hits {
            let src_const_opt = func.blocks[pi]
                .nodes
                .iter()
                .position(|n| *n == SymNode::Const(val))
                .and_then(|p| u16::try_from(p).ok());
            let Some(src_c) = src_const_opt else {
                return None;
            };
            // Wait: if `pi == di` (self-loop), `src_c` will shift if `src_c >= insert_at`!
            let mapped_c = if pi == di && src_c >= insert_at {
                src_c + 1
            } else {
                src_c
            };
            for_each_edge_mut(&mut func.blocks[pi].term, |e| {
                if e.target_block as usize == di && insert_u <= e.node_map.len() {
                    e.node_map.insert(insert_u, mapped_c);
                }
            });
        }
    }

    let remap = |n: u16| -> u16 { if n >= insert_at { n + 1 } else { n } };
    let blk = &mut func.blocks[di];
    let old_ev = blk.num_entry_vars;
    blk.nodes.insert(insert_u, SymNode::Const(val));
    for node in &mut blk.nodes[insert_u + 1..] {
        *node = remap_sym_node(*node, old_ev, &empty_vids, 0, &remap);
    }
    blk.entry_node_len += 1;
    remap_regs_array(&mut blk.entry_core.regs, &remap);
    blk.entry_core.flags.cf = remap_abs_flag(blk.entry_core.flags.cf, &remap);
    blk.entry_core.flags.pf = remap_abs_flag(blk.entry_core.flags.pf, &remap);
    blk.entry_core.flags.af = remap_abs_flag(blk.entry_core.flags.af, &remap);
    blk.entry_core.flags.zf = remap_abs_flag(blk.entry_core.flags.zf, &remap);
    blk.entry_core.flags.sf = remap_abs_flag(blk.entry_core.flags.sf, &remap);
    blk.entry_core.flags.of = remap_abs_flag(blk.entry_core.flags.of, &remap);
    for ov in &mut blk.entry_overrides {
        ov.val = remap_abs_byte(ov.val, &remap);
    }
    for fv in &mut blk.fresh_vars {
        remap_fresh_var_decl(fv, &remap);
    }
    for c in &mut blk.assumptions {
        remap_constraint(c, &remap);
    }
    for s in &mut blk.steps {
        remap_verified_step(s, &remap);
    }
    for h in &mut blk.inst_hints {
        remap_inst_hint(h, &remap);
    }
    remap_term(&mut blk.term, num_func_vars, efn_len, 0, &[], &remap);
    remap_m3_block(&mut m3_func.blocks[di], &remap);
    Some(insert_at)
}

fn slot_idx_is_referenced_in_block(mb: &OwnedBlockReleaseCert, slot_idx: u8) -> bool {
    if mb.edge_ranges.iter().any(|e| e.src_idx == slot_idx)
        || mb.edge2_ranges.iter().any(|e| e.src_idx == slot_idx)
        || mb.exit_ranges.iter().any(|e| e.src_idx == slot_idx)
    {
        return true;
    }
    if let Some(ref cc) = mb.call_cert {
        if cc
            .region_pub_binds
            .iter()
            .flatten()
            .any(|b| b.caller_pr_idx == slot_idx)
            || cc
                .entry_range_binds
                .iter()
                .flatten()
                .any(|b| b.caller_pr_idx == slot_idx)
            || cc.ret_edge_ranges.iter().any(|e| e.src_idx == slot_idx)
            || cc.alt_ret_edge_ranges.iter().any(|e| e.src_idx == slot_idx)
        {
            return true;
        }
    }
    false
}

fn decrement_src_idx_above(mb: &mut OwnedBlockReleaseCert, removed: u8) {
    for e in &mut mb.edge_ranges {
        if e.src_idx > removed {
            e.src_idx -= 1;
        }
    }
    for e in &mut mb.edge2_ranges {
        if e.src_idx > removed {
            e.src_idx -= 1;
        }
    }
    for e in &mut mb.exit_ranges {
        if e.src_idx > removed {
            e.src_idx -= 1;
        }
    }
    if let Some(ref mut cc) = mb.call_cert {
        for b in cc.region_pub_binds.iter_mut().flatten() {
            if b.caller_pr_idx > removed {
                b.caller_pr_idx -= 1;
            }
        }
        for b in cc.entry_range_binds.iter_mut().flatten() {
            if b.caller_pr_idx > removed {
                b.caller_pr_idx -= 1;
            }
        }
        for e in &mut cc.ret_edge_ranges {
            if e.src_idx > removed {
                e.src_idx -= 1;
            }
        }
        for e in &mut cc.alt_ret_edge_ranges {
            if e.src_idx > removed {
                e.src_idx -= 1;
            }
        }
    }
}

/// Repair `PubRangeOp::PromoteOvs` entries in `m3_func` whose byte slice lost a saved non-volatile
/// register override during projection:
/// - Unreferenced broken `PromoteOvs` entries are dropped (shifting subsequent range indices).
/// - Referenced broken `PromoteOvs` entries whose range still has a single maximal surviving
///   contiguous `Const`/`PubExpr` sub-interval `[sub_lo, sub_hi)` are trimmed (updating any
///   const-only edge map bounds; soundness is still checked fail-closed by
///   `check_partial_secrecy_bundle`).
fn repair_m3_promote_ovs(
    pe: &PeSections,
    rps: &[ReleasePointSpec],
    func: &mut OwnedFuncCert,
    m3_func: &mut OwnedFuncReleaseCert,
) {
    use uws_x86_ct::symbolic::cert::MAX_PUB_RANGES;
    use uws_x86_ct::symbolic::domain::compute_node_var_bounds_exec;
    use uws_x86_ct::symbolic::release::{check_releases_at_rip_exec, step_m3_inst_exec};

    let n_blocks = func.blocks.len().min(m3_func.blocks.len());
    for bi in 0..n_blocks {
        let has_promote = m3_func.blocks[bi]
            .term_pub_range_ops
            .iter()
            .any(|op| matches!(op, PubRangeOp::PromoteOvs { .. }));
        if !has_promote {
            continue;
        }
        let b = &mut func.blocks[bi];
        let mb = &mut m3_func.blocks[bi];

        // Replay `b.inst_hints` to obtain the exact end-of-block `(ov_buf[0..ov_len], prs[0..pr_len])`.
        let mut core = b.entry_core;
        let mut ov_buf = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        }; MAX_OVERRIDES];
        let mut ov_len = b.entry_overrides.len();
        if ov_len > MAX_OVERRIDES {
            continue;
        }
        ov_buf[..ov_len].copy_from_slice(&b.entry_overrides);
        let mut prs = [PubMemRange {
            region_idx: 0,
            off_node: 0,
            len_node: 0,
        }; MAX_PUB_RANGES];
        let mut pr_len = mb.entry_pub_ranges.len();
        if pr_len > MAX_PUB_RANGES {
            continue;
        }
        prs[..pr_len].copy_from_slice(&mb.entry_pub_ranges);
        let mut cur_var = b.num_entry_vars;
        let bctx = StepBlockCtx {
            num_entry_vars: b.num_entry_vars,
            fresh_vars: &b.fresh_vars,
            region_invs: &func.region_invs,
        };
        let mut var_bounds = [0u16; MAX_BLOCK_NODES];
        let _ = compute_node_var_bounds_exec(&b.nodes, b.num_vars, &mut var_bounds);
        let mut replay_ok = true;
        for (idx, hint) in b.inst_hints.iter().enumerate() {
            let ic = mb.inst_certs[idx].as_ref();
            if !check_releases_at_rip_exec(
                &b.nodes,
                b.num_vars,
                &func.regions,
                &b.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                &mut prs,
                &mut pr_len,
                bctx,
                &mut cur_var,
                &var_bounds,
                rps,
                ic.releases,
            ) {
                replay_ok = false;
                break;
            }
            let Ok((inst, inst_len)) = decode_at_rip(pe.code_base, &pe.code, core.rip) else {
                replay_ok = false;
                break;
            };
            let mut bound_load: Option<FreshLoadBind> = None;
            let mut used_pub_r_idx: Option<u8> = None;
            if !step_m3_inst_exec(
                &b.nodes,
                b.num_vars,
                &func.regions,
                &b.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &mut ov_buf,
                &mut ov_len,
                &mut prs,
                &mut pr_len,
                bctx,
                &mut cur_var,
                &var_bounds,
                &mut bound_load,
                &mut used_pub_r_idx,
                inst,
                inst_len as u64,
                hint,
                &ic,
            ) {
                replay_ok = false;
                break;
            }
        }
        if !replay_ok {
            continue;
        }

        let is_byte_pub = |ridx: u8, off: u32| -> bool {
            for i in (0..ov_len).rev() {
                if ov_buf[i].region_idx == ridx && ov_buf[i].off == off {
                    return matches!(ov_buf[i].val, AbsByte::Const(_) | AbsByte::PubExpr { .. });
                }
            }
            false
        };

        let old_ops = std::mem::take(&mut mb.term_pub_range_ops);
        let mut new_ops = Vec::with_capacity(old_ops.len());
        let mut cur_pr_len = pr_len;
        let mut aborted = false;
        let mut trimmed_here: Vec<(u8, u64, u64, u64, u64)> = Vec::new();
        for (op_idx, op) in old_ops.iter().copied().enumerate() {
            if aborted {
                new_ops.push(op);
                continue;
            }
            match op {
                PubRangeOp::Merge { .. } => {
                    new_ops.push(op);
                    // Merge shrinks `pr_len` by 1.
                    cur_pr_len = cur_pr_len.saturating_sub(1);
                }
                PubRangeOp::PromoteOvs {
                    region_idx,
                    const_off,
                    const_len,
                    new_off_node,
                    new_len_node,
                    const_end_node,
                    region_end_bound_step,
                } => {
                    let all_pub = (0..const_len).all(|k| {
                        const_off
                            .checked_add(k)
                            .and_then(|v| u32::try_from(v).ok())
                            .is_some_and(|off| is_byte_pub(region_idx, off))
                    });
                    if all_pub {
                        new_ops.push(op);
                        cur_pr_len += 1;
                        continue;
                    }
                    let slot_idx = cur_pr_len as u8;
                    let used_in_later_merge = old_ops[op_idx + 1..].iter().any(|later| {
                        matches!(
                            *later,
                            PubRangeOp::Merge { idx_a, idx_b, .. }
                                if idx_a >= slot_idx || idx_b >= slot_idx
                        )
                    });
                    if used_in_later_merge {
                        new_ops.push(op);
                        cur_pr_len += 1;
                        aborted = true;
                        continue;
                    }
                    if !slot_idx_is_referenced_in_block(mb, slot_idx) {
                        decrement_src_idx_above(mb, slot_idx);
                        continue;
                    }
                    // Referenced: try trimming to the longest surviving contiguous sub-interval.
                    let mut best: Option<(u64, u64)> = None;
                    let mut k = 0u64;
                    while k < const_len {
                        let ok = const_off
                            .checked_add(k)
                            .and_then(|v| u32::try_from(v).ok())
                            .is_some_and(|off| is_byte_pub(region_idx, off));
                        if !ok {
                            k += 1;
                            continue;
                        }
                        let start = k;
                        while k < const_len
                            && const_off
                                .checked_add(k)
                                .and_then(|v| u32::try_from(v).ok())
                                .is_some_and(|off| is_byte_pub(region_idx, off))
                        {
                            k += 1;
                        }
                        let len = k - start;
                        if best.is_none_or(|(_, bl)| len > bl) {
                            best = Some((const_off + start, len));
                        }
                    }
                    let Some((sub_lo, sub_len)) = best else {
                        new_ops.push(op);
                        cur_pr_len += 1;
                        aborted = true;
                        continue;
                    };
                    let sub_hi = sub_lo + sub_len;
                    let old_hi = const_off + const_len;
                    let (n_off, n_len, n_end, n_step) = if sub_lo == const_off && sub_hi == old_hi {
                        (
                            new_off_node,
                            new_len_node,
                            const_end_node,
                            region_end_bound_step,
                        )
                    } else if let (Some(off_n), Some(len_n), Some(end_n)) = (
                        find_or_push_const(&mut b.nodes, sub_lo),
                        find_or_push_const(&mut b.nodes, sub_len),
                        find_or_push_const(&mut b.nodes, sub_hi),
                    ) {
                        let step = if sub_hi == old_hi {
                            region_end_bound_step
                        } else {
                            None
                        };
                        (off_n, len_n, end_n, step)
                    } else {
                        new_ops.push(op);
                        cur_pr_len += 1;
                        aborted = true;
                        continue;
                    };
                    // Patch `src_end_node` for any edge maps pointing to `slot_idx`.
                    for e in &mut mb.edge_ranges {
                        if e.src_idx == slot_idx && e.src_end_node == const_end_node {
                            e.src_end_node = n_end;
                        }
                    }
                    for e in &mut mb.edge2_ranges {
                        if e.src_idx == slot_idx && e.src_end_node == const_end_node {
                            e.src_end_node = n_end;
                        }
                    }
                    for e in &mut mb.exit_ranges {
                        if e.src_idx == slot_idx && e.src_end_node == const_end_node {
                            e.src_end_node = n_end;
                        }
                    }
                    if let Some(ref mut cc) = mb.call_cert {
                        for cb in cc.region_pub_binds.iter_mut().flatten() {
                            if cb.caller_pr_idx == slot_idx && cb.caller_end_node == const_end_node
                            {
                                cb.caller_end_node = n_end;
                            }
                        }
                        for cb in cc.entry_range_binds.iter_mut().flatten() {
                            if cb.caller_pr_idx == slot_idx && cb.caller_end_node == const_end_node
                            {
                                cb.caller_end_node = n_end;
                            }
                        }
                        for e in &mut cc.ret_edge_ranges {
                            if e.src_idx == slot_idx && e.src_end_node == const_end_node {
                                e.src_end_node = n_end;
                            }
                        }
                        for e in &mut cc.alt_ret_edge_ranges {
                            if e.src_idx == slot_idx && e.src_end_node == const_end_node {
                                e.src_end_node = n_end;
                            }
                        }
                    }
                    new_ops.push(PubRangeOp::PromoteOvs {
                        region_idx,
                        const_off: sub_lo,
                        const_len: sub_len,
                        new_off_node: n_off,
                        new_len_node: n_len,
                        const_end_node: n_end,
                        region_end_bound_step: n_step,
                    });
                    if sub_lo != const_off || sub_len != const_len {
                        trimmed_here.push((region_idx, const_off, const_len, sub_lo, sub_len));
                    }
                    cur_pr_len += 1;
                }
            }
        }
        mb.term_pub_range_ops = new_ops;
        // Propagate trimmed constant `PubMemRange`s to matching `entry_pub_ranges` in other
        // blocks of this function (e.g. loop headers that inherited `[lo, hi)` from `PromoteOvs`
        // including the dropped prologue saved-nonvol slots at the top of `StackFrame`).
        // Soundness is verified fail-closed by `check_partial_secrecy_bundle`.
        for (ridx, old_lo, old_len, sub_lo, sub_len) in trimmed_here {
            let mut dst_blocks: Vec<usize> = Vec::new();
            for_each_edge_ref(&func.blocks[bi].term, |e| {
                let d = e.target_block as usize;
                if d != 0 && d < n_blocks && !dst_blocks.contains(&d) {
                    dst_blocks.push(d);
                }
            });
            let mut q = dst_blocks;
            let mut seen = vec![false; n_blocks];
            while let Some(di) = q.pop() {
                if seen[di] {
                    continue;
                }
                seen[di] = true;
                let mut changed = false;
                let n_prs = m3_func.blocks[di].entry_pub_ranges.len();
                for pri in 0..n_prs {
                    let pr = m3_func.blocks[di].entry_pub_ranges[pri];
                    if pr.region_idx == ridx
                        && func.blocks[di].nodes.get(pr.off_node as usize)
                            == Some(&SymNode::Const(old_lo))
                        && func.blocks[di].nodes.get(pr.len_node as usize)
                            == Some(&SymNode::Const(old_len))
                    {
                        if let (Some(off_n), Some(len_n)) = (
                            find_or_insert_entry_const(func, m3_func, di, sub_lo),
                            find_or_insert_entry_const(func, m3_func, di, sub_len),
                        ) {
                            let old_end = old_lo + old_len;
                            let new_end = sub_lo + sub_len;
                            m3_func.blocks[di].entry_pub_ranges[pri].off_node = off_n;
                            m3_func.blocks[di].entry_pub_ranges[pri].len_node = len_n;
                            // Update any `pub_range_load` / `secret_store_survive` / `edge_ranges`
                            // inside `di` that cached `Const(old_end)` for `pub_range_idx == pri`.
                            if let Some(new_end_n) =
                                find_or_push_const(&mut func.blocks[di].nodes, new_end)
                            {
                                let pri_u8 = pri as u8;
                                let nodes_ref = &func.blocks[di].nodes;
                                let is_old_end = |n: u16| {
                                    nodes_ref.get(n as usize) == Some(&SymNode::Const(old_end))
                                };
                                for ic in &mut m3_func.blocks[di].inst_certs {
                                    if let Some(ref mut prl) = ic.pub_range_load {
                                        if prl.pub_range_idx == pri_u8
                                            && is_old_end(prl.range_end_node)
                                        {
                                            prl.range_end_node = new_end_n;
                                            prl.range_end_no_ovf_step = None;
                                        }
                                    }
                                    for ps in &mut ic.secret_store_survive {
                                        if ps.pub_range_idx == pri_u8 && is_old_end(ps.pr_end_node)
                                        {
                                            ps.pr_end_node = new_end_n;
                                            ps.pr_end_no_ovf_step = None;
                                        }
                                    }
                                }
                                if let Some(ref mut prl) = m3_func.blocks[di].term_pub_range_load {
                                    if prl.pub_range_idx == pri_u8 && is_old_end(prl.range_end_node)
                                    {
                                        prl.range_end_node = new_end_n;
                                        prl.range_end_no_ovf_step = None;
                                    }
                                }
                                for e in &mut m3_func.blocks[di].edge_ranges {
                                    if e.src_idx == pri_u8 && is_old_end(e.src_end_node) {
                                        e.src_end_node = new_end_n;
                                        e.src_end_no_ovf_step = None;
                                    }
                                }
                                for e in &mut m3_func.blocks[di].edge2_ranges {
                                    if e.src_idx == pri_u8 && is_old_end(e.src_end_node) {
                                        e.src_end_node = new_end_n;
                                        e.src_end_no_ovf_step = None;
                                    }
                                }
                                for e in &mut m3_func.blocks[di].exit_ranges {
                                    if e.src_idx == pri_u8 && is_old_end(e.src_end_node) {
                                        e.src_end_node = new_end_n;
                                        e.src_end_no_ovf_step = None;
                                    }
                                }
                                if let Some(ref mut cc) = m3_func.blocks[di].call_cert {
                                    for cb in cc.region_pub_binds.iter_mut().flatten() {
                                        if cb.caller_pr_idx == pri_u8
                                            && is_old_end(cb.caller_end_node)
                                        {
                                            cb.caller_end_node = new_end_n;
                                            cb.caller_end_no_ovf_step = None;
                                        }
                                    }
                                    for cb in cc.entry_range_binds.iter_mut().flatten() {
                                        if cb.caller_pr_idx == pri_u8
                                            && is_old_end(cb.caller_end_node)
                                        {
                                            cb.caller_end_node = new_end_n;
                                            cb.caller_end_no_ovf_step = None;
                                        }
                                    }
                                    for e in &mut cc.ret_edge_ranges {
                                        if e.src_idx == pri_u8 && is_old_end(e.src_end_node) {
                                            e.src_end_node = new_end_n;
                                            e.src_end_no_ovf_step = None;
                                        }
                                    }
                                    for e in &mut cc.alt_ret_edge_ranges {
                                        if e.src_idx == pri_u8 && is_old_end(e.src_end_node) {
                                            e.src_end_node = new_end_n;
                                            e.src_end_no_ovf_step = None;
                                        }
                                    }
                                }
                            }
                            changed = true;
                        }
                    }
                }
                if changed {
                    for_each_edge_ref(&func.blocks[di].term, |e| {
                        let d2 = e.target_block as usize;
                        if d2 != 0 && d2 < n_blocks && !seen[d2] {
                            q.push(d2);
                        }
                    });
                }
            }
        }
    }
}

pub fn check_partial_module_bundle(
    pe: &PeSections,
    partial_funcs: &[OwnedFuncCert],
    stub_indices: &HashSet<u16>,
    stub_specs: &HashMap<u16, DeclaredFnSpec>,
    m2_stack_top: Option<u64>,
) -> Result<(), String> {
    let mut check_owned: Vec<OwnedFuncCert> = Vec::with_capacity(partial_funcs.len());
    for (i, f) in partial_funcs.iter().enumerate() {
        let fi = i as u16;
        if stub_indices.contains(&fi) {
            let spec = stub_specs
                .get(&fi)
                .ok_or_else(|| format!("missing stub spec for partial func[{fi}]"))?;
            check_owned.push(spec.to_wf_stub_cert_for_partial_check());
        } else {
            check_owned.push(f.clone());
        }
    }

    let block_vecs: Vec<Vec<BlockCert<'_>>> = check_owned
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = check_owned
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| FuncCert {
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
            alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
            blocks: blks,
            uses_simd: f.uses_simd,
            block_entry_ymms: &f.block_entry_ymms,
            exit_ymm: f.exit_ymm,
        })
        .collect();

    for (fi, fref) in func_refs.iter().enumerate() {
        if !check_func_wf_exec(fref, pe.rdata_base, &pe.rdata) {
            let max_bn = fref.blocks.iter().map(|b| b.nodes.len()).max().unwrap_or(0);
            let max_bs = fref.blocks.iter().map(|b| b.steps.len()).max().unwrap_or(0);
            let reg_ok = uws_x86_ct::symbolic::cert::check_func_regions_valid(
                fref,
                pe.rdata_base,
                &pe.rdata,
            );
            return Err(format!(
                "partial check: check_func_wf_exec failed on func[{fi}] `{}` (blocks={}, fn_nodes={}, max_blk_nodes={max_bn}, max_blk_steps={max_bs}, reg_ok={reg_ok})",
                check_owned[fi].name,
                fref.blocks.len(),
                fref.func_nodes.len(),
            ));
        }
    }
    for (fi, fref) in func_refs.iter().enumerate() {
        if stub_indices.contains(&(fi as u16)) {
            continue;
        }
        if let Some(stack_top) = m2_stack_top {
            check_safety_func_stack_ok_mirror(&check_owned[fi], stack_top)
                .map_err(|e| format!("partial check: {e}"))?;
        }
        for bi in 0..fref.blocks.len() {
            let pol = SymbolicPolicy {
                single_trace: true,
                check_cfi_and_stack: false,
                diverging_root: false,
                allow_releases: false,
            };
            let ok = if fref.uses_simd {
                uws_x86_ct::symbolic::simd_block::check_simd_leaf_block_cert(
                    &func_refs,
                    None,
                    fi,
                    bi,
                    &[],
                    &pe.code,
                    pe.code_base,
                    pe.rdata_base,
                    &pe.rdata,
                    pol,
                )
            } else {
                check_symbolic_block_cert(
                    &func_refs,
                    None,
                    fi,
                    bi,
                    &[],
                    &pe.code,
                    pe.code_base,
                    pe.rdata_base,
                    &pe.rdata,
                    pol,
                )
            };
            if !ok {
                let b = &check_owned[fi].blocks[bi];
                let term_tag = match &b.term {
                    OwnedTermCert::Jmp(_) => "Jmp",
                    OwnedTermCert::Jcc { .. } => "Jcc",
                    OwnedTermCert::Call(cc) => {
                        return Err(format!(
                            "partial check: check_block_cert_mode failed on func[{fi}] `{}` block[{bi}] @ {:#x} (Call -> func[{}] `{}`)",
                            check_owned[fi].name,
                            b.entry_core.rip,
                            cc.callee_idx,
                            check_owned
                                .get(cc.callee_idx as usize)
                                .map(|c| c.name.as_str())
                                .unwrap_or("?"),
                        ));
                    }
                    OwnedTermCert::Ret(_) => "Ret",
                    OwnedTermCert::Iretq(_) => "Iretq",
                    OwnedTermCert::Hlt(hc) => {
                        return Err(format!(
                            "partial check: check_block_cert_mode failed on func[{fi}] `{}` block[{bi}] @ {:#x} (Hlt: if_flag={:?}, df={:?}, stay_target={}, irq={:?}, expected_irq_rip={:?}, funcs_len={})",
                            check_owned[fi].name,
                            b.entry_core.rip,
                            b.entry_core.flags.if_flag,
                            b.entry_core.flags.df,
                            hc.stay_edge.target_block,
                            hc.irq.as_ref().map(|ic| (
                                ic.isr_idx,
                                check_owned
                                    .get(ic.isr_idx as usize)
                                    .map(|f| (f.name.as_str(), f.entry_rip)),
                                ic.isr_scratch_bytes,
                                ic.stack_region_idx,
                                ic.sp_off,
                                ic.resume_edge.target_block,
                            )),
                            check_owned[fi].expected_irq_rip,
                            check_owned.len(),
                        ));
                    }
                    OwnedTermCert::Ud2Unreachable(_) => "Ud2",
                    OwnedTermCert::Rep(_) => "Rep",
                    OwnedTermCert::Fallthrough { .. } => "Fallthrough",
                };
                let diag = diagnose_owned_bundle(
                    pe.code_base,
                    &pe.code,
                    pe.rdata_base,
                    &pe.rdata,
                    DEFAULT_STEADY_STATE_SENTINEL_RIP,
                    &check_owned,
                );
                return Err(format!(
                    "partial check: check_block_cert_mode failed on func[{fi}] `{}` block[{bi}] @ {:#x} (term={term_tag}, hints={}): {diag}",
                    check_owned[fi].name,
                    b.entry_core.rip,
                    b.inst_hints.len(),
                ));
            }
        }
    }
    Ok(())
}
