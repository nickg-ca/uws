//! Branch B public-range load/write synthesis, Branch A survival, edge maps, and B4a/B4b promotion.

use super::inst_hint::{alloc_override_buf, build_inst_hint_secrecy_branch_b};
use super::secrecy_calls::ov_covers_pub_const;
use uws_ct_dag::dag::{ProofCtx, SymDag, read_reg_local};
pub(super) use uws_ct_dag::dag::{
    prove_subrange_contained, prove_sum_no_overflow_and_ule, subst_ule,
};
use uws_x86_ct::isa::model::{AluOp, Operand, RegOrMem, Width, X86Inst};
use uws_x86_ct::symbolic::cert::{
    CalleeRegionBind, M3EdgeRangeMap, MAX_PUB_RANGES, PubMemRange, PubRangeAccessCert, PubRangeOp,
    PubRangeSurviveCert, PubRangeWriteCert, PubRangeWriteMode,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlagPub, FreshLoadBind, FreshVarDecl, MemRegionSpec, RegionDefault,
    RegionKind, RegionValInv, SymNode, TrackedMemByte, check_abs_byte_is_pub,
    check_range_disjoint_secret_ranges, lookup_override_abs_exec, region_uses_overrides_exec,
    sym_node_eq,
};
use uws_x86_ct::symbolic::release::{
    check_pub_range_access_exec, m3_inst_write_mem_cert, m3_pub_load_mem_cert,
};
use uws_x86_ct::symbolic::step::{
    InstCertHint, MemAccessCert, StepBlockCtx, SymCoreState, is_ext_nonterm_inst, step_sym_inst,
};

fn mem_access_needs_branch_b(
    regions: &[MemRegionSpec],
    overrides: &[TrackedMemByte],
    cur_prs: &[PubMemRange],
    w: Width,
    mc: &MemAccessCert,
) -> bool {
    if cur_prs.is_empty() {
        return false;
    }
    let r_idx = mc.region_idx;
    let Some(reg) = regions.get(r_idx as usize) else {
        return false;
    };
    if !region_uses_overrides_exec(reg.kind)
        || reg.is_dma
        || matches!(reg.default_class, RegionDefault::PubUnknown)
    {
        return false;
    }
    if !cur_prs.iter().any(|pr| pr.region_idx == r_idx) {
        return false;
    }
    if overrides.iter().any(|ov| {
        ov.region_idx == r_idx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
    }) {
        return false;
    }
    if let Some(c_off) = mc.const_off {
        let all_pub_ov = (0..w.byte_len() as u32).all(|k| {
            matches!(
                lookup_override_abs_exec(overrides, overrides.len(), r_idx, c_off + k),
                AbsByte::Const(_) | AbsByte::PubExpr { .. }
            )
        });
        if all_pub_ov {
            return false;
        }
    }
    true
}

pub(super) fn build_pub_range_access_for_mc(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    cur_prs: &[PubMemRange],
    w_ld: Width,
    mc_ld: &MemAccessCert,
) -> Option<PubRangeAccessCert> {
    let r_idx = mc_ld.region_idx;
    let wb_u64 = w_ld.byte_len() as u64;
    let mut pr_arr = [PubMemRange {
        region_idx: 0,
        off_node: 0,
        len_node: 0,
    }; MAX_PUB_RANGES];
    let pr_len = cur_prs.len().min(MAX_PUB_RANGES);
    pr_arr[..pr_len].copy_from_slice(&cur_prs[..pr_len]);

    for (pri, &pr) in cur_prs.iter().enumerate() {
        if pr.region_idx != r_idx {
            continue;
        }
        let saved_nodes = dag.nodes.len();
        let saved_steps = ctx.steps.len();
        let prac = match mc_ld.const_off {
            Some(c_off) => {
                let c_off_u64 = c_off as u64;
                if let (Some(pr_off), Some(pr_len_v)) =
                    (dag.const_of(pr.off_node), dag.const_of(pr.len_node))
                {
                    if c_off_u64 >= pr_off
                        && (c_off_u64 - pr_off) <= u64::MAX - wb_u64
                        && (c_off_u64 - pr_off) + wb_u64 <= pr_len_v
                    {
                        PubRangeAccessCert {
                            pub_range_idx: pri as u8,
                            lo_ule_step: None,
                            access_end_node: 0,
                            access_end_no_ovf_step: None,
                            range_end_node: 0,
                            range_end_no_ovf_step: None,
                            hi_ule_step: None,
                        }
                    } else {
                        continue;
                    }
                } else {
                    if c_off_u64 > u64::MAX - wb_u64
                        || sym_node_eq(dag.nodes[pr.len_node as usize], SymNode::Const(0))
                    {
                        continue;
                    }
                    let lo_ule_step = if pr.off_node == mc_ld.off_node {
                        None
                    } else {
                        match ctx.prove_ule(dag, pr.off_node, mc_ld.off_node) {
                            Some(s) => Some(s),
                            None => {
                                ctx.rollback_to(dag, saved_steps, saved_nodes);
                                continue;
                            }
                        }
                    };
                    let access_end_node = dag.const_u64(c_off_u64 + wb_u64);
                    let range_end_node = dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        pr.off_node,
                        pr.len_node,
                        AbsFlagPub::Const(false),
                    );
                    let Some(range_end_no_ovf_step) =
                        ctx.prove_no_overflow_add(dag, pr.off_node, pr.len_node)
                    else {
                        ctx.rollback_to(dag, saved_steps, saved_nodes);
                        continue;
                    };
                    let hi_ule_step = if access_end_node == range_end_node {
                        None
                    } else if let Some(s) = ctx.prove_ule(dag, access_end_node, range_end_node) {
                        Some(s)
                    } else if sym_node_eq(dag.nodes[pr.off_node as usize], SymNode::Const(0)) {
                        let Some(eq_rl) = ctx.prove_eq(dag, range_end_node, pr.len_node) else {
                            ctx.rollback_to(dag, saved_steps, saved_nodes);
                            continue;
                        };
                        let Some(ule_len) = ctx.prove_ule(dag, access_end_node, pr.len_node) else {
                            ctx.rollback_to(dag, saved_steps, saved_nodes);
                            continue;
                        };
                        let Some(ule_end) = subst_ule(
                            dag,
                            ctx,
                            pr.len_node,
                            range_end_node,
                            ule_len,
                            eq_rl,
                            false,
                            access_end_node,
                        ) else {
                            ctx.rollback_to(dag, saved_steps, saved_nodes);
                            continue;
                        };
                        Some(ule_end)
                    } else {
                        ctx.rollback_to(dag, saved_steps, saved_nodes);
                        continue;
                    };
                    PubRangeAccessCert {
                        pub_range_idx: pri as u8,
                        lo_ule_step,
                        access_end_node,
                        access_end_no_ovf_step: None,
                        range_end_node,
                        range_end_no_ovf_step: Some(range_end_no_ovf_step),
                        hi_ule_step,
                    }
                }
            }
            None => {
                let wb_const_node = dag.const_u64(wb_u64);
                let Some((
                    lo_ule_step,
                    access_end_node,
                    access_end_no_ovf_step,
                    range_end_node,
                    range_end_no_ovf_step,
                    hi_ule_step,
                )) = prove_subrange_contained(
                    dag,
                    ctx,
                    mc_ld.off_node,
                    wb_const_node,
                    pr.off_node,
                    pr.len_node,
                )
                else {
                    ctx.rollback_to(dag, saved_steps, saved_nodes);
                    continue;
                };
                PubRangeAccessCert {
                    pub_range_idx: pri as u8,
                    lo_ule_step,
                    access_end_node,
                    access_end_no_ovf_step,
                    range_end_node,
                    range_end_no_ovf_step,
                    hi_ule_step,
                }
            }
        };

        if check_pub_range_access_exec(
            &dag.nodes,
            dag.num_vars,
            regions,
            rdata_base,
            rdata,
            &ctx.steps,
            &pr_arr,
            pr_len,
            w_ld,
            mc_ld,
            &prac,
        ) {
            return Some(prac);
        }
        ctx.rollback_to(dag, saved_steps, saved_nodes);
    }
    None
}

/// Try stepping `inst` via M3 Branch B (`PubRangeAccessCert`) if it loads from an active
/// `PubMemRange` in a non-public-default region.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_step_secrecy_branch_b(
    fn_name: &str,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    rdata_base: u64,
    rdata: &[u8],
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    block_fresh_vars: &mut Vec<FreshVarDecl>,
    num_entry_vars: u16,
    cur_var: &mut u16,
    core: &mut SymCoreState,
    ov_buf: &[TrackedMemByte],
    ov_len: usize,
    cur_prs: &[PubMemRange],
    inst: X86Inst,
    inst_len: usize,
) -> Option<(InstCertHint, PubRangeAccessCert)> {
    if cur_prs.is_empty()
        || is_ext_nonterm_inst(inst)
        || ov_len > uws_x86_ct::symbolic::step::MAX_OVERRIDES
    {
        return None;
    }
    // Check each active `PubMemRange` region `r_idx` by promoting `r_idx` temporarily to
    // `PubUnknown` (stripping `Secret` overrides on `r_idx`) so `build_inst_hint` builds `mc_ld`.
    let mut candidate_regions: Vec<u8> = Vec::new();
    for pr in cur_prs {
        if !candidate_regions.contains(&pr.region_idx) {
            candidate_regions.push(pr.region_idx);
        }
    }
    for r_idx in candidate_regions {
        if regions
            .get(r_idx as usize)
            .is_none_or(|r| !region_uses_overrides_exec(r.kind) || r.is_dma)
        {
            continue;
        }
        if ov_buf[..ov_len].iter().any(|ov| {
            ov.region_idx == r_idx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
        }) {
            continue;
        }
        let mut step_regions = regions.to_vec();
        step_regions[r_idx as usize].default_class = RegionDefault::PubUnknown;
        let mut step_ovs = alloc_override_buf();
        let mut step_ov_len = 0usize;
        for &ov in &ov_buf[..ov_len] {
            if ov.region_idx == r_idx {
                if matches!(
                    ov.val,
                    AbsByte::Param(_) | AbsByte::CallerXmm(_) | AbsByte::Secret
                ) {
                    continue;
                }
                if !matches!(
                    lookup_override_abs_exec(ov_buf, ov_len, r_idx, ov.off),
                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                ) {
                    continue;
                }
            }
            step_ovs[step_ov_len] = ov;
            step_ov_len += 1;
        }

        let saved_nodes = dag.nodes.len();
        let saved_steps = ctx.steps.len();
        let saved_fv_len = block_fresh_vars.len();
        let saved_cur_var = *cur_var;
        let saved_num_vars = dag.num_vars;
        let saved_core = *core;

        let mut scratch_assumps = Vec::new();
        let Ok(hint) = build_inst_hint_secrecy_branch_b(
            dag,
            ctx,
            block_fresh_vars,
            &mut scratch_assumps,
            &step_regions,
            &[],
            rdata_base,
            rdata,
            core,
            &step_ovs[..step_ov_len],
            inst,
            inst_len,
        ) else {
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        };
        if hint.st_promote.is_some() {
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        }
        let Some((w_ld, mc_ld)) = m3_pub_load_mem_cert(inst, &hint) else {
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        };
        if mc_ld.region_idx != r_idx
            || !mem_access_needs_branch_b(regions, &ov_buf[..ov_len], cur_prs, w_ld, &mc_ld)
        {
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        }
        let Some(prac) = build_pub_range_access_for_mc(
            dag, ctx, regions, rdata_base, rdata, cur_prs, w_ld, &mc_ld,
        ) else {
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        };
        let bctx = StepBlockCtx {
            num_entry_vars,
            fresh_vars: block_fresh_vars,
            region_invs,
        };
        let mut bound_load: Option<FreshLoadBind> = None;
        if !step_sym_inst(
            &dag.nodes,
            dag.num_vars,
            &step_regions,
            &ctx.steps,
            rdata_base,
            rdata,
            core,
            &mut step_ovs,
            &mut step_ov_len,
            bctx,
            cur_var,
            &mut bound_load,
            inst,
            inst_len as u64,
            &hint,
        ) {
            *core = saved_core;
            *cur_var = saved_cur_var;
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        }
        if bound_load.is_some_and(|flb| flb.inv_idx.is_some()) {
            *core = saved_core;
            *cur_var = saved_cur_var;
            dag.num_vars = saved_num_vars;
            ctx.rollback_to(dag, saved_steps, saved_nodes);
            block_fresh_vars.truncate(saved_fv_len);
            continue;
        }
        let _ = fn_name;
        return Some((hint, prac));
    }
    None
}

fn is_all_pub_mov_store(inst: X86Inst, regs: &[AbsByte; 128]) -> bool {
    match inst {
        X86Inst::Mov {
            width,
            has_rex,
            dst: RegOrMem::Mem(_),
            src_op,
        } => match src_op {
            Operand::Imm(_) => true,
            Operand::Reg(sr) if sr < 16 => {
                let aw = read_reg_local(regs, sr, width, has_rex);
                (0..width.byte_len())
                    .all(|k| matches!(aw.bytes[k], AbsByte::Const(_) | AbsByte::PubExpr { .. }))
            }
            _ => false,
        },
        _ => false,
    }
}

/// Filter `cur_prs` across a memory-writing Branch A instruction, emitting `PubRangeSurviveCert`
/// whenever disjointness of same-region symbolic ranges can be proved, and soundly dropping
/// any potentially-clobbered range otherwise.
pub(super) fn filter_pub_ranges_on_store(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    pre_regs: &[AbsByte; 128],
    inst: X86Inst,
    hint: &InstCertHint,
    cur_prs: &mut Vec<PubMemRange>,
) -> Vec<PubRangeSurviveCert> {
    if cur_prs.is_empty() {
        return Vec::new();
    }
    let Some((w_w, mc_dst)) = m3_inst_write_mem_cert(inst, hint) else {
        return Vec::new();
    };
    if is_all_pub_mov_store(inst, pre_regs) {
        return Vec::new();
    }
    let wb_u64 = w_w.byte_len() as u64;
    let w_ridx = mc_dst.region_idx;
    let mut survives = Vec::new();
    let mut kept = Vec::with_capacity(cur_prs.len());

    for (idx, &pr) in cur_prs.iter().enumerate() {
        if pr.region_idx != w_ridx {
            kept.push(pr);
            continue;
        }
        if let (Some(w_off_u32), Some(p_off), Some(p_len)) = (
            mc_dst.const_off,
            dag.const_of(pr.off_node),
            dag.const_of(pr.len_node),
        ) {
            let w_off = w_off_u32 as u64;
            if (w_off <= u64::MAX - wb_u64 && w_off + wb_u64 <= p_off)
                || (p_off <= u64::MAX - p_len && p_off + p_len <= w_off)
            {
                kept.push(pr);
                continue;
            }
        }
        let wb_const = dag.const_u64(wb_u64);
        let saved_nodes = dag.nodes.len();
        let saved_steps = ctx.steps.len();
        let w_end_node = dag.alu_val_cf(
            Width::W64,
            AluOp::Add,
            mc_dst.off_node,
            wb_const,
            AbsFlagPub::Const(false),
        );
        let write_before_proof = if let (Some(w_off), Some(pr_off)) =
            (dag.const_of(mc_dst.off_node), dag.const_of(pr.off_node))
        {
            if w_off <= u64::MAX - wb_u64 && w_off + wb_u64 <= pr_off {
                Some((None, None))
            } else {
                None
            }
        } else if let Some(w_end_no_ovf_step) =
            ctx.prove_no_overflow_add(dag, mc_dst.off_node, wb_const)
        {
            let old_len = ctx.steps.len();
            ctx.saturate_from(dag, old_len);
            if w_end_node == pr.off_node {
                Some((Some(w_end_no_ovf_step), None))
            } else if let Some(disj_ule_step) = ctx.prove_ule(dag, w_end_node, pr.off_node) {
                Some((Some(w_end_no_ovf_step), Some(disj_ule_step)))
            } else if sym_node_eq(dag.nodes[mc_dst.off_node as usize], SymNode::Const(0)) {
                ctx.prove_ule(dag, wb_const, pr.off_node)
                    .and_then(|ule_wb| {
                        let eq_w = ctx.prove_eq(dag, w_end_node, wb_const)?;
                        let ule_end = subst_ule(
                            dag,
                            ctx,
                            wb_const,
                            w_end_node,
                            ule_wb,
                            eq_w,
                            true,
                            pr.off_node,
                        )?;
                        Some((Some(w_end_no_ovf_step), Some(ule_end)))
                    })
            } else {
                None
            }
        } else {
            None
        };
        if let Some((w_end_no_ovf_step, disj_ule_step)) = write_before_proof {
            survives.push(PubRangeSurviveCert {
                pub_range_idx: idx as u8,
                write_before_range: true,
                w_end_node,
                w_end_no_ovf_step,
                pr_end_node: 0,
                pr_end_no_ovf_step: None,
                disj_ule_step,
            });
            kept.push(pr);
            continue;
        }
        ctx.rollback_to(dag, saved_steps, saved_nodes);

        if let Some((pr_end_node, pr_end_no_ovf_step, disj_ule_step)) =
            prove_sum_no_overflow_and_ule(dag, ctx, pr.off_node, pr.len_node, mc_dst.off_node)
        {
            survives.push(PubRangeSurviveCert {
                pub_range_idx: idx as u8,
                write_before_range: false,
                w_end_node: 0,
                w_end_no_ovf_step: None,
                pr_end_node,
                pr_end_no_ovf_step,
                disj_ule_step,
            });
            kept.push(pr);
            continue;
        }
        ctx.rollback_to(dag, saved_steps, saved_nodes);
    }

    *cur_prs = kept;
    survives
}

pub(super) fn node_vars_within(dag: &SymDag, node: u16, limit: u16) -> bool {
    max_node_var_bound(dag, node) <= limit
}

pub(super) fn max_node_var_bound(dag: &SymDag, node: u16) -> u16 {
    let mut stack = vec![node];
    let mut seen = vec![false; dag.nodes.len()];
    let mut max_b = 0u16;
    while let Some(id) = stack.pop() {
        let idx = id as usize;
        if idx >= seen.len() || seen[idx] {
            continue;
        }
        seen[idx] = true;
        match dag.nodes[idx] {
            SymNode::Const(_) => {}
            SymNode::Var(v) => {
                max_b = max_b.max(v.saturating_add(1));
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::UnaryFlag { a, .. }
            | SymNode::LoadPub { addr: a, .. } => stack.push(a),
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                stack.push(a);
                stack.push(b);
                if let AbsFlagPub::Sym(n) = cf_in {
                    stack.push(n);
                }
            }
            SymNode::MulLo { a, b, .. }
            | SymNode::MulHi { a, b, .. }
            | SymNode::MulOvf { a, b, .. }
            | SymNode::ShiftVal { a, cnt: b, .. }
            | SymNode::ShiftFlag { a, cnt: b, .. }
            | SymNode::BitSetVal { a, bit_off: b, .. }
            | SymNode::BtCf { a, bit_off: b, .. } => {
                stack.push(a);
                stack.push(b);
            }
            SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                stack.push(lo);
                stack.push(hi);
                stack.push(div);
            }
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                stack.push(dst);
                stack.push(src);
                stack.push(cnt);
            }
            SymNode::Ite { cond, t_val, f_val } => {
                if let AbsFlagPub::Sym(n) = cond {
                    stack.push(n);
                }
                stack.push(t_val);
                stack.push(f_val);
            }
            SymNode::SetccVal { cond } => {
                if let AbsFlagPub::Sym(n) = cond {
                    stack.push(n);
                }
            }
            SymNode::AddrVal { base, index, .. } => {
                if let Some(a) = base {
                    stack.push(a);
                }
                if let Some(b) = index {
                    stack.push(b);
                }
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
            } => {
                for b in [b0, b1, b2, b3, b4, b5, b6, b7] {
                    if let AbsBytePub::SymByte { node: bn, .. } = b {
                        stack.push(bn);
                    }
                }
            }
            SymNode::CondCode {
                cf, pf, zf, sf, of, ..
            } => {
                for f in [cf, pf, zf, sf, of] {
                    if let uws_x86_ct::symbolic::domain::AbsFlag::Sym(n) = f {
                        stack.push(n);
                    }
                }
            }
        }
    }
    max_b
}

/// Core B1 helper: synthesize `PubRangeWriteCert` for a 100%-public store into `write_mc`
/// on a `RegionDefault::Secret` region, updating `cur_prs` in place (`Create`/`Extend`/`Prepend`).
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_pub_range_write_for_mc(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    pre_ovs: &[TrackedMemByte],
    pre_cur_var: u16,
    w_w: Width,
    write_mc: &MemAccessCert,
    cur_prs: &mut Vec<PubMemRange>,
    allow_full_slots: bool,
) -> Option<PubRangeWriteCert> {
    let ridx = write_mc.region_idx;
    let reg = *regions.get(ridx as usize)?;
    if !region_uses_overrides_exec(reg.kind)
        || reg.is_dma
        || !matches!(reg.default_class, RegionDefault::Secret)
    {
        return None;
    }
    if pre_ovs.iter().any(|ov| {
        ov.region_idx == ridx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
    }) {
        return None;
    }

    let wb_u64 = w_w.byte_len() as u64;
    let saved_n = dag.nodes.len();
    let saved_s = ctx.steps.len();

    let write_off_node = if let Some(c_off) = write_mc.const_off {
        dag.const_u64(c_off as u64)
    } else {
        write_mc.off_node
    };
    let write_len_node = dag.const_u64(wb_u64);

    // If an active `PubMemRange` on `ridx` already covers `[write_off, write_off + wb)`,
    // no update is needed (avoids churning `cur_prs`).
    for &pr in cur_prs.iter() {
        if pr.region_idx != ridx {
            continue;
        }
        let sn = dag.nodes.len();
        let ss = ctx.steps.len();
        if prove_subrange_contained(
            dag,
            ctx,
            write_off_node,
            write_len_node,
            pr.off_node,
            pr.len_node,
        )
        .is_some()
        {
            return None;
        }
        ctx.rollback_to(dag, ss, sn);
    }

    // 1. Try `Extend` on an existing range `[pr.off, pr.off + pr.len)` on `ridx`.
    for (ti, &pr) in cur_prs.iter().enumerate() {
        if pr.region_idx != ridx {
            continue;
        }
        if max_node_var_bound(dag, pr.off_node) > pre_cur_var {
            continue;
        }
        let tn = dag.nodes.len();
        let ts = ctx.steps.len();
        let write_end_node = dag.alu_val_cf(
            Width::W64,
            AluOp::Add,
            write_off_node,
            write_len_node,
            AbsFlagPub::Const(false),
        );
        let old_end_node = dag.alu_val_cf(
            Width::W64,
            AluOp::Add,
            pr.off_node,
            pr.len_node,
            AbsFlagPub::Const(false),
        );
        let novf_pair = (
            ctx.prove_no_overflow_add(dag, write_off_node, write_len_node),
            ctx.prove_no_overflow_add(dag, pr.off_node, pr.len_node),
        );
        if let (Some(write_end_no_ovf), Some(old_end_no_ovf)) = novf_pair {
            if let (Some(o_off), Some(o_len), Some(w_off)) = (
                dag.const_of(pr.off_node),
                dag.const_of(pr.len_node),
                dag.const_of(write_off_node),
            ) {
                if let (Some(o_end), Some(w_end)) =
                    (o_off.checked_add(o_len), w_off.checked_add(wb_u64))
                {
                    if o_off <= w_off && w_off <= o_end && w_end >= o_end {
                        let new_len_node = dag.const_u64(w_end - o_off);
                        let new_end_node = dag.alu_val_cf(
                            Width::W64,
                            AluOp::Add,
                            pr.off_node,
                            new_len_node,
                            AbsFlagPub::Const(false),
                        );
                        if let Some(new_end_no_ovf) =
                            ctx.prove_no_overflow_add(dag, pr.off_node, new_len_node)
                        {
                            let lo_ule_step = ctx.prove_ule(dag, pr.off_node, write_off_node);
                            let mid_ule_step = ctx.prove_ule(dag, write_off_node, old_end_node);
                            let hi_ule_step = ctx.prove_ule(dag, new_end_node, write_end_node);
                            if (pr.off_node == write_off_node || lo_ule_step.is_some())
                                && (write_off_node == old_end_node || mid_ule_step.is_some())
                                && (new_end_node == write_end_node || hi_ule_step.is_some())
                            {
                                cur_prs[ti] = PubMemRange {
                                    region_idx: ridx,
                                    off_node: pr.off_node,
                                    len_node: new_len_node,
                                };
                                return Some(PubRangeWriteCert {
                                    mode: PubRangeWriteMode::Extend,
                                    target_range_idx: ti as u8,
                                    new_off_node: pr.off_node,
                                    new_len_node,
                                    write_off_node,
                                    write_len_node,
                                    write_end_node,
                                    write_end_no_ovf_step: Some(write_end_no_ovf),
                                    old_end_node,
                                    old_end_no_ovf_step: Some(old_end_no_ovf),
                                    new_end_node,
                                    new_end_no_ovf_step: Some(new_end_no_ovf),
                                    lo_ule_step,
                                    mid_ule_step,
                                    hi_ule_step,
                                });
                            }
                        }
                    }
                }
            } else {
                // Symbolic `Extend` (e.g. `write_off == old_end` or `old_len == Const(0) && write_off == old_off`):
                let lo_ok = pr.off_node == write_off_node;
                let lo_ule_step = if lo_ok {
                    None
                } else {
                    ctx.prove_ule(dag, pr.off_node, write_off_node)
                };
                if lo_ok || lo_ule_step.is_some() {
                    let mid_ok = write_off_node == old_end_node;
                    let mid_ule_step = if mid_ok {
                        None
                    } else {
                        ctx.prove_ule(dag, write_off_node, old_end_node)
                    };
                    if mid_ok || mid_ule_step.is_some() {
                        let adjacent = ctx.prove_eq(dag, write_off_node, old_end_node).is_some();
                        let zero_old =
                            sym_node_eq(dag.nodes[pr.len_node as usize], SymNode::Const(0));
                        let new_len_cand = if zero_old && write_off_node == pr.off_node {
                            Some(write_len_node)
                        } else if adjacent {
                            Some(dag.alu_val_cf(
                                Width::W64,
                                AluOp::Add,
                                pr.len_node,
                                write_len_node,
                                AbsFlagPub::Const(false),
                            ))
                        } else {
                            None
                        };
                        if let Some(new_len_node) = new_len_cand {
                            let vb_ok = max_node_var_bound(dag, new_len_node) <= pre_cur_var;
                            if vb_ok {
                                let new_end_node = dag.alu_val_cf(
                                    Width::W64,
                                    AluOp::Add,
                                    pr.off_node,
                                    new_len_node,
                                    AbsFlagPub::Const(false),
                                );
                                if let Some(new_end_no_ovf) =
                                    ctx.prove_no_overflow_add(dag, pr.off_node, new_len_node)
                                {
                                    let old_s = ctx.steps.len();
                                    ctx.saturate_from(dag, old_s);
                                    let hi_ok = new_end_node == write_end_node;
                                    let hi_ule_step = if hi_ok {
                                        None
                                    } else {
                                        ctx.prove_ule(dag, new_end_node, write_end_node)
                                    };
                                    if hi_ok || hi_ule_step.is_some() {
                                        cur_prs[ti] = PubMemRange {
                                            region_idx: ridx,
                                            off_node: pr.off_node,
                                            len_node: new_len_node,
                                        };
                                        return Some(PubRangeWriteCert {
                                            mode: PubRangeWriteMode::Extend,
                                            target_range_idx: ti as u8,
                                            new_off_node: pr.off_node,
                                            new_len_node,
                                            write_off_node,
                                            write_len_node,
                                            write_end_node,
                                            write_end_no_ovf_step: Some(write_end_no_ovf),
                                            old_end_node,
                                            old_end_no_ovf_step: Some(old_end_no_ovf),
                                            new_end_node,
                                            new_end_no_ovf_step: Some(new_end_no_ovf),
                                            lo_ule_step,
                                            mid_ule_step,
                                            hi_ule_step,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        ctx.rollback_to(dag, ts, tn);
    }

    // 2. Try `Prepend` (constant offsets where `[w_off, w_off + wb)` overlaps/adjoins `pr.off` on the left).
    let skip_stack_adj = matches!(reg.kind, RegionKind::StackFrame)
        && !allow_full_slots
        && write_mc.const_off.is_some();
    if let Some(w_off) = dag.const_of(write_off_node) {
        if let Some(w_end) = w_off.checked_add(wb_u64) {
            for (ti, &pr) in cur_prs.iter().enumerate() {
                if pr.region_idx != ridx {
                    continue;
                }
                let (Some(o_off), Some(o_len)) =
                    (dag.const_of(pr.off_node), dag.const_of(pr.len_node))
                else {
                    continue;
                };
                let Some(o_end) = o_off.checked_add(o_len) else {
                    continue;
                };
                if skip_stack_adj && o_off == w_end {
                    continue;
                }
                if w_off < o_off && o_off <= w_end && o_end >= w_end {
                    let tn = dag.nodes.len();
                    let ts = ctx.steps.len();
                    let new_len_node = dag.const_u64(o_end - w_off);
                    let write_end_node = dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        write_off_node,
                        write_len_node,
                        AbsFlagPub::Const(false),
                    );
                    let old_end_node = dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        pr.off_node,
                        pr.len_node,
                        AbsFlagPub::Const(false),
                    );
                    let new_end_node = dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        write_off_node,
                        new_len_node,
                        AbsFlagPub::Const(false),
                    );
                    if let (Some(w_no), Some(n_no), Some(o_no)) = (
                        ctx.prove_no_overflow_add(dag, write_off_node, write_len_node),
                        ctx.prove_no_overflow_add(dag, write_off_node, new_len_node),
                        ctx.prove_no_overflow_add(dag, pr.off_node, pr.len_node),
                    ) {
                        let mid_ule_step = ctx.prove_ule(dag, pr.off_node, write_end_node);
                        let hi_ule_step = ctx.prove_ule(dag, new_end_node, old_end_node);
                        if (pr.off_node == write_end_node || mid_ule_step.is_some())
                            && (new_end_node == old_end_node || hi_ule_step.is_some())
                        {
                            cur_prs[ti] = PubMemRange {
                                region_idx: ridx,
                                off_node: write_off_node,
                                len_node: new_len_node,
                            };
                            return Some(PubRangeWriteCert {
                                mode: PubRangeWriteMode::Prepend,
                                target_range_idx: ti as u8,
                                new_off_node: write_off_node,
                                new_len_node,
                                write_off_node,
                                write_len_node,
                                write_end_node,
                                write_end_no_ovf_step: Some(w_no),
                                old_end_node,
                                old_end_no_ovf_step: Some(o_no),
                                new_end_node,
                                new_end_no_ovf_step: Some(n_no),
                                lo_ule_step: None,
                                mid_ule_step,
                                hi_ule_step,
                            });
                        }
                    }
                    ctx.rollback_to(dag, ts, tn);
                }
            }
        }
    }

    // 3. `Create` new range `[write_off_node, wb)` only for dynamic-offset writes (or `Rep` fills).
    // Constant-offset scalar stack spills already live in `TrackedMemByte` overrides; creating
    // `PubMemRange`s for them disables `try_skip_if_prejoin` in crypto loops.
    if !allow_full_slots && write_mc.const_off.is_some() {
        ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    }
    if cur_prs.len() >= MAX_PUB_RANGES
        || max_node_var_bound(dag, write_off_node) > pre_cur_var
        || max_node_var_bound(dag, write_len_node) > pre_cur_var
    {
        ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    }
    let write_end_node = dag.alu_val_cf(
        Width::W64,
        AluOp::Add,
        write_off_node,
        write_len_node,
        AbsFlagPub::Const(false),
    );
    let Some(write_end_no_ovf) = ctx.prove_no_overflow_add(dag, write_off_node, write_len_node)
    else {
        ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    };
    cur_prs.push(PubMemRange {
        region_idx: ridx,
        off_node: write_off_node,
        len_node: write_len_node,
    });
    Some(PubRangeWriteCert {
        mode: PubRangeWriteMode::Create,
        target_range_idx: 0,
        new_off_node: write_off_node,
        new_len_node: write_len_node,
        write_off_node,
        write_len_node,
        write_end_node,
        write_end_no_ovf_step: Some(write_end_no_ovf),
        old_end_node: 0,
        old_end_no_ovf_step: None,
        new_end_node: write_end_node,
        new_end_no_ovf_step: Some(write_end_no_ovf),
        lo_ule_step: None,
        mid_ule_step: None,
        hi_ule_step: None,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_step_pub_mov_write(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    pre_regs: &[AbsByte; 128],
    pre_ovs: &[TrackedMemByte],
    pre_cur_var: u16,
    inst: X86Inst,
    hint: &InstCertHint,
    cur_prs: &mut Vec<PubMemRange>,
) -> Option<PubRangeWriteCert> {
    if !is_all_pub_mov_store(inst, pre_regs) {
        return None;
    }
    let (w_w, mc_dst) = m3_inst_write_mem_cert(inst, hint)?;
    try_synthesize_pub_range_write_for_mc(
        dag,
        ctx,
        regions,
        pre_ovs,
        pre_cur_var,
        w_w,
        &mc_dst,
        cur_prs,
        false,
    )
}

/// Build `Vec<M3EdgeRangeMap>` proving each `dpr` in `dst_prs` is contained in some `spr` in `src_prs`.
pub fn build_secrecy_edge_range_maps(
    src_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    node_map: &[u16],
    src_prs: &[PubMemRange],
    dst_prs: &[PubMemRange],
) -> Result<Vec<M3EdgeRangeMap>, String> {
    let mut maps = Vec::with_capacity(dst_prs.len());
    for (di, dpr) in dst_prs.iter().enumerate() {
        let m_off = node_map[dpr.off_node as usize];
        let m_len = node_map[dpr.len_node as usize];
        if sym_node_eq(src_dag.nodes[m_len as usize], SymNode::Const(0)) {
            maps.push(M3EdgeRangeMap {
                src_idx: u8::MAX,
                lo_ule_step: None,
                dst_end_node: 0,
                dst_end_no_ovf_step: None,
                src_end_node: 0,
                src_end_no_ovf_step: None,
                hi_ule_step: None,
            });
            continue;
        }
        {
            let saved_n = src_dag.nodes.len();
            let saved_s = edge_ctx.steps.len();
            let c0 = src_dag.const_u64(0);
            let z_step = edge_ctx
                .prove_eq(src_dag, m_len, c0)
                .or_else(|| edge_ctx.prove_ule_depth(src_dag, m_len, c0, 2));
            if let Some(st) = z_step {
                maps.push(M3EdgeRangeMap {
                    src_idx: u8::MAX,
                    lo_ule_step: Some(st),
                    dst_end_node: 0,
                    dst_end_no_ovf_step: None,
                    src_end_node: 0,
                    src_end_no_ovf_step: None,
                    hi_ule_step: None,
                });
                continue;
            }
            edge_ctx.rollback_to(src_dag, saved_s, saved_n);
        }
        let mut found = None;
        for (si, spr) in src_prs.iter().enumerate() {
            if spr.region_idx != dpr.region_idx {
                continue;
            }
            let saved_n = src_dag.nodes.len();
            let saved_s = edge_ctx.steps.len();
            if let Some((
                lo_ule_step,
                dst_end_node,
                dst_end_no_ovf_step,
                src_end_node,
                src_end_no_ovf_step,
                hi_ule_step,
            )) = prove_subrange_contained(
                src_dag,
                edge_ctx,
                m_off,
                m_len,
                spr.off_node,
                spr.len_node,
            ) {
                found = Some(M3EdgeRangeMap {
                    src_idx: si as u8,
                    lo_ule_step,
                    dst_end_node,
                    dst_end_no_ovf_step,
                    src_end_node,
                    src_end_no_ovf_step,
                    hi_ule_step,
                });
                break;
            }
            edge_ctx.rollback_to(src_dag, saved_s, saved_n);
        }
        let m = found.ok_or_else(|| {
            fn fmt_node_shallow(nodes: &[SymNode], id: u16, depth: u8) -> String {
                let Some(&n) = nodes.get(id as usize) else {
                    return format!("?{id}");
                };
                if depth == 0 {
                    return format!("#{id}");
                }
                match n {
                    SymNode::Const(c) => format!("{c:#x}"),
                    SymNode::Var(v) => format!("v{v}"),
                    SymNode::AluVal { bin_op, a, b, .. } => format!(
                        "({bin_op:?} {} {})",
                        fmt_node_shallow(nodes, a, depth - 1),
                        fmt_node_shallow(nodes, b, depth - 1),
                    ),
                    SymNode::AddrVal { base, index, scale, disp, mask } => format!(
                        "(Addr base={:?} idx={:?}*{} disp={disp} mask={mask:#x})",
                        base.map(|b| fmt_node_shallow(nodes, b, depth - 1)),
                        index.map(|i| fmt_node_shallow(nodes, i, depth - 1)),
                        scale,
                    ),
                    SymNode::MulLo { a, b, .. } => format!(
                        "(MulLo {} {})",
                        fmt_node_shallow(nodes, a, depth - 1),
                        fmt_node_shallow(nodes, b, depth - 1),
                    ),
                    SymNode::UnaryVal { a, .. } => format!(
                        "(Unary {})",
                        fmt_node_shallow(nodes, a, depth - 1),
                    ),
                    SymNode::Ite { t_val, f_val, .. } => format!(
                        "(Ite {} {})",
                        fmt_node_shallow(nodes, t_val, depth - 1),
                        fmt_node_shallow(nodes, f_val, depth - 1),
                    ),
                    other => format!("{other:?}"),
                }
            }
            let active_desc: Vec<String> = src_prs
                .iter()
                .map(|spr| {
                    format!(
                        "(r={}, off={} [{}], len={} [{}])",
                        spr.region_idx,
                        spr.off_node,
                        fmt_node_shallow(&src_dag.nodes, spr.off_node, 4),
                        spr.len_node,
                        fmt_node_shallow(&src_dag.nodes, spr.len_node, 4),
                    )
                })
                .collect();
            format!(
                "M3 edge range[{di}] (region={}, off={m_off} [{}], len={m_len} [{}]) not contained in source pub_ranges ({} active: [{}])",
                dpr.region_idx,
                fmt_node_shallow(&src_dag.nodes, m_off, 4),
                fmt_node_shallow(&src_dag.nodes, m_len, 4),
                src_prs.len(),
                active_desc.join(", "),
            )
        })?;
        maps.push(m);
    }
    Ok(maps)
}

/// Filter `src_prs` against `dst_prs`, returning `(maps, keep_mask)` for join / widening.
pub(super) fn filter_join_pub_ranges(
    src_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    node_map: &[u16],
    src_prs: &[PubMemRange],
    dst_prs: &[PubMemRange],
) -> (Vec<M3EdgeRangeMap>, Vec<bool>) {
    let mut maps = Vec::new();
    let mut keep = Vec::with_capacity(dst_prs.len());
    for dpr in dst_prs {
        let m_off = node_map[dpr.off_node as usize];
        let m_len = node_map[dpr.len_node as usize];
        if sym_node_eq(src_dag.nodes[m_len as usize], SymNode::Const(0)) {
            maps.push(M3EdgeRangeMap {
                src_idx: u8::MAX,
                lo_ule_step: None,
                dst_end_node: 0,
                dst_end_no_ovf_step: None,
                src_end_node: 0,
                src_end_no_ovf_step: None,
                hi_ule_step: None,
            });
            keep.push(true);
            continue;
        }
        {
            let saved_n = src_dag.nodes.len();
            let saved_s = edge_ctx.steps.len();
            let c0 = src_dag.const_u64(0);
            let z_step = edge_ctx
                .prove_eq(src_dag, m_len, c0)
                .or_else(|| edge_ctx.prove_ule_depth(src_dag, m_len, c0, 2));
            if let Some(st) = z_step {
                maps.push(M3EdgeRangeMap {
                    src_idx: u8::MAX,
                    lo_ule_step: Some(st),
                    dst_end_node: 0,
                    dst_end_no_ovf_step: None,
                    src_end_node: 0,
                    src_end_no_ovf_step: None,
                    hi_ule_step: None,
                });
                keep.push(true);
                continue;
            }
            edge_ctx.rollback_to(src_dag, saved_s, saved_n);
        }
        let mut matched = None;
        for (si, spr) in src_prs.iter().enumerate() {
            if spr.region_idx != dpr.region_idx {
                continue;
            }
            let saved_n = src_dag.nodes.len();
            let saved_s = edge_ctx.steps.len();
            if let Some((
                lo_ule_step,
                dst_end_node,
                dst_end_no_ovf_step,
                src_end_node,
                src_end_no_ovf_step,
                hi_ule_step,
            )) = prove_subrange_contained(
                src_dag,
                edge_ctx,
                m_off,
                m_len,
                spr.off_node,
                spr.len_node,
            ) {
                matched = Some(M3EdgeRangeMap {
                    src_idx: si as u8,
                    lo_ule_step,
                    dst_end_node,
                    dst_end_no_ovf_step,
                    src_end_node,
                    src_end_no_ovf_step,
                    hi_ule_step,
                });
                break;
            }
            edge_ctx.rollback_to(src_dag, saved_s, saved_n);
        }
        if let Some(m) = matched {
            maps.push(m);
            keep.push(true);
        } else {
            keep.push(false);
        }
    }
    (maps, keep)
}

fn make_add_no_ovf_step(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    a: u16,
    b: u16,
) -> Option<(u16, Option<u16>)> {
    if sym_node_eq(dag.nodes[b as usize], SymNode::Const(0)) {
        return Some((a, None));
    }
    if let (SymNode::Const(ca), SymNode::Const(cb)) = (dag.nodes[a as usize], dag.nodes[b as usize])
    {
        let sum = ca.checked_add(cb)?;
        return Some((dag.const_u64(sum), None));
    }
    let sum_n = dag.alu_val_cf(Width::W64, AluOp::Add, a, b, AbsFlagPub::Const(false));
    if !matches!(
        dag.nodes[sum_n as usize],
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            cf_in: AbsFlagPub::Const(false),
            ..
        }
    ) {
        return None;
    }
    let nos = ctx.prove_no_overflow_add(dag, a, b)?;
    Some((sum_n, Some(nos)))
}

pub(super) fn make_ule_step(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    lo: u16,
    hi: u16,
) -> Option<Option<u16>> {
    if lo == hi {
        return Some(None);
    }
    if let (SymNode::Const(c_lo), SymNode::Const(c_hi)) =
        (dag.nodes[lo as usize], dag.nodes[hi as usize])
    {
        return (c_lo <= c_hi).then_some(None);
    }
    ctx.prove_ule(dag, lo, hi).map(Some)
}

#[allow(clippy::too_many_arguments)]
fn try_synthesize_b4b_promote_ovs_impl(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    want_off_opt: Option<u64>,
    want_len_opt: Option<u64>,
    adjacent_only: bool,
    symbolic_adjacent_only: bool,
    written_filter: Option<(
        &std::collections::HashSet<(u8, u32)>,
        bool,
        &[TrackedMemByte],
    )>,
    clip_window: Option<(u64, u64)>,
) -> bool {
    if cur_prs.len() >= MAX_PUB_RANGES {
        return false;
    }
    if adjacent_only
        && !cur_prs.iter().any(|p| {
            p.region_idx == ridx
                && (!symbolic_adjacent_only
                    || dag.eval_ground_u64(p.off_node).is_none()
                    || dag.eval_ground_u64(p.len_node).is_none())
        })
    {
        return false;
    }
    let Some(&reg) = regions.get(ridx as usize) else {
        return false;
    };
    if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
        return false;
    }
    if ovs.iter().any(|ov| {
        ov.region_idx == ridx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
    }) {
        return false;
    }
    let mut byte_map = std::collections::BTreeMap::<u32, bool>::new();
    for ov in ovs {
        if ov.region_idx == ridx {
            let mut is_pub = matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. });
            if is_pub {
                if let Some((written_offs, written_sym, entry_ovs)) = written_filter {
                    let explicitly_written = written_offs.contains(&(ridx, ov.off))
                        || (written_sym
                            && !entry_ovs
                                .iter()
                                .any(|eov| eov.region_idx == ridx && eov.off == ov.off));
                    if !explicitly_written {
                        is_pub = false;
                    }
                }
            }
            byte_map.insert(ov.off, is_pub);
        }
    }
    if byte_map.is_empty() {
        return false;
    }

    let mut runs: Vec<(u64, u64)> = Vec::new();
    let mut cur_run: Option<(u64, u64)> = None;
    for (off, is_pub) in byte_map {
        let off64 = off as u64;
        if is_pub {
            match cur_run {
                Some((lo, hi)) if off64 == hi => cur_run = Some((lo, off64 + 1)),
                Some((lo, hi)) => {
                    runs.push((lo, hi));
                    cur_run = Some((off64, off64 + 1));
                }
                None => cur_run = Some((off64, off64 + 1)),
            }
        } else if let Some((lo, hi)) = cur_run.take() {
            runs.push((lo, hi));
        }
    }
    if let Some((lo, hi)) = cur_run {
        runs.push((lo, hi));
    }

    let had_existing_pr = cur_prs.iter().any(|p| p.region_idx == ridx);
    let mut promoted_any = false;
    for (mut run_lo, mut run_hi) in runs {
        if cur_prs.len() >= MAX_PUB_RANGES {
            break;
        }
        if let Some((wo, wh)) = clip_window {
            run_lo = run_lo.max(wo);
            run_hi = run_hi.min(wh);
        }
        if run_hi <= run_lo || run_hi > (u32::MAX as u64) {
            continue;
        }
        let const_len = run_hi - run_lo;
        if written_filter.is_some() && !had_existing_pr && run_lo > 0 && const_len < 2 {
            continue;
        }
        if (const_len as usize) > ovs.len() {
            continue;
        }
        if let Some(wo) = want_off_opt {
            if let Some(wl) = want_len_opt {
                if wl == 0 || run_lo >= wo.saturating_add(wl) || run_hi <= wo {
                    continue;
                }
            } else if run_hi <= wo {
                continue;
            }
        }
        if adjacent_only {
            let is_adjacent = cur_prs.iter().any(|pr| {
                if pr.region_idx != ridx {
                    return false;
                }
                if symbolic_adjacent_only
                    && dag.eval_ground_u64(pr.off_node).is_some()
                    && dag.eval_ground_u64(pr.len_node).is_some()
                {
                    return false;
                }
                let Some(pr_off) = dag.eval_ground_u64(pr.off_node) else {
                    return false;
                };
                if run_hi == pr_off {
                    return true;
                }
                if let Some(pr_len) = dag.eval_ground_u64(pr.len_node) {
                    return run_lo <= pr_off.saturating_add(pr_len) && run_hi >= pr_off;
                }
                false
            });
            if !is_adjacent {
                continue;
            }
        }

        // Skip runs already covered by an active `PubMemRange` on `ridx`.
        let mut already_covered = false;
        let cov_n = dag.nodes.len();
        let cov_s = ctx.steps.len();
        let test_off = dag.const_u64(run_lo);
        let test_len = dag.const_u64(const_len);
        for &pr in cur_prs.iter() {
            if pr.region_idx != ridx {
                continue;
            }
            let sn = dag.nodes.len();
            let ss = ctx.steps.len();
            if prove_subrange_contained(dag, ctx, test_off, test_len, pr.off_node, pr.len_node)
                .is_some()
            {
                already_covered = true;
                ctx.rollback_to(dag, cov_s, cov_n);
                break;
            }
            ctx.rollback_to(dag, ss, sn);
        }
        if !already_covered {
            ctx.rollback_to(dag, cov_s, cov_n);
        } else {
            continue;
        }

        let saved_n = dag.nodes.len();
        let saved_s = ctx.steps.len();
        let new_off_node = dag.const_u64(run_lo);
        let new_len_node = dag.const_u64(const_len);
        let const_end_node = dag.const_u64(run_hi);
        let Some(region_end_bound_step) = make_ule_step(dag, ctx, const_end_node, reg.len_node)
        else {
            ctx.rollback_to(dag, saved_s, saved_n);
            continue;
        };
        ops_out.push(PubRangeOp::PromoteOvs {
            region_idx: ridx,
            const_off: run_lo,
            const_len,
            new_off_node,
            new_len_node,
            const_end_node,
            region_end_bound_step,
        });
        cur_prs.push(PubMemRange {
            region_idx: ridx,
            off_node: new_off_node,
            len_node: new_len_node,
        });
        promoted_any = true;
    }
    promoted_any
}

/// Rule B4b synthesis: promote contiguous public `TrackedMemByte` overrides on `ridx`
/// strictly starting at `start_off` (at least `min_len` bytes) into a `PubMemRange`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_b4b_promote_from_off(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    start_off: u64,
    min_len: u64,
) -> bool {
    if cur_prs.len() >= MAX_PUB_RANGES || start_off > (u32::MAX as u64) || min_len == 0 {
        return false;
    }
    let Some(&reg) = regions.get(ridx as usize) else {
        return false;
    };
    if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
        return false;
    }
    if ovs.iter().any(|ov| {
        ov.region_idx == ridx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
    }) {
        return false;
    }
    let mut byte_map = std::collections::BTreeMap::<u32, bool>::new();
    for ov in ovs {
        if ov.region_idx == ridx && (ov.off as u64) >= start_off {
            byte_map.insert(
                ov.off,
                matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. }),
            );
        }
    }
    let mut const_len = 0u64;
    while let Some(off_u32) = start_off
        .checked_add(const_len)
        .and_then(|v| u32::try_from(v).ok())
    {
        if !byte_map.get(&off_u32).copied().unwrap_or(false) {
            break;
        }
        const_len += 1;
        if (const_len as usize) >= ovs.len() {
            break;
        }
    }
    let Some(run_hi) = start_off.checked_add(const_len) else {
        return false;
    };
    if const_len < min_len || (const_len as usize) > ovs.len() || run_hi > (u32::MAX as u64) {
        return false;
    }

    let cov_n = dag.nodes.len();
    let cov_s = ctx.steps.len();
    let test_off = dag.const_u64(start_off);
    let test_len = dag.const_u64(const_len);
    for &pr in cur_prs.iter() {
        if pr.region_idx != ridx {
            continue;
        }
        let sn = dag.nodes.len();
        let ss = ctx.steps.len();
        if prove_subrange_contained(dag, ctx, test_off, test_len, pr.off_node, pr.len_node)
            .is_some()
        {
            ctx.rollback_to(dag, cov_s, cov_n);
            return false;
        }
        ctx.rollback_to(dag, ss, sn);
    }
    ctx.rollback_to(dag, cov_s, cov_n);

    let saved_n = dag.nodes.len();
    let saved_s = ctx.steps.len();
    let new_off_node = dag.const_u64(start_off);
    let new_len_node = dag.const_u64(const_len);
    let const_end_node = dag.const_u64(run_hi);
    let Some(region_end_bound_step) = make_ule_step(dag, ctx, const_end_node, reg.len_node) else {
        ctx.rollback_to(dag, saved_s, saved_n);
        return false;
    };
    ops_out.push(PubRangeOp::PromoteOvs {
        region_idx: ridx,
        const_off: start_off,
        const_len,
        new_off_node,
        new_len_node,
        const_end_node,
        region_end_bound_step,
    });
    cur_prs.push(PubMemRange {
        region_idx: ridx,
        off_node: new_off_node,
        len_node: new_len_node,
    });
    true
}

/// Rule B4b synthesis: promote contiguous public `TrackedMemByte` overrides on `ridx`
/// into `PubMemRange`s via `PubRangeOp::PromoteOvs`.
#[allow(clippy::too_many_arguments)]
pub fn try_synthesize_b4b_promote_ovs(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    want_off_opt: Option<u64>,
    want_len_opt: Option<u64>,
) -> bool {
    try_synthesize_b4b_promote_ovs_impl(
        dag,
        ctx,
        regions,
        ovs,
        cur_prs,
        ops_out,
        ridx,
        want_off_opt,
        want_len_opt,
        false,
        false,
        None,
        None,
    )
}

/// Rule B4b synthesis for written overrides (e.g. at `Ret`): promotes contiguous public runs on
/// `ridx` restricted to bytes explicitly written by the current function.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_b4b_promote_written_ovs(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    written_offs: &std::collections::HashSet<(u8, u32)>,
    written_sym: bool,
    entry_ovs: &[TrackedMemByte],
) -> bool {
    try_synthesize_b4b_promote_ovs_impl(
        dag,
        ctx,
        regions,
        ovs,
        cur_prs,
        ops_out,
        ridx,
        None,
        None,
        false,
        false,
        Some((written_offs, written_sym, entry_ovs)),
        None,
    )
}

/// Rule B4b synthesis (adjacent-only): promote contiguous public override runs on `ridx`
/// that are immediately adjacent to or overlapping an active `PubMemRange` on `ridx`.
pub(super) fn try_synthesize_b4b_promote_adjacent_ovs(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
) -> bool {
    try_synthesize_b4b_promote_ovs_impl(
        dag, ctx, regions, ovs, cur_prs, ops_out, ridx, None, None, true, false, None, None,
    )
}

/// Rule B4b synthesis (symbolic-adjacent-only): promote contiguous public override runs on `ridx`
/// that are immediately adjacent to or overlapping an active symbolic `PubMemRange` on `ridx`.
pub(super) fn try_synthesize_b4b_promote_adjacent_ovs_symbolic(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
) -> bool {
    try_synthesize_b4b_promote_ovs_impl(
        dag, ctx, regions, ovs, cur_prs, ops_out, ridx, None, None, true, true, None, None,
    )
}

/// Rule B4a synthesis: repeatedly merge contiguous/overlapping live `PubMemRange`s on non-DMA `ridx`.
pub fn try_synthesize_b4a_merge_region(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    cur_var: u16,
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
) -> bool {
    try_synthesize_b4a_merge_region_impl(
        dag, ctx, regions, cur_var, cur_prs, ops_out, ridx, false, None,
    )
}

/// Rule B4a synthesis restricted to pairs where at least one range has a symbolic offset or length.
pub(super) fn try_synthesize_b4a_merge_region_symbolic(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    cur_var: u16,
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
) -> bool {
    try_synthesize_b4a_merge_region_impl(
        dag, ctx, regions, cur_var, cur_prs, ops_out, ridx, true, None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_b4a_merge_region_impl(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    cur_var: u16,
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    no_ground_adjacent: bool,
    ground_window: Option<(u64, u64)>,
) -> bool {
    let Some(&reg) = regions.get(ridx as usize) else {
        return false;
    };
    if reg.is_dma {
        return false;
    }
    let mut merged_any = false;
    for _ in 0..16 {
        let idxs: Vec<usize> = cur_prs
            .iter()
            .enumerate()
            .filter_map(|(i, pr)| (pr.region_idx == ridx).then_some(i))
            .collect();
        if idxs.len() < 2 {
            break;
        }
        let mut did_merge = false;
        'pairs: for &ia in &idxs {
            for &ib in &idxs {
                if ia == ib {
                    continue;
                }
                let pr_a = cur_prs[ia];
                let pr_b = cur_prs[ib];
                if no_ground_adjacent {
                    if let (Some(oa), Some(la), Some(ob), Some(lb)) = (
                        dag.eval_ground_u64(pr_a.off_node),
                        dag.eval_ground_u64(pr_a.len_node),
                        dag.eval_ground_u64(pr_b.off_node),
                        dag.eval_ground_u64(pr_b.len_node),
                    ) {
                        // Skip strictly non-overlapping (e.g. merely adjacent) ground ranges on
                        // `StackFrame` unless both lie inside an explicit copy window, so
                        // independent local buffers stay separate while identical/overlapping
                        // ground ranges deduplicate.
                        let in_win = ground_window.is_some_and(|(wo, wh)| {
                            oa < wh
                                && oa.saturating_add(la) > wo
                                && ob < wh
                                && ob.saturating_add(lb) > wo
                        });
                        if !in_win && (oa.saturating_add(la) <= ob || ob.saturating_add(lb) <= oa) {
                            continue;
                        }
                    } else if ground_window.is_none() {
                        let sep_large_ground = match (
                            dag.eval_ground_u64(pr_a.off_node),
                            dag.eval_ground_u64(pr_a.len_node),
                            dag.eval_ground_u64(pr_b.off_node),
                            dag.eval_ground_u64(pr_b.len_node),
                        ) {
                            (Some(oa), Some(la), Some(ob), None) => {
                                la >= 256 && oa.saturating_add(la) <= ob
                            }
                            (Some(oa), None, Some(ob), Some(lb)) => {
                                lb >= 256 && ob.saturating_add(lb) <= oa
                            }
                            _ => false,
                        };
                        if sep_large_ground {
                            continue;
                        }
                    }
                }
                if max_node_var_bound(dag, pr_a.off_node) > cur_var {
                    continue;
                }
                let saved_n = dag.nodes.len();
                let saved_s = ctx.steps.len();
                let op_opt = (|| -> Option<(PubRangeOp, u16)> {
                    let (end_a_node, end_a_no_ovf_step) =
                        make_add_no_ovf_step(dag, ctx, pr_a.off_node, pr_a.len_node)?;
                    let (end_b_node, end_b_no_ovf_step) =
                        make_add_no_ovf_step(dag, ctx, pr_b.off_node, pr_b.len_node)?;
                    let ba_lo_ule_step = make_ule_step(dag, ctx, pr_a.off_node, pr_b.off_node)?;
                    let ab_overlap_ule_step = make_ule_step(dag, ctx, pr_b.off_node, end_a_node)?;

                    let new_len_node = if let (Some(oa), Some(ea), Some(eb)) = (
                        dag.const_of(pr_a.off_node),
                        dag.const_of(end_a_node),
                        dag.const_of(end_b_node),
                    ) {
                        if eb < ea || eb < oa {
                            return None;
                        }
                        dag.const_u64(eb - oa)
                    } else if pr_b.off_node == end_a_node
                        || ctx.prove_eq(dag, pr_b.off_node, end_a_node).is_some()
                    {
                        if let (Some(la), Some(lb)) =
                            (dag.const_of(pr_a.len_node), dag.const_of(pr_b.len_node))
                        {
                            dag.const_u64(la.checked_add(lb)?)
                        } else if sym_node_eq(dag.nodes[pr_a.off_node as usize], SymNode::Const(0))
                        {
                            end_b_node
                        } else {
                            dag.alu_val_cf(
                                Width::W64,
                                AluOp::Add,
                                pr_a.len_node,
                                pr_b.len_node,
                                AbsFlagPub::Const(false),
                            )
                        }
                    } else if end_a_node == end_b_node
                        || ctx.prove_ule(dag, end_a_node, end_b_node).is_some()
                    {
                        if pr_a.off_node == pr_b.off_node {
                            pr_b.len_node
                        } else if let (Some(oa), Some(eb)) =
                            (dag.const_of(pr_a.off_node), dag.const_of(end_b_node))
                        {
                            if eb < oa {
                                return None;
                            }
                            dag.const_u64(eb - oa)
                        } else if sym_node_eq(dag.nodes[pr_a.off_node as usize], SymNode::Const(0))
                        {
                            end_b_node
                        } else {
                            dag.alu_val_cf(
                                Width::W64,
                                AluOp::Sub,
                                end_b_node,
                                pr_a.off_node,
                                AbsFlagPub::Const(false),
                            )
                        }
                    } else {
                        return None;
                    };

                    if max_node_var_bound(dag, new_len_node) > cur_var {
                        return None;
                    }
                    let new_off_node = pr_a.off_node;
                    let (new_end_node, new_end_no_ovf_step) =
                        make_add_no_ovf_step(dag, ctx, new_off_node, new_len_node)?;
                    let new_hi_ule_step =
                        if let Some(s) = make_ule_step(dag, ctx, new_end_node, end_b_node) {
                            s
                        } else {
                            ctx.saturate_from(dag, saved_s);
                            make_ule_step(dag, ctx, new_end_node, end_b_node)?
                        };

                    Some((
                        PubRangeOp::Merge {
                            idx_a: ia as u8,
                            idx_b: ib as u8,
                            new_off_node,
                            new_len_node,
                            end_a_node,
                            end_a_no_ovf_step,
                            end_b_node,
                            end_b_no_ovf_step,
                            new_end_node,
                            new_end_no_ovf_step,
                            ba_lo_ule_step,
                            ab_overlap_ule_step,
                            new_hi_ule_step,
                        },
                        new_len_node,
                    ))
                })();

                if let Some((op, new_len_node)) = op_opt {
                    cur_prs[ia] = PubMemRange {
                        region_idx: ridx,
                        off_node: pr_a.off_node,
                        len_node: new_len_node,
                    };
                    let last = cur_prs.len() - 1;
                    if ib != last {
                        cur_prs[ib] = cur_prs[last];
                    }
                    cur_prs.pop();
                    ops_out.push(op);
                    merged_any = true;
                    did_merge = true;
                    break 'pairs;
                } else {
                    ctx.rollback_to(dag, saved_s, saved_n);
                }
            }
        }
        if !did_merge {
            break;
        }
    }
    merged_any
}

/// Rule B4a synthesis across all non-DMA regions that currently have >= 2 active `PubMemRange`s.
pub(super) fn try_synthesize_b4a_merge_all(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    cur_var: u16,
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
) -> bool {
    if cur_prs.len() < 2 {
        return false;
    }
    let mut reg_idxs: Vec<u8> = cur_prs.iter().map(|p| p.region_idx).collect();
    reg_idxs.sort_unstable();
    reg_idxs.dedup();
    let mut changed = false;
    let under_pressure = cur_prs.len() >= MAX_PUB_RANGES;
    for ridx in reg_idxs {
        if !under_pressure
            && regions.get(ridx as usize).is_some_and(|r| {
                matches!(r.kind, uws_x86_ct::symbolic::domain::RegionKind::StackFrame)
            })
        {
            continue;
        }
        if try_synthesize_b4a_merge_region(dag, ctx, regions, cur_var, cur_prs, ops_out, ridx) {
            changed = true;
        }
    }
    changed
}

/// Promote uncovered public override spans strictly within `[win_off, win_off + win_len)` on
/// `ridx` and merge adjacent/overlapping `PubMemRange`s inside that window into one range.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_b4_cover_window(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    cur_var: u16,
    ovs: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
    ops_out: &mut Vec<PubRangeOp>,
    ridx: u8,
    win_off: u64,
    win_len: u64,
) -> bool {
    if win_len == 0 || win_len > 4096 {
        return false;
    }
    let Some(win_hi) = win_off.checked_add(win_len) else {
        return false;
    };
    if win_hi > (u32::MAX as u64) {
        return false;
    }
    let promoted = try_synthesize_b4b_promote_ovs_impl(
        dag,
        ctx,
        regions,
        ovs,
        cur_prs,
        ops_out,
        ridx,
        Some(win_off),
        Some(win_len),
        false,
        false,
        None,
        Some((win_off, win_hi)),
    );
    let merged = try_synthesize_b4a_merge_region_impl(
        dag,
        ctx,
        regions,
        cur_var,
        cur_prs,
        ops_out,
        ridx,
        true,
        Some((win_off, win_hi)),
    );
    promoted || merged
}

/// Non-mutating probe used during M3 declared-contract variant selection to test whether
/// `callee_regions` (`PubUnknown`) and `callee_entry_prs` can be satisfied by `caller_prs` / `post_push_ovs`.
#[allow(clippy::too_many_arguments)]
pub fn probe_declared_entry_pub_ok(
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    caller_regions: &[MemRegionSpec],
    callee_regions: &[MemRegionSpec],
    callee_entry_prs: &[PubMemRange],
    callee_node_map: &[u16],
    region_binds: &[CalleeRegionBind],
    post_push_ovs: &[TrackedMemByte],
    caller_prs: &[PubMemRange],
) -> Result<(), String> {
    let saved_s = caller_ctx.steps.len();
    let saved_n = caller_dag.nodes.len();

    let natively_pub_strided = |h_reg: MemRegionSpec,
                                bind: CalleeRegionBind,
                                extra_off: u64,
                                const_len_opt: Option<u64>|
     -> bool {
        let Some(const_cl) = const_len_opt else {
            return false;
        };
        let RegionDefault::StridedSecretRanges {
            stride: hs,
            num_ranges: hn,
            ranges: hr,
        } = h_reg.default_class
        else {
            return false;
        };
        if hs == 0 || const_cl > (hs as u64) {
            return false;
        }
        if let Some(c_off) = bind.const_sub_off {
            let Some(eff_off) = (c_off as u64).checked_add(extra_off) else {
                return false;
            };
            let rem = eff_off % (hs as u64);
            rem + const_cl <= (hs as u64)
                && check_range_disjoint_secret_ranges(hn, hr, rem, rem + const_cl)
        } else if let Some(ss) = bind.sub_stride_slot {
            extra_off == 0
                && ss.stride == hs
                && (ss.start_off % hs) == 0
                && (ss.field_off as u64) + const_cl <= (hs as u64)
                && check_range_disjoint_secret_ranges(
                    hn,
                    hr,
                    ss.field_off as u64,
                    (ss.field_off as u64) + const_cl,
                )
        } else {
            false
        }
    };

    let can_cover_subrange = |caller_dag: &mut SymDag,
                              caller_ctx: &mut ProofCtx,
                              hr_idx: u8,
                              c_off_opt: Option<u32>,
                              off_node: u16,
                              len_node: u16|
     -> bool {
        if ov_covers_pub_const(caller_dag, post_push_ovs, hr_idx, c_off_opt, len_node) {
            return true;
        }
        for spr in caller_prs {
            if spr.region_idx != hr_idx {
                continue;
            }
            let sn = caller_dag.nodes.len();
            let ss = caller_ctx.steps.len();
            let ok = prove_subrange_contained(
                caller_dag,
                caller_ctx,
                off_node,
                len_node,
                spr.off_node,
                spr.len_node,
            )
            .is_some();
            caller_ctx.rollback_to(caller_dag, ss, sn);
            if ok {
                return true;
            }
        }
        if let (Some(c_off), Some(const_len)) = (c_off_opt, caller_dag.const_of(len_node)) {
            if const_len <= 4096
                && (c_off as u64)
                    .checked_add(const_len)
                    .is_some_and(|hi| hi <= (u32::MAX as u64))
                && !post_push_ovs.iter().any(|ov| {
                    ov.region_idx == hr_idx
                        && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
                })
            {
                let all_covered = (0..const_len as usize).all(|k| {
                    let byte_off = c_off as u64 + (k as u64);
                    let ab = lookup_override_abs_exec(
                        post_push_ovs,
                        post_push_ovs.len(),
                        hr_idx,
                        byte_off as u32,
                    );
                    if check_abs_byte_is_pub(ab) {
                        return true;
                    }
                    caller_prs.iter().any(|spr| {
                        spr.region_idx == hr_idx
                            && caller_dag
                                .const_of(spr.off_node)
                                .zip(caller_dag.const_of(spr.len_node))
                                .is_some_and(|(so, sl)| {
                                    byte_off >= so && byte_off < so.saturating_add(sl)
                                })
                    })
                });
                if all_covered {
                    return true;
                }
            }
        }
        false
    };

    let mut err: Option<String> = None;
    for (cr, c_reg) in callee_regions.iter().enumerate() {
        let bind = region_binds[cr];
        let h_reg = caller_regions[bind.caller_region_idx as usize];
        let cl_m = callee_node_map[c_reg.len_node as usize];
        if sym_node_eq(caller_dag.nodes[cl_m as usize], SymNode::Const(0)) {
            continue;
        }
        let non_pub_host = matches!(
            h_reg.default_class,
            RegionDefault::Secret | RegionDefault::StridedSecretRanges { .. }
        );
        let cl_const = caller_dag.const_of(cl_m);
        if region_uses_overrides_exec(c_reg.kind)
            && region_uses_overrides_exec(h_reg.kind)
            && !c_reg.is_dma
            && !h_reg.is_dma
            && (matches!(c_reg.default_class, RegionDefault::PubUnknown)
                || (matches!(
                    c_reg.default_class,
                    RegionDefault::StridedSecretRanges { .. }
                ) && matches!(h_reg.default_class, RegionDefault::Secret)))
            && non_pub_host
            && !natively_pub_strided(h_reg, bind, 0, cl_const)
        {
            let eff_off_opt = if let Some(c_off) = bind.const_sub_off {
                Some(caller_dag.const_u64(c_off as u64))
            } else {
                bind.sub_off_node
            };
            let covered = eff_off_opt.is_some_and(|off_n| {
                can_cover_subrange(
                    caller_dag,
                    caller_ctx,
                    bind.caller_region_idx,
                    bind.const_sub_off,
                    off_n,
                    cl_m,
                )
            });
            if !covered {
                err = Some(format!(
                    "cr[{cr}] ({:?}/{:?}) -> hr[{}] (c_off={:?}, default={:?})",
                    c_reg.kind,
                    c_reg.default_class,
                    bind.caller_region_idx,
                    bind.const_sub_off,
                    h_reg.default_class
                ));
                break;
            }
        }
    }

    if err.is_none() {
        for (pr_idx, cpr) in callee_entry_prs.iter().enumerate() {
            let cr = cpr.region_idx as usize;
            let bind = region_binds[cr];
            let h_reg = caller_regions[bind.caller_region_idx as usize];
            if uws_x86_ct::symbolic::domain::region_is_pub_ro_exec(h_reg.kind)
                || (region_uses_overrides_exec(h_reg.kind)
                    && matches!(h_reg.default_class, RegionDefault::PubUnknown)
                    && post_push_ovs.iter().all(|ov| {
                        ov.region_idx != bind.caller_region_idx || check_abs_byte_is_pub(ov.val)
                    }))
            {
                continue;
            }
            let m_off = callee_node_map[cpr.off_node as usize];
            let m_len = callee_node_map[cpr.len_node as usize];
            if sym_node_eq(caller_dag.nodes[m_len as usize], SymNode::Const(0)) {
                continue;
            }
            let Some(c_off) = bind.const_sub_off else {
                if let Some(dn) = bind.sub_off_node {
                    if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0))
                        && can_cover_subrange(
                            caller_dag,
                            caller_ctx,
                            bind.caller_region_idx,
                            None,
                            dn,
                            m_len,
                        )
                    {
                        continue;
                    }
                }
                err = Some(format!(
                    "entry_pr[{pr_idx}] cr[{cr}] -> hr[{}] (no const_sub_off)",
                    bind.caller_region_idx
                ));
                break;
            };
            let m_off_const = caller_dag.const_of(m_off);
            let eff_c_off = m_off_const
                .and_then(|mo| (c_off as u64).checked_add(mo))
                .and_then(|v| u32::try_from(v).ok());
            let eff_off_opt = if c_off == 0 {
                Some(m_off)
            } else if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0)) {
                Some(caller_dag.const_u64(c_off as u64))
            } else {
                let cn = caller_dag.const_u64(c_off as u64);
                let sum_n = caller_dag.intern(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: cn,
                    b: m_off,
                    cf_in: AbsFlagPub::Const(false),
                });
                caller_ctx
                    .prove_no_overflow_add(caller_dag, cn, m_off)
                    .map(|_| sum_n)
            };
            let covered = eff_off_opt.is_some_and(|off_n| {
                can_cover_subrange(
                    caller_dag,
                    caller_ctx,
                    bind.caller_region_idx,
                    eff_c_off,
                    off_n,
                    m_len,
                )
            });
            if !covered {
                err = Some(format!(
                    "entry_pr[{pr_idx}] cr[{cr}] -> hr[{}] (c_off={c_off})",
                    bind.caller_region_idx
                ));
                break;
            }
        }
    }

    caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
    match err {
        None => Ok(()),
        Some(e) => Err(e),
    }
}
