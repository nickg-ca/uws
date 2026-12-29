//! Interprocedural call public-range transfer synthesis, exit range inference, and untouched masks.

use super::secrecy_pub_ranges::{
    try_synthesize_b4a_merge_region_impl, try_synthesize_b4b_promote_ovs,
};
use super::{
    OwnedCallReleaseCert, OwnedCertifiedFunc, OwnedFuncCert, OwnedFuncReleaseCert, OwnedTermCert,
};
use uws_ct_dag::dag::{
    ProofCtx, REG_R8, REG_R9, REG_RCX, REG_RDX, SymDag, prove_subrange_contained,
    prove_sum_no_overflow_and_ule,
};
use uws_x86_ct::isa::model::{AluOp, Width, X86Inst};
use uws_x86_ct::symbolic::cert::{
    CalleeRegionBind, M3CallRangeBind, M3ExitRangeTransfer, MAX_PUB_RANGES, PubMemRange,
    PubRangeOp, ReleaseWitness,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlagPub, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind, SymNode,
    TrackedMemByte, VerifiedStep, check_abs_byte_is_pub, check_range_disjoint_secret_ranges,
    lookup_override_abs_exec, region_is_writable_exec, region_uses_overrides_exec, sym_node_eq,
};
use uws_x86_ct::symbolic::release::m3_written_region_exec;
use uws_x86_ct::symbolic::step::SymCoreState;

/// Mirror of `m3_call::callee_writable_region_covered_by_pr_and_exit_prs_exec` (Rule B5b).
#[allow(clippy::too_many_arguments)]
fn callee_writable_region_covered_by_pr_and_exit_prs(
    caller_nodes: &[SymNode],
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    callee: &OwnedFuncCert,
    callee_exit_prs: &[PubMemRange],
    full_cal_nm: &[u16],
    cr: usize,
    bind: CalleeRegionBind,
    pr: PubMemRange,
) -> bool {
    let hr = bind.caller_region_idx;
    if hr != pr.region_idx {
        return false;
    }
    let c_reg = callee.regions[cr];
    if c_reg.is_dma || !region_uses_overrides_exec(c_reg.kind) {
        return false;
    }
    let h_reg = caller_regions[hr as usize];

    // Check 2: every byte of callee region `cr` is covered by a full-region exit `PubMemRange`.
    let has_full_exit_pr = callee_exit_prs.iter().any(|cpr| {
        if (cpr.region_idx as usize) != cr
            || !sym_node_eq(callee.func_nodes[cpr.off_node as usize], SymNode::Const(0))
        {
            return false;
        }
        if cpr.len_node == c_reg.len_node {
            true
        } else if let (SymNode::Const(cpr_l), SymNode::Const(reg_l)) = (
            callee.func_nodes[cpr.len_node as usize],
            callee.func_nodes[c_reg.len_node as usize],
        ) {
            cpr_l >= reg_l
        } else {
            false
        }
    });
    let pub_unknown_exit = !has_full_exit_pr
        && matches!(c_reg.default_class, RegionDefault::PubUnknown)
        && callee.exit_overrides.iter().all(|ov| {
            ov.region_idx as usize != cr
                || matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. })
        });
    if !has_full_exit_pr && !pub_unknown_exit {
        return false;
    }

    // Check 1: every byte of callee region `cr` lies inside caller `pr`.
    let cl_m = full_cal_nm[c_reg.len_node as usize];
    if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
        && pr.len_node == h_reg.len_node
    {
        return true;
    }
    if let Some(co) = bind.const_sub_off {
        let co64 = co as u64;
        if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
            && cl_m == pr.len_node
            && co == 0
        {
            return true;
        }
        if let (SymNode::Const(po), SymNode::Const(pl)) = (
            caller_nodes[pr.off_node as usize],
            caller_nodes[pr.len_node as usize],
        ) {
            let Some(pr_end) = po.checked_add(pl) else {
                return false;
            };
            if po > co64 {
                return false;
            }
            if let SymNode::Const(cl_v) = caller_nodes[cl_m as usize] {
                return co64
                    .checked_add(cl_v)
                    .is_some_and(|co_end| co_end <= pr_end);
            }
            if po == co64 && cl_m == pr.len_node {
                return true;
            }
            return caller_steps.iter().any(|step| match step.out {
                Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b }
                    if a == cl_m && (b as usize) < caller_nodes.len() =>
                {
                    if po == co64 && b == pr.len_node {
                        true
                    } else if let SymNode::Const(ub) = caller_nodes[b as usize] {
                        co64.checked_add(ub).is_some_and(|co_end| co_end <= pr_end)
                    } else {
                        false
                    }
                }
                _ => false,
            });
        }
        if let SymNode::Const(po) = caller_nodes[pr.off_node as usize] {
            if po == co64 {
                if cl_m == pr.len_node {
                    return true;
                }
                return caller_steps.iter().any(|step| match step.out {
                    Constraint::Ule { a, b }
                    | Constraint::Ult { a, b }
                    | Constraint::Eq { a, b } => a == cl_m && b == pr.len_node,
                    _ => false,
                });
            }
        }
        return false;
    }
    if let Some(dn) = bind.sub_off_node {
        let lo_ok = sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
            || pr.off_node == dn
            || {
                let po_opt = match caller_nodes[pr.off_node as usize] {
                    SymNode::Const(po) => Some(po),
                    _ => None,
                };
                caller_steps.iter().any(|step| match step.out {
                    Constraint::Ule { a, b } | Constraint::Eq { a, b } if b == dn => {
                        if a == pr.off_node {
                            true
                        } else if let Some(po) = po_opt {
                            (a as usize) < caller_nodes.len()
                                && matches!(caller_nodes[a as usize], SymNode::Const(lb) if lb >= po)
                        } else {
                            false
                        }
                    }
                    _ => false,
                })
            };
        if !lo_ok {
            return false;
        }
        let se = bind.sub_end_add_node;
        if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0)) {
            return se == pr.len_node
                || caller_steps.iter().any(|step| match step.out {
                    Constraint::Ule { a, b }
                    | Constraint::Ult { a, b }
                    | Constraint::Eq { a, b } => a == se && b == pr.len_node,
                    _ => false,
                });
        }
        if let (SymNode::Const(po), SymNode::Const(pl)) = (
            caller_nodes[pr.off_node as usize],
            caller_nodes[pr.len_node as usize],
        ) {
            if let Some(pr_end) = po.checked_add(pl) {
                return caller_steps.iter().any(|step| match step.out {
                    Constraint::Ule { a, b }
                    | Constraint::Ult { a, b }
                    | Constraint::Eq { a, b }
                        if a == se && (b as usize) < caller_nodes.len() =>
                    {
                        matches!(caller_nodes[b as usize], SymNode::Const(ub) if ub <= pr_end)
                    }
                    _ => false,
                });
            }
        }
    }
    false
}

/// Drop any caller `PubMemRange` that may overlap any writable callee region unless Rule B5b
/// preserves it cleanly across the call.
#[allow(clippy::too_many_arguments)]
pub(super) fn filter_caller_prs_across_call(
    caller_dag: &SymDag,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    callee: &OwnedFuncCert,
    callee_exit_prs: &[PubMemRange],
    untouched_callee_regions: u64,
    full_cal_nm: &[u16],
    region_binds: &[CalleeRegionBind],
    post_push_prs: &[PubMemRange],
) -> Vec<PubMemRange> {
    let mut out = Vec::new();
    for &pr in post_push_prs {
        let mut safe = true;
        for (cr, c_reg) in callee.regions.iter().enumerate() {
            if !region_is_writable_exec(c_reg.kind)
                || (cr < 64 && ((untouched_callee_regions >> cr) & 1) != 0)
            {
                continue;
            }
            let bind = region_binds[cr];
            let hr = bind.caller_region_idx;
            if hr != pr.region_idx {
                continue;
            }
            let cl_m = full_cal_nm[c_reg.len_node as usize];
            if sym_node_eq(caller_dag.nodes[cl_m as usize], SymNode::Const(0)) {
                continue;
            }
            if let (Some(c_off), Some(cl_v), Some(p_off), Some(p_len)) = (
                bind.const_sub_off,
                caller_dag.const_of(cl_m),
                caller_dag.const_of(pr.off_node),
                caller_dag.const_of(pr.len_node),
            ) {
                let c_lo = c_off as u64;
                if (c_lo <= u64::MAX - cl_v && c_lo + cl_v <= p_off)
                    || (p_off <= u64::MAX - p_len && p_off + p_len <= c_lo)
                {
                    continue;
                }
            }
            // Rule B6: symbolic `pr.len_node` with `Const(p_off)`.
            if let Some(p_off) = caller_dag.const_of(pr.off_node) {
                // B6a: callee strictly below `p_off` (static or dynamic via `sub_end_add_node` UB).
                if let (Some(c_off), Some(cl_v)) = (bind.const_sub_off, caller_dag.const_of(cl_m)) {
                    if cl_v == 0 || (cl_v <= p_off && (c_off as u64) <= p_off - cl_v) {
                        continue;
                    }
                } else if bind.const_sub_off.is_none() && bind.sub_off_node.is_some() {
                    let best_hi = caller_steps
                        .iter()
                        .filter_map(|s| match s.out {
                            Constraint::Ule { a, b } | Constraint::Eq { a, b }
                                if a == bind.sub_end_add_node =>
                            {
                                caller_dag.const_of(b)
                            }
                            _ => None,
                        })
                        .min();
                    if best_hi.is_some_and(|hi| hi <= p_off) {
                        continue;
                    }
                }
                // B6b: `pr` strictly below `c_off` via proven constant `Ule`/`Ult`/`Eq` UB on `pr.len_node`.
                if let Some(c_off) = bind.const_sub_off {
                    let best_len_ub = caller_steps
                        .iter()
                        .filter_map(|s| match s.out {
                            Constraint::Ule { a, b } | Constraint::Eq { a, b }
                                if a == pr.len_node =>
                            {
                                caller_dag.const_of(b)
                            }
                            Constraint::Ult { a, b } if a == pr.len_node => {
                                caller_dag.const_of(b).and_then(|cv| cv.checked_sub(1))
                            }
                            _ => None,
                        })
                        .min();
                    if best_len_ub
                        .and_then(|ub| p_off.checked_add(ub))
                        .is_some_and(|pr_hi| pr_hi <= c_off as u64)
                    {
                        continue;
                    }
                }
            }
            if callee_writable_region_covered_by_pr_and_exit_prs(
                &caller_dag.nodes,
                caller_regions,
                caller_steps,
                callee,
                callee_exit_prs,
                full_cal_nm,
                cr,
                bind,
                pr,
            ) {
                continue;
            }
            safe = false;
            break;
        }
        if safe {
            out.push(pr);
        }
    }
    out
}

pub(super) fn ov_covers_pub_const(
    caller_dag: &SymDag,
    post_push_ovs: &[TrackedMemByte],
    hr_idx: u8,
    c_off_opt: Option<u32>,
    cl_m: u16,
) -> bool {
    let Some(c_off) = c_off_opt else {
        return false;
    };
    let Some(const_cl) = caller_dag.const_of(cl_m) else {
        return false;
    };
    if const_cl > 4096 || (c_off as u64) + const_cl > (u32::MAX as u64) {
        return false;
    }
    (0..const_cl as usize).all(|k| {
        let ab = lookup_override_abs_exec(
            post_push_ovs,
            post_push_ovs.len(),
            hr_idx,
            c_off + (k as u32),
        );
        check_abs_byte_is_pub(ab)
    })
}

/// Build `region_pub_binds`, `entry_range_binds`, `exit_range_transfers`, and updated caller `prs`
/// for a `Call` terminator (`build_call_term`).
#[allow(clippy::too_many_arguments)]
pub(super) fn synthesize_call_secrecy_transfers(
    fn_name: &str,
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    caller_regions: &[MemRegionSpec],
    callee: &OwnedFuncCert,
    callee_entry_prs: &[PubMemRange],
    callee_exit_prs: &[PubMemRange],
    callee_alt_exit_prs: &[PubMemRange],
    callee_alt_untouched_regions: u64,
    pri_mapped_posts: &[Constraint],
    alt_mapped_posts: Option<&[Constraint]>,
    full_cal_nm: &[u16],
    region_binds: &[CalleeRegionBind],
    pre_push_ovs: &[TrackedMemByte],
    post_push_ovs: &[TrackedMemByte],
    pre_call_cur_var: u16,
    post_push_prs: &mut Vec<PubMemRange>,
    pre_releases: Vec<ReleaseWitness>,
    pre_call_ops: &mut Vec<PubRangeOp>,
) -> Result<
    (
        OwnedCallReleaseCert,
        Vec<PubMemRange>,
        Option<Vec<PubMemRange>>,
    ),
    String,
> {
    // 1. `region_pub_binds`: if a callee region was bound as `PubUnknown` (or readable non-Ro)
    //    over a `Secret` / non-disjoint `StridedSecretRanges` caller region via an enclosing
    //    caller `PubMemRange`, attach its `M3CallRangeBind`; otherwise `None`.
    let mut region_pub_binds = Vec::with_capacity(callee.regions.len());
    let mut reg_ops_mutated = false;
    let ops_start_reg = pre_call_ops.len();
    for pass in 0..2 {
        if pass == 1 && !reg_ops_mutated {
            break;
        }
        region_pub_binds.clear();
        for (cr, c_reg) in callee.regions.iter().enumerate() {
            let bind = region_binds[cr];
            let h_reg = caller_regions[bind.caller_region_idx as usize];
            let cl_m = full_cal_nm[c_reg.len_node as usize];
            let is_zero_len = sym_node_eq(caller_dag.nodes[cl_m as usize], SymNode::Const(0));
            let non_pub_host = matches!(
                h_reg.default_class,
                RegionDefault::Secret | RegionDefault::StridedSecretRanges { .. }
            );
            let natively_pub_strided = match (h_reg.default_class, caller_dag.const_of(cl_m)) {
                (
                    RegionDefault::StridedSecretRanges {
                        stride: hs,
                        num_ranges: hn,
                        ranges: hr,
                    },
                    Some(const_cl),
                ) if hs > 0 && const_cl <= (hs as u64) => {
                    if let Some(c_off) = bind.const_sub_off {
                        let rem = c_off % hs;
                        (rem as u64) + const_cl <= (hs as u64)
                            && check_range_disjoint_secret_ranges(
                                hn,
                                hr,
                                rem as u64,
                                (rem as u64) + const_cl,
                            )
                    } else if let Some(ss) = bind.sub_stride_slot {
                        ss.stride == hs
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
                }
                _ => false,
            };
            let needs_m3_bind = !is_zero_len
                && !natively_pub_strided
                && region_uses_overrides_exec(c_reg.kind)
                && region_uses_overrides_exec(h_reg.kind)
                && !c_reg.is_dma
                && !h_reg.is_dma
                && (matches!(c_reg.default_class, RegionDefault::PubUnknown)
                    || (matches!(
                        c_reg.default_class,
                        RegionDefault::StridedSecretRanges { .. }
                    ) && matches!(h_reg.default_class, RegionDefault::Secret)))
                && non_pub_host
                && !ov_covers_pub_const(
                    caller_dag,
                    post_push_ovs,
                    bind.caller_region_idx,
                    bind.const_sub_off,
                    cl_m,
                );
            if needs_m3_bind {
                let find_reg_bind = |caller_dag: &mut SymDag,
                                     caller_ctx: &mut ProofCtx,
                                     post_push_prs: &[PubMemRange]|
                 -> Option<M3CallRangeBind> {
                    for (pri, spr) in post_push_prs.iter().enumerate() {
                        if spr.region_idx != bind.caller_region_idx {
                            continue;
                        }
                        if let Some(c_off) = bind.const_sub_off {
                            let c_off_node = caller_dag.const_u64(c_off as u64);
                            let saved_n = caller_dag.nodes.len();
                            let saved_s = caller_ctx.steps.len();
                            if let Some((
                                lo_ule_step,
                                callee_end_node,
                                callee_end_no_ovf_step,
                                caller_end_node,
                                caller_end_no_ovf_step,
                                hi_ule_step,
                            )) = prove_subrange_contained(
                                caller_dag,
                                caller_ctx,
                                c_off_node,
                                cl_m,
                                spr.off_node,
                                spr.len_node,
                            ) {
                                return Some(M3CallRangeBind {
                                    caller_pr_idx: pri as u8,
                                    shifted_off_node: Some(c_off_node),
                                    shifted_off_no_ovf_step: None,
                                    lo_ule_step,
                                    callee_end_node,
                                    callee_end_no_ovf_step,
                                    caller_end_node,
                                    caller_end_no_ovf_step,
                                    hi_ule_step,
                                });
                            }
                            caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                        } else if let Some(dn) = bind.sub_off_node {
                            let saved_n = caller_dag.nodes.len();
                            let saved_s = caller_ctx.steps.len();
                            if let Some((
                                lo_ule_step,
                                callee_end_node,
                                callee_end_no_ovf_step,
                                caller_end_node,
                                caller_end_no_ovf_step,
                                hi_ule_step,
                            )) = prove_subrange_contained(
                                caller_dag,
                                caller_ctx,
                                dn,
                                cl_m,
                                spr.off_node,
                                spr.len_node,
                            ) {
                                return Some(M3CallRangeBind {
                                    caller_pr_idx: pri as u8,
                                    shifted_off_node: None,
                                    shifted_off_no_ovf_step: None,
                                    lo_ule_step,
                                    callee_end_node,
                                    callee_end_no_ovf_step,
                                    caller_end_node,
                                    caller_end_no_ovf_step,
                                    hi_ule_step,
                                });
                            }
                            caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                        }
                    }
                    None
                };
                let mut found = find_reg_bind(caller_dag, caller_ctx, post_push_prs);
                if found.is_none() {
                    let want_off = bind.const_sub_off.map(|o| o as u64);
                    let want_len = caller_dag.const_of(cl_m);
                    let is_stack_frame = matches!(
                        caller_regions[bind.caller_region_idx as usize].kind,
                        RegionKind::StackFrame
                    );
                    let merge_window = want_off
                        .zip(want_len)
                        .map(|(o, l)| (o, o.saturating_add(l)));
                    for _ in 0..8 {
                        let m1 = try_synthesize_b4a_merge_region_impl(
                            caller_dag,
                            caller_ctx,
                            caller_regions,
                            pre_call_cur_var,
                            post_push_prs,
                            pre_call_ops,
                            bind.caller_region_idx,
                            is_stack_frame,
                            merge_window,
                        );
                        let promoted = try_synthesize_b4b_promote_ovs(
                            caller_dag,
                            caller_ctx,
                            caller_regions,
                            pre_push_ovs,
                            post_push_prs,
                            pre_call_ops,
                            bind.caller_region_idx,
                            want_off,
                            want_len,
                        );
                        let m2 = try_synthesize_b4a_merge_region_impl(
                            caller_dag,
                            caller_ctx,
                            caller_regions,
                            pre_call_cur_var,
                            post_push_prs,
                            pre_call_ops,
                            bind.caller_region_idx,
                            is_stack_frame,
                            merge_window,
                        );
                        if m1 || promoted || m2 {
                            found = find_reg_bind(caller_dag, caller_ctx, post_push_prs);
                            if found.is_some() {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                }
                if found.is_none() {
                    return Err(format!(
                        "{fn_name}: callee `{}` region cr[{cr}] ({:?}, len={:?}) is PubUnknown over non-public caller region hr[{}] ({:?}, c_off={:?}) without enclosing caller PubMemRange or public overrides",
                        callee.name,
                        c_reg.kind,
                        caller_dag.nodes.get(cl_m as usize),
                        bind.caller_region_idx,
                        h_reg.default_class,
                        bind.const_sub_off,
                    ));
                }
                region_pub_binds.push(found);
            } else {
                region_pub_binds.push(None);
            }
        }
        if pass == 0 {
            reg_ops_mutated = pre_call_ops.len() != ops_start_reg;
        }
    }

    // 2. `entry_range_binds` (aligned 1:1 with `m3_callee.entry_pub_ranges`)
    let mut entry_range_binds = Vec::with_capacity(callee_entry_prs.len());
    let mut entry_ops_mutated = false;
    let ops_start_entry = pre_call_ops.len();
    for pass in 0..2 {
        if pass == 1 && !entry_ops_mutated {
            break;
        }
        entry_range_binds.clear();
        for (ei, cpr) in callee_entry_prs.iter().enumerate() {
            let cr = cpr.region_idx as usize;
            let bind = region_binds[cr];
            let h_reg = caller_regions[bind.caller_region_idx as usize];
            let pub_ro_or_unknown = uws_x86_ct::symbolic::domain::region_is_pub_ro_exec(h_reg.kind)
                || (region_uses_overrides_exec(h_reg.kind)
                    && matches!(h_reg.default_class, RegionDefault::PubUnknown)
                    && post_push_ovs.iter().all(|ov| {
                        ov.region_idx != bind.caller_region_idx
                            || uws_x86_ct::symbolic::domain::check_abs_byte_is_pub(ov.val)
                    }));
            if pub_ro_or_unknown {
                entry_range_binds.push(None);
                continue;
            }
            let m_off = full_cal_nm[cpr.off_node as usize];
            let m_len = full_cal_nm[cpr.len_node as usize];
            let find_entry_bind = |caller_dag: &mut SymDag,
                                   caller_ctx: &mut ProofCtx,
                                   post_push_prs: &[PubMemRange]|
             -> Option<M3CallRangeBind> {
                for (pri, spr) in post_push_prs.iter().enumerate() {
                    if spr.region_idx != bind.caller_region_idx {
                        continue;
                    }
                    let saved_n = caller_dag.nodes.len();
                    let saved_s = caller_ctx.steps.len();
                    if let Some(c_off) = bind.const_sub_off {
                        if let (
                            Some(SymNode::Const(mv)),
                            Some(SymNode::Const(len_v)),
                            Some(SymNode::Const(spo)),
                            Some(SymNode::Const(spl)),
                        ) = (
                            caller_dag.nodes.get(m_off as usize).copied(),
                            caller_dag.nodes.get(m_len as usize).copied(),
                            caller_dag.nodes.get(spr.off_node as usize).copied(),
                            caller_dag.nodes.get(spr.len_node as usize).copied(),
                        ) {
                            let c_u64 = c_off as u64;
                            if c_u64 <= u64::MAX - mv {
                                let eff_c = c_u64 + mv;
                                if eff_c >= spo
                                    && eff_c <= u64::MAX - len_v
                                    && (eff_c - spo) + len_v <= spl
                                {
                                    return Some(M3CallRangeBind {
                                        caller_pr_idx: pri as u8,
                                        shifted_off_node: None,
                                        shifted_off_no_ovf_step: None,
                                        lo_ule_step: None,
                                        callee_end_node: 0,
                                        callee_end_no_ovf_step: None,
                                        caller_end_node: 0,
                                        caller_end_no_ovf_step: None,
                                        hi_ule_step: None,
                                    });
                                }
                            }
                        }
                        let (eff_off, shifted_off_node, shifted_off_no_ovf_step) = if c_off == 0 {
                            (m_off, None, None)
                        } else if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0)) {
                            let cn = caller_dag.const_u64(c_off as u64);
                            (cn, Some(cn), None)
                        } else {
                            let cn = caller_dag.const_u64(c_off as u64);
                            let sum_n = caller_dag.intern(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: cn,
                                b: m_off,
                                cf_in: AbsFlagPub::Const(false),
                            });
                            let Some(nos) = caller_ctx.prove_no_overflow_add(caller_dag, cn, m_off)
                            else {
                                caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                                continue;
                            };
                            if let Some(mv) = caller_dag.const_of(m_off) {
                                if let Some(folded) = (c_off as u64).checked_add(mv) {
                                    let folded_n = caller_dag.const_u64(folded);
                                    if let Some(eq_s) = caller_ctx.try_emit(
                                        caller_dag,
                                        Constraint::Eq {
                                            a: sum_n,
                                            b: folded_n,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    ) {
                                        caller_ctx.saturate_from(caller_dag, eq_s as usize);
                                    }
                                }
                            }
                            (sum_n, Some(sum_n), Some(nos))
                        };
                        if let Some((
                            lo_ule_step,
                            callee_end_node,
                            callee_end_no_ovf_step,
                            caller_end_node,
                            caller_end_no_ovf_step,
                            hi_ule_step,
                        )) = prove_subrange_contained(
                            caller_dag,
                            caller_ctx,
                            eff_off,
                            m_len,
                            spr.off_node,
                            spr.len_node,
                        ) {
                            return Some(M3CallRangeBind {
                                caller_pr_idx: pri as u8,
                                shifted_off_node,
                                shifted_off_no_ovf_step,
                                lo_ule_step,
                                callee_end_node,
                                callee_end_no_ovf_step,
                                caller_end_node,
                                caller_end_no_ovf_step,
                                hi_ule_step,
                            });
                        }
                        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                    } else if let Some(dn) = bind.sub_off_node {
                        let (eff_off, shifted_off_node, shifted_off_no_ovf_step) =
                            if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0)) {
                                (dn, None, None)
                            } else {
                                let sum_n = caller_dag.alu_val_cf(
                                    Width::W64,
                                    AluOp::Add,
                                    dn,
                                    m_off,
                                    AbsFlagPub::Const(false),
                                );
                                let Some(nos) =
                                    caller_ctx.prove_no_overflow_add(caller_dag, dn, m_off)
                                else {
                                    caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                                    continue;
                                };
                                (sum_n, Some(sum_n), Some(nos))
                            };
                        if let Some((
                            lo_ule_step,
                            callee_end_node,
                            callee_end_no_ovf_step,
                            caller_end_node,
                            caller_end_no_ovf_step,
                            hi_ule_step,
                        )) = prove_subrange_contained(
                            caller_dag,
                            caller_ctx,
                            eff_off,
                            m_len,
                            spr.off_node,
                            spr.len_node,
                        ) {
                            return Some(M3CallRangeBind {
                                caller_pr_idx: pri as u8,
                                shifted_off_node,
                                shifted_off_no_ovf_step,
                                lo_ule_step,
                                callee_end_node,
                                callee_end_no_ovf_step,
                                caller_end_node,
                                caller_end_no_ovf_step,
                                hi_ule_step,
                            });
                        }
                        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                    }
                }
                None
            };
            let mut bound = find_entry_bind(caller_dag, caller_ctx, post_push_prs);
            if bound.is_none() {
                let want_off = bind.const_sub_off.and_then(|c| {
                    caller_dag
                        .const_of(m_off)
                        .and_then(|mo| (c as u64).checked_add(mo))
                });
                let want_len = caller_dag.const_of(m_len);
                let eff_want_off = want_off.or_else(|| bind.const_sub_off.map(|o| o as u64));
                let promoted = try_synthesize_b4b_promote_ovs(
                    caller_dag,
                    caller_ctx,
                    caller_regions,
                    pre_push_ovs,
                    post_push_prs,
                    pre_call_ops,
                    bind.caller_region_idx,
                    eff_want_off,
                    want_len,
                );
                let merged = try_synthesize_b4a_merge_region_impl(
                    caller_dag,
                    caller_ctx,
                    caller_regions,
                    pre_call_cur_var,
                    post_push_prs,
                    pre_call_ops,
                    bind.caller_region_idx,
                    matches!(
                        caller_regions[bind.caller_region_idx as usize].kind,
                        RegionKind::StackFrame
                    ),
                    eff_want_off
                        .zip(want_len)
                        .map(|(o, l)| (o, o.saturating_add(l))),
                );
                if promoted || merged {
                    bound = find_entry_bind(caller_dag, caller_ctx, post_push_prs);
                }
            }
            if bound.is_none() {
                let prs_desc: Vec<_> = post_push_prs
                    .iter()
                    .map(|p| {
                        (
                            p.region_idx,
                            caller_dag.nodes.get(p.off_node as usize).copied(),
                            caller_dag.nodes.get(p.len_node as usize).copied(),
                        )
                    })
                    .collect();
                return Err(format!(
                    "{fn_name}: callee `{}` entry_pub_range[{ei}] (hr={}, c_off={:?}, off={:?}, len={:?}) not covered by caller pub_ranges={prs_desc:?}",
                    callee.name,
                    bind.caller_region_idx,
                    bind.const_sub_off,
                    caller_dag.nodes.get(m_off as usize).copied(),
                    caller_dag.nodes.get(m_len as usize).copied(),
                ));
            }
            entry_range_binds.push(bound);
        }
        if pass == 0 {
            entry_ops_mutated = pre_call_ops.len() != ops_start_entry;
        }
    }
    if entry_ops_mutated {
        let mut refreshed = Vec::with_capacity(callee.regions.len());
        for (cr, c_reg) in callee.regions.iter().enumerate() {
            if region_pub_binds[cr].is_none() {
                refreshed.push(None);
                continue;
            }
            let bind = region_binds[cr];
            let cl_m = full_cal_nm[c_reg.len_node as usize];
            let mut found = None;
            for (pri, spr) in post_push_prs.iter().enumerate() {
                if spr.region_idx != bind.caller_region_idx {
                    continue;
                }
                if let Some(c_off) = bind.const_sub_off {
                    let c_off_node = caller_dag.const_u64(c_off as u64);
                    let saved_n = caller_dag.nodes.len();
                    let saved_s = caller_ctx.steps.len();
                    if let Some((
                        lo_ule_step,
                        callee_end_node,
                        callee_end_no_ovf_step,
                        caller_end_node,
                        caller_end_no_ovf_step,
                        hi_ule_step,
                    )) = prove_subrange_contained(
                        caller_dag,
                        caller_ctx,
                        c_off_node,
                        cl_m,
                        spr.off_node,
                        spr.len_node,
                    ) {
                        found = Some(M3CallRangeBind {
                            caller_pr_idx: pri as u8,
                            shifted_off_node: Some(c_off_node),
                            shifted_off_no_ovf_step: None,
                            lo_ule_step,
                            callee_end_node,
                            callee_end_no_ovf_step,
                            caller_end_node,
                            caller_end_no_ovf_step,
                            hi_ule_step,
                        });
                        break;
                    }
                    caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                } else if let Some(dn) = bind.sub_off_node {
                    let saved_n = caller_dag.nodes.len();
                    let saved_s = caller_ctx.steps.len();
                    if let Some((
                        lo_ule_step,
                        callee_end_node,
                        callee_end_no_ovf_step,
                        caller_end_node,
                        caller_end_no_ovf_step,
                        hi_ule_step,
                    )) = prove_subrange_contained(
                        caller_dag,
                        caller_ctx,
                        dn,
                        cl_m,
                        spr.off_node,
                        spr.len_node,
                    ) {
                        found = Some(M3CallRangeBind {
                            caller_pr_idx: pri as u8,
                            shifted_off_node: None,
                            shifted_off_no_ovf_step: None,
                            lo_ule_step,
                            callee_end_node,
                            callee_end_no_ovf_step,
                            caller_end_node,
                            caller_end_no_ovf_step,
                            hi_ule_step,
                        });
                        break;
                    }
                    caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                }
            }
            if found.is_none() {
                return Err(format!(
                    "{fn_name}: callee `{}` region cr[{cr}] failed rebind after entry_range_binds merge",
                    callee.name,
                ));
            }
            refreshed.push(found);
        }
        region_pub_binds = refreshed;
    }

    // Materialize `Ule(bind.sub_end_add_node, pr_end)` steps required by Verus Rule B5b when
    // `sub_off_node.is_some()` and an enclosing `pr` covers a writable dynamic sub-region.
    for pr in post_push_prs.iter().copied() {
        for (cr, c_reg) in callee.regions.iter().enumerate() {
            if !region_is_writable_exec(c_reg.kind) {
                continue;
            }
            let bind = region_binds[cr];
            if bind.caller_region_idx != pr.region_idx || bind.sub_off_node.is_none() {
                continue;
            }
            let se = bind.sub_end_add_node;
            let (sn, ss) = (caller_dag.nodes.len(), caller_ctx.steps.len());
            let proved = if sym_node_eq(caller_dag.nodes[pr.off_node as usize], SymNode::Const(0)) {
                caller_ctx.prove_ule(caller_dag, se, pr.len_node).is_some()
            } else if let (Some(po), Some(pl)) = (
                caller_dag.const_of(pr.off_node),
                caller_dag.const_of(pr.len_node),
            ) {
                if let Some(pr_end) = po.checked_add(pl) {
                    let pr_end_cn = caller_dag.const_u64(pr_end);
                    caller_ctx.prove_ule(caller_dag, se, pr_end_cn).is_some()
                } else {
                    false
                }
            } else {
                false
            };
            if !proved {
                caller_ctx.rollback_to(caller_dag, ss, sn);
            }
        }
    }

    // 3. Filter caller's existing `post_push_prs` across writable callee regions (`apply_m3_callee_return_state_exec`)
    // Promote non-StackFrame BufferRw prefix overrides before disjoint sub-range callee writes.
    for (cr, c_reg) in callee.regions.iter().enumerate() {
        if !region_is_writable_exec(c_reg.kind) {
            continue;
        }
        let bind = region_binds[cr];
        if bind.caller_region_idx == 0 {
            continue;
        }
        let h_reg = caller_regions[bind.caller_region_idx as usize];
        if !h_reg.is_dma
            && matches!(h_reg.kind, RegionKind::BufferRw)
            && matches!(h_reg.default_class, RegionDefault::Secret)
        {
            if let Some(c_off) = bind.const_sub_off {
                if c_off > 0 {
                    try_synthesize_b4b_promote_ovs(
                        caller_dag,
                        caller_ctx,
                        caller_regions,
                        pre_push_ovs,
                        post_push_prs,
                        pre_call_ops,
                        bind.caller_region_idx,
                        Some(0),
                        Some(c_off as u64),
                    );
                }
            }
        }
    }

    let pri_surviving_prs = filter_caller_prs_across_call(
        caller_dag,
        caller_regions,
        &caller_ctx.steps,
        callee,
        callee_exit_prs,
        0,
        full_cal_nm,
        region_binds,
        post_push_prs,
    );
    let alt_surviving_prs = if callee_alt_exit_prs.is_empty() {
        filter_caller_prs_across_call(
            caller_dag,
            caller_regions,
            &caller_ctx.steps,
            callee,
            &[],
            callee_alt_untouched_regions,
            full_cal_nm,
            region_binds,
            post_push_prs,
        )
    } else {
        filter_caller_prs_across_call(
            caller_dag,
            caller_regions,
            &caller_ctx.steps,
            callee,
            callee_alt_exit_prs,
            callee_alt_untouched_regions,
            full_cal_nm,
            region_binds,
            post_push_prs,
        )
    };

    let transfer_list = |caller_dag: &mut SymDag,
                         caller_ctx: &mut ProofCtx,
                         exit_prs: &[PubMemRange],
                         mapped_post: &[Constraint],
                         base_prs: &[PubMemRange]|
     -> (Vec<M3ExitRangeTransfer>, Vec<PubMemRange>) {
        let mut transfers = Vec::new();
        let mut out_prs = base_prs.to_vec();
        for (pi, cpr) in exit_prs.iter().enumerate() {
            if out_prs.len() >= MAX_PUB_RANGES {
                break;
            }
            let cr = cpr.region_idx as usize;
            let c_reg = callee.regions[cr];
            let bind = region_binds[cr];
            let hr = bind.caller_region_idx;
            let h_reg = caller_regions[hr as usize];
            if !region_uses_overrides_exec(h_reg.kind) || h_reg.is_dma {
                continue;
            }
            let m_off = full_cal_nm[cpr.off_node as usize];
            let m_len = full_cal_nm[cpr.len_node as usize];
            let cl_m = full_cal_nm[c_reg.len_node as usize];
            let saved_n = caller_dag.nodes.len();
            let saved_s = caller_ctx.steps.len();
            let (callee_end_node, callee_end_no_ovf_step, callee_end_bound_step) =
                if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0)) {
                    if m_len == cl_m
                        || mapped_post.iter().any(|c| {
                            matches!(
                                *c,
                                Constraint::Ule { a, b } | Constraint::Ult { a, b }
                                    if a == m_len && b == cl_m
                            )
                        })
                    {
                        (None, None, None)
                    } else if let Some(s) = caller_ctx.prove_ule(caller_dag, m_len, cl_m) {
                        (None, None, Some(s))
                    } else if let Some((en, novf, bnd)) =
                        prove_sum_no_overflow_and_ule(caller_dag, caller_ctx, m_off, m_len, cl_m)
                    {
                        (Some(en), novf, bnd)
                    } else {
                        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                        continue;
                    }
                } else {
                    let en = caller_dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        m_off,
                        m_len,
                        AbsFlagPub::Const(false),
                    );
                    let has_novf = mapped_post.iter().any(|c| {
                        matches!(
                            *c,
                            Constraint::NoOverflowAdd { a, b }
                                if (a == m_off && b == m_len) || (a == m_len && b == m_off)
                        )
                    });
                    let has_bnd = mapped_post.iter().any(|c| {
                        matches!(
                            *c,
                            Constraint::Ule { a, b } | Constraint::Ult { a, b }
                                if a == en && b == cl_m
                        )
                    });
                    if has_novf && has_bnd {
                        (Some(en), None, None)
                    } else if let Some((en2, novf, bnd)) =
                        prove_sum_no_overflow_and_ule(caller_dag, caller_ctx, m_off, m_len, cl_m)
                    {
                        (Some(en2), novf, bnd)
                    } else {
                        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                        continue;
                    }
                };
            let caller_off_node = match bind.const_sub_off {
                Some(0) => m_off,
                Some(c_off) => {
                    if let Some(mv) = caller_dag.const_of(m_off) {
                        if let Some(cov) = (c_off as u64).checked_add(mv) {
                            caller_dag.const_u64(cov)
                        } else {
                            caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                            continue;
                        }
                    } else {
                        let cn = caller_dag.const_u64(c_off as u64);
                        caller_dag.alu_val_cf(
                            Width::W64,
                            AluOp::Add,
                            cn,
                            m_off,
                            AbsFlagPub::Const(false),
                        )
                    }
                }
                None => {
                    let Some(dn) = bind.sub_off_node else {
                        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                        continue;
                    };
                    if sym_node_eq(caller_dag.nodes[m_off as usize], SymNode::Const(0)) {
                        dn
                    } else {
                        caller_dag.alu_val_cf(
                            Width::W64,
                            AluOp::Add,
                            dn,
                            m_off,
                            AbsFlagPub::Const(false),
                        )
                    }
                }
            };
            let mut already_covered = false;
            for spr in &out_prs {
                if spr.region_idx != hr {
                    continue;
                }
                let cn = caller_dag.nodes.len();
                let cs = caller_ctx.steps.len();
                let covered = prove_subrange_contained(
                    caller_dag,
                    caller_ctx,
                    caller_off_node,
                    m_len,
                    spr.off_node,
                    spr.len_node,
                )
                .is_some();
                caller_ctx.rollback_to(caller_dag, cs, cn);
                if covered {
                    already_covered = true;
                    break;
                }
            }
            if already_covered {
                caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
                continue;
            }
            transfers.push(M3ExitRangeTransfer {
                callee_pr_idx: pi as u8,
                caller_region_idx: hr,
                caller_off_node,
                caller_off_eq_step: None,
                caller_len_node: m_len,
                caller_len_eq_step: None,
                callee_end_node,
                callee_end_no_ovf_step,
                callee_end_bound_step,
            });
            out_prs.push(PubMemRange {
                region_idx: hr,
                off_node: caller_off_node,
                len_node: m_len,
            });
        }
        (transfers, out_prs)
    };

    let (exit_range_transfers, pri_prs) = transfer_list(
        caller_dag,
        caller_ctx,
        callee_exit_prs,
        pri_mapped_posts,
        &pri_surviving_prs,
    );
    let (alt_exit_range_transfers, alt_prs) = if callee_alt_exit_prs.is_empty() {
        (Vec::new(), Some(alt_surviving_prs))
    } else {
        let (t, p) = transfer_list(
            caller_dag,
            caller_ctx,
            callee_alt_exit_prs,
            alt_mapped_posts.unwrap_or(&[]),
            &alt_surviving_prs,
        );
        (t, Some(p))
    };

    Ok((
        OwnedCallReleaseCert {
            pre_releases,
            region_pub_binds,
            entry_range_binds,
            exit_range_transfers,
            ret_edge_ranges: Vec::new(),
            post_call_pub_range_ops: Vec::new(),
            alt_exit_range_transfers,
            alt_ret_edge_ranges: Vec::new(),
            alt_post_call_pub_range_ops: Vec::new(),
        },
        pri_prs,
        alt_prs,
    ))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExitCoord {
    Const(u64),
    FuncNode(u16),
    FuncNodeSubConst(u16, u64),
}

fn classify_exit_coord(dag: &SymDag, node: u16, entry_func_node_len: usize) -> Option<ExitCoord> {
    if let Some(c) = dag.const_of(node) {
        Some(ExitCoord::Const(c))
    } else if (node as usize) < entry_func_node_len {
        Some(ExitCoord::FuncNode(node))
    } else {
        None
    }
}

/// Infer callee `exit_pub_ranges` (expressible in `func_nodes`, including `BitwiseShiftMul`-normalized
/// `memset`/`memcpy` counts and exit variables) from `RetSite`s.
#[allow(clippy::too_many_arguments)]
pub(super) fn infer_secrecy_exit_pub_ranges(
    _fn_name: &str,
    entry_core: &SymCoreState,
    func_nodes: &mut Vec<SymNode>,
    entry_func_node_len: usize,
    num_func_vars: u16,
    exit_var_witnesses: &[Vec<u16>],
    regions: &[MemRegionSpec],
    ret_sites: &mut [super::RetSite],
    use_alt_for_ret: &[bool],
    filter_alt: bool,
) -> Vec<PubMemRange> {
    let active_indices: Vec<usize> = (0..ret_sites.len())
        .filter(|&ri| use_alt_for_ret[ri] == filter_alt)
        .collect();
    if active_indices.is_empty() {
        return Vec::new();
    }
    let exit_var_nodes: Vec<(u16, usize)> = (entry_func_node_len..func_nodes.len())
        .filter_map(|fn_i| match func_nodes[fn_i] {
            SymNode::Var(v) if v >= num_func_vars => {
                let wi = (v - num_func_vars) as usize;
                (wi < exit_var_witnesses.len()).then_some((fn_i as u16, wi))
            }
            _ => None,
        })
        .collect();
    let entry_var_nodes: Vec<u16> = (0..entry_func_node_len.min(func_nodes.len()))
        .filter_map(|fn_i| matches!(func_nodes[fn_i], SymNode::Var(_)).then_some(fn_i as u16))
        .collect();
    let entry_reg_consts: Vec<u64> = [REG_RCX, REG_RDX, REG_R8, REG_R9]
        .into_iter()
        .filter_map(|r| {
            let base = (r as usize) * 8;
            let mut val = 0u64;
            for k in 0..8 {
                let AbsByte::Const(b) = entry_core.regs[base + k] else {
                    return None;
                };
                val |= (b as u64) << (k * 8);
            }
            (val > 0 && val <= 1_048_576).then_some(val)
        })
        .collect();

    fn match_site_coord(
        rs: &mut super::RetSite,
        ri: usize,
        node: u16,
        coord: ExitCoord,
        entry_func_node_len: usize,
        exit_var_nodes: &[(u16, usize)],
        exit_var_witnesses: &[Vec<u16>],
    ) -> bool {
        match coord {
            ExitCoord::Const(c) => {
                if rs.dag.eval_ground_u64(node) == Some(c) {
                    return true;
                }
                let saved_n = rs.dag.nodes.len();
                let saved_s = rs.ctx.steps.len();
                let cn = rs.dag.const_u64(c);
                if rs.ctx.prove_eq(&mut rs.dag, node, cn).is_some() {
                    return true;
                }
                rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
                false
            }
            ExitCoord::FuncNode(fn_id) => {
                let target = if (fn_id as usize) < entry_func_node_len {
                    fn_id
                } else if let Some(&(_, wi)) = exit_var_nodes.iter().find(|&&(fid, _)| fid == fn_id)
                {
                    exit_var_witnesses[wi][ri]
                } else {
                    return false;
                };
                if node == target {
                    return true;
                }
                let saved_n = rs.dag.nodes.len();
                let saved_s = rs.ctx.steps.len();
                if rs.ctx.prove_eq(&mut rs.dag, node, target).is_some() {
                    return true;
                }
                rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
                false
            }
            ExitCoord::FuncNodeSubConst(fn_id, k) => {
                let target_base = if (fn_id as usize) < entry_func_node_len {
                    fn_id
                } else if let Some(&(_, wi)) = exit_var_nodes.iter().find(|&&(fid, _)| fid == fn_id)
                {
                    exit_var_witnesses[wi][ri]
                } else {
                    return false;
                };
                let saved_n = rs.dag.nodes.len();
                let saved_s = rs.ctx.steps.len();
                let c_k = rs.dag.const_u64(k);
                let sub_n = rs.dag.alu_val(Width::W64, AluOp::Sub, target_base, c_k);
                if node == sub_n || rs.ctx.prove_eq(&mut rs.dag, node, sub_n).is_some() {
                    return true;
                }
                rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
                false
            }
        }
    }

    fn collect_sub_lhs(
        dag: &SymDag,
        root: u16,
        max_depth: u8,
        entry_func_node_len: usize,
        const_cands: &mut Vec<u64>,
        fn_cands: &mut Vec<u16>,
    ) {
        let mut work = vec![(root, 0u8)];
        let mut seen = Vec::new();
        while let Some((n, d)) = work.pop() {
            if seen.contains(&n) {
                continue;
            }
            seen.push(n);
            let Some(sn) = dag.nodes.get(n as usize).copied() else {
                continue;
            };
            match sn {
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    a,
                    b,
                    ..
                } => {
                    if let Some(c) = dag.eval_ground_u64(a) {
                        if c > 0 && !const_cands.contains(&c) {
                            const_cands.push(c);
                        }
                    }
                    if (a as usize) < entry_func_node_len && !fn_cands.contains(&a) {
                        fn_cands.push(a);
                    }
                    if d < max_depth {
                        work.push((a, d + 1));
                        work.push((b, d + 1));
                    }
                }
                SymNode::AluVal { a, b, .. } | SymNode::MulLo { a, b, .. } if d < max_depth => {
                    work.push((a, d + 1));
                    work.push((b, d + 1));
                }
                SymNode::ShiftVal { a, .. } | SymNode::UnaryVal { a, .. } if d < max_depth => {
                    work.push((a, d + 1));
                }
                SymNode::AddrVal { base, index, .. } if d < max_depth => {
                    if let Some(ba) = base {
                        work.push((ba, d + 1));
                    }
                    if let Some(ix) = index {
                        work.push((ix, d + 1));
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
                } if d < max_depth => {
                    for b in [b0, b1, b2, b3, b4, b5, b6, b7] {
                        if let uws_x86_ct::symbolic::domain::AbsBytePub::SymByte {
                            node: bn, ..
                        } = b
                        {
                            work.push((bn, d + 1));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let infer_coord_on_first = |rs: &mut super::RetSite,
                                ri: usize,
                                r_idx: u8,
                                node: u16,
                                is_len: bool|
     -> Vec<ExitCoord> {
        let mut out = Vec::new();
        if let Some(c) = classify_exit_coord(&rs.dag, node, entry_func_node_len) {
            out.push(c);
        }
        if let Some(gv) = rs.dag.eval_ground_u64(node) {
            let c = ExitCoord::Const(gv);
            if !out.contains(&c) {
                out.push(c);
            }
        }
        let mut const_cands: Vec<u64> = Vec::new();
        let mut fn_cands: Vec<u16> = Vec::new();
        if !is_len {
            const_cands.push(0);
        } else {
            let rlen = regions[r_idx as usize].len_node;
            if (rlen as usize) < entry_func_node_len && !fn_cands.contains(&rlen) {
                fn_cands.push(rlen);
            }
            collect_sub_lhs(
                &rs.dag,
                node,
                6,
                entry_func_node_len,
                &mut const_cands,
                &mut fn_cands,
            );
            if rs.dag.const_of(node) == Some(0) {
                let c0_eqs: Vec<u16> = rs
                    .ctx
                    .steps
                    .iter()
                    .filter_map(|st| match st.out {
                        uws_x86_ct::symbolic::domain::Constraint::Eq { a, b }
                            if rs.dag.const_of(b) == Some(0) =>
                        {
                            Some(a)
                        }
                        uws_x86_ct::symbolic::domain::Constraint::Eq { a, b }
                            if rs.dag.const_of(a) == Some(0) =>
                        {
                            Some(b)
                        }
                        _ => None,
                    })
                    .collect();
                for cand_n in c0_eqs {
                    collect_sub_lhs(
                        &rs.dag,
                        cand_n,
                        3,
                        entry_func_node_len,
                        &mut const_cands,
                        &mut fn_cands,
                    );
                }
            }
            for &rc in &entry_reg_consts {
                if !const_cands.contains(&rc) {
                    const_cands.push(rc);
                }
            }
            for st in &rs.ctx.steps {
                if const_cands.len() >= 32 {
                    break;
                }
                if let uws_x86_ct::symbolic::domain::Constraint::Eq { a, b } = st.out {
                    for cand in [a, b] {
                        if let Some(c) = rs.dag.eval_ground_u64(cand) {
                            if c > 0 && c <= 1_048_576 && !const_cands.contains(&c) {
                                const_cands.push(c);
                            }
                        }
                    }
                }
            }
        }
        for &ev_fn in &entry_var_nodes {
            if !fn_cands.contains(&ev_fn) {
                fn_cands.push(ev_fn);
            }
        }
        for &(ex_fn, _) in &exit_var_nodes {
            if !fn_cands.contains(&ex_fn) {
                fn_cands.push(ex_fn);
            }
        }
        for c in const_cands {
            let ec = ExitCoord::Const(c);
            if !out.contains(&ec)
                && match_site_coord(
                    rs,
                    ri,
                    node,
                    ec,
                    entry_func_node_len,
                    &exit_var_nodes,
                    exit_var_witnesses,
                )
            {
                out.push(ec);
            }
        }
        for fn_id in fn_cands {
            let c = ExitCoord::FuncNode(fn_id);
            if !out.contains(&c)
                && match_site_coord(
                    rs,
                    ri,
                    node,
                    c,
                    entry_func_node_len,
                    &exit_var_nodes,
                    exit_var_witnesses,
                )
            {
                out.push(c);
            }
        }
        if is_len {
            let mut sub_k_cands: Vec<(u16, u64)> = Vec::new();
            let mut inspect_nodes = vec![node];
            for st in &rs.ctx.steps {
                if let uws_x86_ct::symbolic::domain::Constraint::Eq { a, b } = st.out {
                    if a == node && !inspect_nodes.contains(&b) {
                        inspect_nodes.push(b);
                    } else if b == node && !inspect_nodes.contains(&a) {
                        inspect_nodes.push(a);
                    }
                }
            }
            for nd in inspect_nodes {
                let Some(sn) = rs.dag.nodes.get(nd as usize).copied() else {
                    continue;
                };
                match sn {
                    SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    } => {
                        if let Some(k) = rs.dag.const_of(b) {
                            if k > 0 && k <= 65536 {
                                sub_k_cands.push((a, k));
                            }
                        }
                    }
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    } => {
                        if let Some(neg_k) = rs.dag.const_of(b) {
                            let k = 0u64.wrapping_sub(neg_k);
                            if k > 0 && k <= 65536 {
                                sub_k_cands.push((a, k));
                            }
                        }
                        if let Some(neg_k) = rs.dag.const_of(a) {
                            let k = 0u64.wrapping_sub(neg_k);
                            if k > 0 && k <= 65536 {
                                sub_k_cands.push((b, k));
                            }
                        }
                    }
                    SymNode::AddrVal {
                        base: Some(a),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    } => {
                        let k = 0u64.wrapping_sub(disp);
                        if k > 0 && k <= 65536 {
                            sub_k_cands.push((a, k));
                        }
                    }
                    _ => {}
                }
            }
            let cand_fn_ids: Vec<u16> = entry_var_nodes
                .iter()
                .copied()
                .chain(exit_var_nodes.iter().map(|&(fid, _)| fid))
                .collect();
            for (base_a, k) in sub_k_cands {
                for &fn_id in &cand_fn_ids {
                    let ec = ExitCoord::FuncNodeSubConst(fn_id, k);
                    if out.contains(&ec) {
                        continue;
                    }
                    let base_ok = match_site_coord(
                        rs,
                        ri,
                        base_a,
                        ExitCoord::FuncNode(fn_id),
                        entry_func_node_len,
                        &exit_var_nodes,
                        exit_var_witnesses,
                    );
                    if (base_ok
                        || match_site_coord(
                            rs,
                            ri,
                            node,
                            ec,
                            entry_func_node_len,
                            &exit_var_nodes,
                            exit_var_witnesses,
                        ))
                        && match_site_coord(
                            rs,
                            ri,
                            node,
                            ec,
                            entry_func_node_len,
                            &exit_var_nodes,
                            exit_var_witnesses,
                        )
                    {
                        out.push(ec);
                    }
                }
            }
        }
        out
    };

    let mut cands: Vec<(u8, ExitCoord, ExitCoord)> = Vec::new();
    for &cand_ri in &active_indices {
        let site_prs = ret_sites[cand_ri].post_ret_pub_ranges.clone();
        for pr in site_prs {
            if (pr.region_idx as usize) >= regions.len()
                || matches!(
                    regions[pr.region_idx as usize].kind,
                    uws_x86_ct::symbolic::domain::RegionKind::StackFrame
                        | uws_x86_ct::symbolic::domain::RegionKind::StackRetAddr { .. }
                )
            {
                continue;
            }
            let off_cands = infer_coord_on_first(
                &mut ret_sites[cand_ri],
                cand_ri,
                pr.region_idx,
                pr.off_node,
                false,
            );
            let len_cands = infer_coord_on_first(
                &mut ret_sites[cand_ri],
                cand_ri,
                pr.region_idx,
                pr.len_node,
                true,
            );
            for &oc in &off_cands {
                for &lc in &len_cands {
                    if !cands.contains(&(pr.region_idx, oc, lc)) {
                        cands.push((pr.region_idx, oc, lc));
                    }
                }
            }
        }
    }

    let mut exit_prs: Vec<PubMemRange> = Vec::new();
    let resolve_coord = |fn_nodes: &mut Vec<SymNode>, coord: ExitCoord| -> Option<u16> {
        match coord {
            ExitCoord::FuncNode(n) => Some(n),
            ExitCoord::Const(c) => {
                if let Some(pos) = fn_nodes
                    .iter()
                    .position(|n| sym_node_eq(*n, SymNode::Const(c)))
                {
                    return Some(pos as u16);
                }
                if fn_nodes.len() + 4 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES {
                    return None;
                }
                let id = fn_nodes.len() as u16;
                fn_nodes.push(SymNode::Const(c));
                Some(id)
            }
            ExitCoord::FuncNodeSubConst(fn_id, k) => {
                let c_k = if let Some(pos) = fn_nodes
                    .iter()
                    .position(|n| sym_node_eq(*n, SymNode::Const(k)))
                {
                    pos as u16
                } else {
                    if fn_nodes.len() + 6 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES {
                        return None;
                    }
                    let id = fn_nodes.len() as u16;
                    fn_nodes.push(SymNode::Const(k));
                    id
                };
                let sub_node = SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: fn_id,
                    b: c_k,
                    cf_in: AbsFlagPub::Const(false),
                };
                if let Some(pos) = fn_nodes.iter().position(|n| sym_node_eq(*n, sub_node)) {
                    return Some(pos as u16);
                }
                if fn_nodes.len() + 4 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES {
                    return None;
                }
                let id = fn_nodes.len() as u16;
                fn_nodes.push(sub_node);
                Some(id)
            }
        }
    };

    let resolve_site_coord = |rs: &mut super::RetSite,
                              ri: usize,
                              coord: ExitCoord|
     -> Option<u16> {
        match coord {
            ExitCoord::Const(c) => Some(rs.dag.const_u64(c)),
            ExitCoord::FuncNode(fn_id) => {
                if (fn_id as usize) < entry_func_node_len {
                    Some(fn_id)
                } else if let Some(&(_, wi)) = exit_var_nodes.iter().find(|&&(fid, _)| fid == fn_id)
                {
                    Some(exit_var_witnesses[wi][ri])
                } else {
                    None
                }
            }
            ExitCoord::FuncNodeSubConst(fn_id, k) => {
                let target_base = if (fn_id as usize) < entry_func_node_len {
                    fn_id
                } else if let Some(&(_, wi)) = exit_var_nodes.iter().find(|&&(fid, _)| fid == fn_id)
                {
                    exit_var_witnesses[wi][ri]
                } else {
                    return None;
                };
                let c_k = rs.dag.const_u64(k);
                Some(rs.dag.alu_val(Width::W64, AluOp::Sub, target_base, c_k))
            }
        }
    };

    for (r_idx, off_c, len_c) in cands {
        let allow_subrange_fallback = off_c == ExitCoord::Const(0);
        let all_cover = active_indices.iter().all(|&ri| {
            let n_prs = ret_sites[ri].post_ret_pub_ranges.len();
            let exact_hit = (0..n_prs).any(|pi| {
                let pr = ret_sites[ri].post_ret_pub_ranges[pi];
                pr.region_idx == r_idx
                    && match_site_coord(
                        &mut ret_sites[ri],
                        ri,
                        pr.off_node,
                        off_c,
                        entry_func_node_len,
                        &exit_var_nodes,
                        exit_var_witnesses,
                    )
                    && match_site_coord(
                        &mut ret_sites[ri],
                        ri,
                        pr.len_node,
                        len_c,
                        entry_func_node_len,
                        &exit_var_nodes,
                        exit_var_witnesses,
                    )
            });
            if exact_hit {
                return true;
            }
            if !allow_subrange_fallback {
                return false;
            }
            let rs = &mut ret_sites[ri];
            let saved_n = rs.dag.nodes.len();
            let saved_s = rs.ctx.steps.len();
            let contained = if let (Some(site_off), Some(site_len)) = (
                resolve_site_coord(rs, ri, off_c),
                resolve_site_coord(rs, ri, len_c),
            ) {
                (0..n_prs).any(|pi| {
                    let pr = rs.post_ret_pub_ranges[pi];
                    if pr.region_idx != r_idx {
                        return false;
                    }
                    let sn = rs.dag.nodes.len();
                    let ss = rs.ctx.steps.len();
                    let ok = prove_subrange_contained(
                        &mut rs.dag,
                        &mut rs.ctx,
                        site_off,
                        site_len,
                        pr.off_node,
                        pr.len_node,
                    )
                    .is_some();
                    rs.ctx.rollback_to(&mut rs.dag, ss, sn);
                    ok
                })
            } else {
                false
            };
            rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
            contained
        });
        if all_cover {
            if exit_prs.len() >= MAX_PUB_RANGES {
                break;
            }
            if matches!(off_c, ExitCoord::FuncNode(fid) if (fid as usize) >= entry_func_node_len) {
                if let Some(len_n_only) = resolve_coord(func_nodes, len_c) {
                    let already_zero = exit_prs.iter().any(|p| {
                        p.region_idx == r_idx
                            && sym_node_eq(func_nodes[p.off_node as usize], SymNode::Const(0))
                            && p.len_node == len_n_only
                    });
                    if already_zero {
                        continue;
                    }
                }
            }
            if let (Some(off_n), Some(len_n)) = (
                resolve_coord(func_nodes, off_c),
                resolve_coord(func_nodes, len_c),
            ) {
                if !exit_prs
                    .iter()
                    .any(|p| p.region_idx == r_idx && p.off_node == off_n && p.len_node == len_n)
                {
                    exit_prs.push(PubMemRange {
                        region_idx: r_idx,
                        off_node: off_n,
                        len_node: len_n,
                    });
                }
            }
        }
    }
    exit_prs
}

/// Infer `entry_untouched_regions` per block and `alt_exit_untouched_regions` for `func` by a
/// monotone greatest fixed-point pass matching `crates/x86-ct/src/symbolic/{cert,step,term,call}.rs`.
/// When `target_alt_mask` is `Some(req)`, verifies `(req & !valid_mask) == 0` and `(inferred & req) == req`,
/// returning `Err` otherwise.
pub fn compute_secrecy_untouched_masks(
    func: &OwnedFuncCert,
    m3_func: &mut OwnedFuncReleaseCert,
    callees: &[OwnedCertifiedFunc],
    target_alt_mask: Option<u64>,
    code_base: u64,
    code: &[u8],
) -> Result<(), String> {
    let has_hlt_irq = func
        .blocks
        .iter()
        .any(|b| matches!(&b.term, OwnedTermCert::Hlt(hc) if hc.irq.is_some()));
    if func.alt_exit.is_none() || target_alt_mask == Some(0) || has_hlt_irq {
        m3_func.alt_exit_untouched_regions = 0;
        for mb in &mut m3_func.blocks {
            mb.entry_untouched_regions = 0;
        }
        return Ok(());
    }

    let mut valid_mask: u64 = 0;
    for (r, reg) in func.regions.iter().enumerate().take(64) {
        if matches!(reg.kind, RegionKind::BufferRw) && !reg.is_dma {
            valid_mask |= 1u64 << r;
        }
    }
    if let Some(req) = target_alt_mask {
        if (req & !valid_mask) != 0 {
            return Err(format!(
                "{}: requested alt_exit_untouched_regions {req:#x} has invalid/non-BufferRw/DMA bits (valid={valid_mask:#x})",
                func.name
            ));
        }
    }

    let nb = func.blocks.len();
    let mut body_clear = vec![0u64; nb];
    let mut edges: Vec<Vec<(usize, u64)>> = vec![Vec::new(); nb];

    for (bi, blk) in func.blocks.iter().enumerate() {
        let mut rip = blk.entry_core.rip;
        let mut bc = 0u64;
        for hint in &blk.inst_hints {
            let (inst, len) = super::cert_emit::decode_at_rip(code_base, code, rip)?;
            if let Some(wr) = m3_written_region_exec(inst, hint) {
                if (wr as usize) < 64 {
                    bc |= 1u64 << wr;
                }
            }
            rip = rip.wrapping_add(len as u64);
        }

        match &blk.term {
            OwnedTermCert::Jmp(edge) => {
                edges[bi].push((edge.target_block as usize, 0));
            }
            OwnedTermCert::Jcc {
                taken_edge,
                not_taken_edge,
                ..
            } => {
                if let Some(e) = taken_edge {
                    edges[bi].push((e.target_block as usize, 0));
                }
                if let Some(e) = not_taken_edge {
                    edges[bi].push((e.target_block as usize, 0));
                }
            }
            OwnedTermCert::Hlt(hc) => {
                edges[bi].push((hc.stay_edge.target_block as usize, 0));
            }
            OwnedTermCert::Fallthrough { last_hint, edge } => {
                let (inst, _) = super::cert_emit::decode_at_rip(code_base, code, rip)?;
                if let Some(wr) = m3_written_region_exec(inst, last_hint) {
                    if (wr as usize) < 64 {
                        bc |= 1u64 << wr;
                    }
                }
                edges[bi].push((edge.target_block as usize, 0));
            }
            OwnedTermCert::Rep(rc) => {
                if let Some(de) = &rc.done_edge {
                    edges[bi].push((de.target_block as usize, 0));
                }
                if let Some(le) = &rc.loop_edge {
                    let (inst, _) = super::cert_emit::decode_at_rip(code_base, code, rip)?;
                    let mut ec = 0u64;
                    if matches!(inst, X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }) {
                        if let Some(mc) = rc.dst_mem {
                            if (mc.region_idx as usize) < 64 {
                                ec |= 1u64 << mc.region_idx;
                            }
                        }
                    }
                    edges[bi].push((le.target_block as usize, ec));
                }
            }
            OwnedTermCert::Call(cc) => {
                let push_clear = if (cc.push_mem.region_idx as usize) < 64 {
                    1u64 << cc.push_mem.region_idx
                } else {
                    0
                };
                let cidx = cc.callee_idx as usize;
                let callee = &callees[cidx].base;
                let m3_callee = callees[cidx].release.as_ref().ok_or_else(|| {
                    format!(
                        "compute_secrecy_untouched_masks: missing M3 release overlay for callee[{cidx}] `{}`",
                        callee.name
                    )
                })?;

                let mut pri_clear = push_clear;
                for (cr, c_reg) in callee.regions.iter().enumerate() {
                    if region_is_writable_exec(c_reg.kind) {
                        let hr = cc.region_binds[cr].caller_region_idx as usize;
                        if hr < 64 {
                            pri_clear |= 1u64 << hr;
                        }
                    }
                }
                edges[bi].push((cc.ret_edge.target_block as usize, pri_clear));

                if let Some(alt) = &cc.alt_ret {
                    let mut alt_clear = push_clear;
                    let callee_alt_u = m3_callee.alt_exit_untouched_regions;
                    for (cr, c_reg) in callee.regions.iter().enumerate() {
                        let is_untouched = cr < 64 && ((callee_alt_u >> cr) & 1) != 0;
                        if region_is_writable_exec(c_reg.kind) && !is_untouched {
                            let hr = cc.region_binds[cr].caller_region_idx as usize;
                            if hr < 64 {
                                alt_clear |= 1u64 << hr;
                            }
                        }
                    }
                    edges[bi].push((alt.ret_edge.target_block as usize, alt_clear));
                }
            }
            OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_) | OwnedTermCert::Ud2Unreachable(_) => {}
        }
        body_clear[bi] = bc;
    }

    let mut entry_mask = vec![valid_mask; nb];
    loop {
        let mut changed = false;
        for bi in 0..nb {
            let out_b = entry_mask[bi] & !body_clear[bi];
            for &(tb, ec) in &edges[bi] {
                let next = entry_mask[tb] & out_b & !ec;
                if next != entry_mask[tb] {
                    entry_mask[tb] = next;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut saw_alt_ret = false;
    let mut inferred_alt = valid_mask;
    for (bi, blk) in func.blocks.iter().enumerate() {
        if let OwnedTermCert::Ret(rc) = &blk.term {
            if rc.use_alt_exit {
                saw_alt_ret = true;
                inferred_alt &= entry_mask[bi] & !body_clear[bi];
            }
        }
    }
    if !saw_alt_ret {
        inferred_alt = 0;
    }

    let final_alt = if let Some(req) = target_alt_mask {
        if (inferred_alt & req) != req {
            return Err(format!(
                "{}: alt_exit_untouched_regions contract {req:#x} violated by CFG writes (inferred={inferred_alt:#x})",
                func.name
            ));
        }
        req
    } else {
        inferred_alt
    };

    m3_func.alt_exit_untouched_regions = final_alt;
    for (bi, mb) in m3_func.blocks.iter_mut().enumerate() {
        mb.entry_untouched_regions = entry_mask[bi] & final_alt;
    }
    Ok(())
}
