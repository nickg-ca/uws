//! Callee certificate caching, entry-shape indexing, and structural subsumption.

use super::join::{
    embed_nodes_into_dag, prove_abs_byte_embed_subsumes, prove_abs_flag_embed_subsumes,
    prove_constraint_in_ctx,
};
use super::{BundleBuilder, RegionRefinement};
use std::collections::HashMap;
use uws_ct_dag::dag::{ProofCtx, REG_RSP, SymDag, raw_word_node_w64, raw_word_node_w64_from_word};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::cert::CalleeRegionBind;
use uws_x86_ct::symbolic::cert::PubMemRange;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsWord, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
    RegionValInv, SymNode, TrackedMemByte, check_node_embedding, map_constraint_exec,
};
use uws_x86_ct::symbolic::step::SymCoreState;

pub fn rebuild_shape_key_with_regions(
    shape_key: &str,
    regions: &[MemRegionSpec],
) -> Option<String> {
    let regs_pos = shape_key.find(";regs=")?;
    let invs_rel = shape_key[regs_pos..].find(";invs=")?;
    let invs_pos = regs_pos + invs_rel;
    Some(format!(
        "{};regs={:?}{}",
        &shape_key[..regs_pos],
        regions,
        &shape_key[invs_pos..]
    ))
}

impl<'a> BundleBuilder<'a> {
    pub(super) fn record_callee_cache(
        &mut self,
        target: u64,
        sig_key: String,
        shape_key: Option<String>,
        idx: usize,
    ) {
        if self.m3.is_some() {
            let mut valid_mask: u64 = 0;
            if let Some(cert) = self.postorder_callees.get_mut(idx) {
                for (r, reg) in cert.base.regions.iter().enumerate().take(64) {
                    if matches!(reg.kind, RegionKind::BufferRw) && !reg.is_dma {
                        valid_mask |= 1u64 << r;
                    }
                }
                if let Some(ref mut m3_cert) = cert.release {
                    m3_cert.alt_exit_untouched_regions &= valid_mask;
                    for mb in &mut m3_cert.blocks {
                        mb.entry_untouched_regions &= valid_mask;
                    }
                } else {
                    panic!(
                        "M3 mode missing release overlay on OwnedCertifiedFunc for target 0x{target:x} idx={idx}"
                    );
                }
            }
        }
        self.callee_cache.insert((target, sig_key), idx);
        if let Some(sk) = shape_key {
            let entry = self.callee_by_entry_shape.entry((target, sk)).or_default();
            if !entry.contains(&idx) {
                entry.push(idx);
            }
        }
        let by_tgt = self.callee_by_target.entry(target).or_default();
        if !by_tgt.contains(&idx) {
            by_tgt.push(idx);
        }
        if let Some(cert) = self.postorder_callees.get(idx).map(|c| &c.base) {
            if matches!(
                cert.regions.first().map(|r| r.default_class),
                Some(RegionDefault::PubUnknown)
            ) {
                let mut m = 0u16;
                for r in [3u8, 5, 6, 7, 12, 13, 14, 15] {
                    if matches!(
                        cert.entry_core.regs[(r as usize) * 8],
                        AbsByte::PubExpr { .. }
                    ) {
                        m |= 1u16 << r;
                    }
                }
                let masks = self.target_vcs_masks.entry(target).or_default();
                if !masks.contains(&m) {
                    masks.push(m);
                }
            }
        }
    }

    pub(super) fn record_target_refinement(
        &mut self,
        target: u64,
        cert_blocks: usize,
        refs: &[RegionRefinement],
    ) {
        // Avoid polluting `target_refinements` with tiny early-return fast-path certs
        // (e.g. `handle_frame_https` with `rx_len < 14` returning in 4 blocks) when a full
        // multi-block certificate for this target already exists.
        if cert_blocks < 16
            && self.callee_by_target.get(&target).is_some_and(|v| {
                v.iter()
                    .any(|&i| self.postorder_callees[i].base.blocks.len() >= 32)
            })
        {
            return;
        }
        let list = self.target_refinements.entry(target).or_default();
        if !list.iter().any(|r| r.as_slice() == refs) {
            list.push(refs.to_vec());
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lookup_callee_cache_subsumed(
        &self,
        target: u64,
        sig_key: &str,
        shape_key: &str,
        c_regions: &[MemRegionSpec],
        var_subst: &[u16],
        entry_pub_ranges: &[PubMemRange],
        caller_dag: &mut SymDag,
        caller_ctx: &mut ProofCtx,
    ) -> Option<usize> {
        if let Some(&idx) = self.callee_cache.get(&(target, sig_key.to_string())) {
            return Some(idx);
        }
        let cands = self
            .callee_by_entry_shape
            .get(&(target, shape_key.to_string()))?;
        for &cand_idx in cands {
            if self.m3.is_some()
                && !self
                    .postorder_callees
                    .get(cand_idx)
                    .and_then(|c| c.release.as_ref())
                    .is_some_and(|m| m.entry_pub_ranges == entry_pub_ranges)
            {
                continue;
            }
            let cached = &self.postorder_callees[cand_idx].base;
            if cached.num_func_vars as usize != var_subst.len() {
                continue;
            }
            if cached.alt_exit.is_some() && cached.blocks.len() < 16 {
                continue;
            }
            if cached.regions.len() != c_regions.len()
                || !cached
                    .regions
                    .iter()
                    .zip(c_regions.iter())
                    .all(|(a, b)| a.kind == b.kind && a.default_class == b.default_class)
            {
                continue;
            }
            let (s_chk, n_chk) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let efn = cached.entry_func_node_len as usize;
            let Ok(node_map) = embed_nodes_into_dag(&cached.func_nodes, efn, var_subst, caller_dag)
            else {
                caller_ctx.rollback_to(caller_dag, s_chk, n_chk);
                continue;
            };
            if !check_node_embedding(
                &cached.func_nodes,
                efn,
                cached.num_func_vars,
                &caller_dag.nodes,
                caller_dag.num_vars,
                var_subst,
                &node_map,
            ) {
                caller_ctx.rollback_to(caller_dag, s_chk, n_chk);
                continue;
            }
            let mut all_ok = true;
            'pre: for pass in 0..3 {
                for pc in &cached.preconditions {
                    let mc = map_constraint_exec(*pc, &node_map);
                    let is_sub_node = |nodes: &[SymNode], n: u16| {
                        matches!(
                            nodes.get(n as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                ..
                            })
                        )
                    };
                    let cls = match (*pc, mc) {
                        (Constraint::Ult { .. }, _) => 1u8,
                        (Constraint::Ule { a, b }, Constraint::Ule { a: ma, b: mb })
                            if is_sub_node(&cached.func_nodes, a)
                                || is_sub_node(&cached.func_nodes, b)
                                || is_sub_node(&caller_dag.nodes, ma)
                                || is_sub_node(&caller_dag.nodes, mb) =>
                        {
                            2u8
                        }
                        _ => 0u8,
                    };
                    if cls != pass {
                        continue;
                    }
                    let ok = prove_constraint_in_ctx(caller_dag, caller_ctx, mc)
                        .or_else(|| match mc {
                            Constraint::Ule { a, b } => {
                                caller_ctx.prove_ule_depth(caller_dag, a, b, 2).or_else(|| {
                                    if matches!(
                                        caller_dag.nodes.get(b as usize),
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            ..
                                        })
                                    ) {
                                        let (nb, eq_opt) = caller_ctx.normalize_node(caller_dag, b);
                                        caller_ctx.prove_ule_depth(caller_dag, a, b, 3).or_else(
                                            || {
                                                let eq_b_nb = eq_opt?;
                                                if nb == b {
                                                    return None;
                                                }
                                                let u_nb = caller_ctx
                                                    .prove_ule_depth(caller_dag, a, nb, 3)?;
                                                let _ = eq_b_nb;
                                                let eq_nb_b =
                                                    caller_ctx.prove_eq(caller_dag, nb, b)?;
                                                caller_ctx.try_emit(
                                                    caller_dag,
                                                    Constraint::Ule { a, b },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_nb,
                                                        eq_idx: eq_nb_b,
                                                    },
                                                )
                                            },
                                        )
                                    } else {
                                        None
                                    }
                                })
                            }
                            Constraint::Ult { a, b } => caller_ctx.prove_ult(caller_dag, a, b),
                            _ => None,
                        })
                        .is_some();
                    if !ok {
                        all_ok = false;
                        break 'pre;
                    }
                }
            }
            if all_ok {
                return Some(cand_idx);
            }
            caller_ctx.rollback_to(caller_dag, s_chk, n_chk);
        }
        None
    }

    /// Structural callee-cache subsumption: tries every already-certified `FuncCert` for `target`
    /// (independent of exact `shape_key`), binding its `num_func_vars` structurally against the
    /// caller's regions, registers, and overrides (e.g. matching a cached cert's `Var` arg/cap
    /// against a caller's `Const`, ignoring extra caller overrides, clamping constant region lengths,
    /// and tolerating dead callee-saved registers). Returns `(var_subst, region_binds, cand_idx)`
    /// only after verifying all embedding, precondition, entry-reg, entry-flag, and entry-override
    /// obligations in `caller_ctx`.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub(super) fn try_subsume_cached_callee(
        &self,
        target: u64,
        is_chkstk: bool,
        s_hr: u8,
        c_off_ret: u32,
        caller_stack_len: u64,
        max_arg_win: u64,
        ret_addr_const_node: u16,
        caller_regions: &[MemRegionSpec],
        caller_region_invs_snap: &[RegionValInv],
        caller_dead_after_call: &[bool; 16],
        post_push_core: &SymCoreState,
        post_push_ovs: &[TrackedMemByte],
        post_push_ov_map: &HashMap<(u8, u32), AbsByte>,
        pass1_c_dag: &SymDag,
        pass1_var_subst: &[u16],
        pass1_c_regions: &[MemRegionSpec],
        pass1_c_region_invs: &[RegionValInv],
        pass1_region_binds: &[CalleeRegionBind],
        pass1_entry_pub_ranges: &[PubMemRange],
        caller_dag: &mut SymDag,
        caller_ctx: &mut ProofCtx,
    ) -> Option<(Vec<u16>, Vec<CalleeRegionBind>, usize)> {
        if self.m3.is_some() && !pass1_entry_pub_ranges.is_empty() {
            return None;
        }
        let cands = self.callee_by_target.get(&target)?;
        let k_regs = pass1_c_regions.len();
        if k_regs < 3 || pass1_region_binds.len() != k_regs {
            return None;
        }
        let caller_stack_reg = caller_regions[s_hr as usize];
        let pass1_budget = pass1_c_dag.const_of(pass1_c_regions[0].len_node)?;
        let c_off_args = c_off_ret + 8;

        let flag_compat = |cf: AbsFlag, hf: AbsFlag| -> bool {
            match (cf, hf) {
                (AbsFlag::Secret, _) => true,
                (_, AbsFlag::Secret) => false,
                (AbsFlag::Const(a), AbsFlag::Const(b)) => a == b,
                _ => true,
            }
        };

        'cand: for &cand_idx in cands.iter().rev().take(16) {
            if self.m3.is_some()
                && self
                    .postorder_callees
                    .get(cand_idx)
                    .and_then(|c| c.release.as_ref())
                    .is_some_and(|m| !m.entry_pub_ranges.is_empty())
            {
                continue;
            }
            let cached = &self.postorder_callees[cand_idx].base;
            if cached.alt_exit.is_some() && cached.blocks.len() < 16 {
                continue;
            }
            if cached.regions.len() != k_regs {
                continue;
            }
            let cf = cached.entry_core.flags;
            let hf = post_push_core.flags;
            if !flag_compat(cf.cf, hf.cf)
                || !flag_compat(cf.pf, hf.pf)
                || !flag_compat(cf.af, hf.af)
                || !flag_compat(cf.zf, hf.zf)
                || !flag_compat(cf.sf, hf.sf)
                || !flag_compat(cf.of, hf.of)
                || !flag_compat(cf.df, hf.df)
                || !flag_compat(cf.if_flag, hf.if_flag)
            {
                continue;
            }
            // Do not reuse a cached cert that clobbers a live caller-saved register to `Secret`.
            if !is_chkstk {
                for r in [3usize, 5, 6, 7, 12, 13, 14, 15] {
                    if !caller_dead_after_call[r]
                        && (0..8)
                            .any(|k| !matches!(post_push_core.regs[r * 8 + k], AbsByte::Secret))
                        && (0..8)
                            .any(|k| matches!(cached.exit_core.regs[r * 8 + k], AbsByte::Secret))
                    {
                        continue 'cand;
                    }
                }
            }
            let Some(&SymNode::Const(cached_budget)) =
                cached.func_nodes.get(cached.regions[0].len_node as usize)
            else {
                continue;
            };
            if cached_budget > (c_off_ret as u64) {
                continue;
            }
            let Some(&SymNode::Const(cached_arg_win)) =
                cached.func_nodes.get(cached.regions[2].len_node as usize)
            else {
                continue;
            };
            if cached_arg_win > max_arg_win
                || (c_off_args as u64).saturating_add(cached_arg_win) > caller_stack_len
            {
                continue;
            }
            if cached.regions[0].default_class != pass1_c_regions[0].default_class
                || cached.regions[2].default_class != pass1_c_regions[2].default_class
            {
                continue;
            }
            if !cached
                .region_invs
                .iter()
                .all(|ci| pass1_c_region_invs.contains(ci))
            {
                continue;
            }
            // Fast region compatibility + override region const_sub_off check.
            for r in 3..k_regs {
                let cr = cached.regions[r];
                let pr = pass1_c_regions[r];
                if cr.is_sink != pr.is_sink
                    || cr.is_dma != pr.is_dma
                    || cr.default_class != pr.default_class
                {
                    continue 'cand;
                }
                let kind_ok = cr.kind == pr.kind
                    || (matches!(pr.kind, RegionKind::BufferRw)
                        && matches!(cr.kind, RegionKind::StackArgRo | RegionKind::SecretRo))
                    || (matches!(pr.kind, RegionKind::StackArgRo)
                        && matches!(cr.kind, RegionKind::SecretRo));
                if !kind_ok {
                    continue 'cand;
                }
                // Guard against clobbering caller's adjacent stack slots / invariants when a cached
                // `BufferRw` region is wider than known tight writes (or known read-only) for `(target, k_regs, r)`.
                if matches!(cr.kind, RegionKind::BufferRw) {
                    if self.m3.is_some() {
                        if let Some(&SymNode::Const(cl)) =
                            cached.func_nodes.get(cr.len_node as usize)
                        {
                            let truncates_pr = pass1_entry_pub_ranges.iter().any(|epr| {
                                epr.region_idx as usize == r
                                    && pass1_c_dag
                                        .eval_ground_u64(epr.off_node)
                                        .zip(pass1_c_dag.eval_ground_u64(epr.len_node))
                                        .is_some_and(|(eo, el)| eo.saturating_add(el) > cl)
                            });
                            if truncates_pr {
                                continue 'cand;
                            }
                        }
                    }
                    let bind = pass1_region_binds[r];
                    let hr = bind.caller_region_idx;
                    let c_const_len = match cached.func_nodes.get(cr.len_node as usize) {
                        Some(&SymNode::Const(c)) => Some(c),
                        _ => pass1_c_dag.const_of(pr.len_node).or_else(|| {
                            match pass1_c_dag.nodes.get(pr.len_node as usize) {
                                Some(&SymNode::Var(v)) => {
                                    caller_dag.const_of(pass1_var_subst[v as usize])
                                }
                                _ => None,
                            }
                        }),
                    };
                    let known_ro = self.target_refinements.get(&target).is_some_and(|list| {
                        list.iter().any(|rs| rs.len() == k_regs && !rs[r].written)
                    });
                    // Never bind a `Var`-len (or unknown-tightness `Const`-len) `BufferRw` cached
                    // cert onto `s_hr` (`StackFrame`) when caller stack spills or invariants live
                    // above `c_off` inside `[c_off, c_off + c_const_len)` outside `cached.entry_overrides`.
                    let needs_stack_spill_guard = hr == s_hr
                        && (matches!(
                            cached.func_nodes.get(cr.len_node as usize),
                            Some(SymNode::Var(_))
                        ) || self
                            .target_written_tight
                            .get(&(target, k_regs, r))
                            .is_none_or(|o| o.is_none()));
                    if needs_stack_spill_guard {
                        if let Some(c_off) = bind.const_sub_off {
                            let hi = c_const_len
                                .map_or(u64::MAX, |cl| (c_off as u64).saturating_add(cl));
                            let has_stack_spill = post_push_ovs.iter().any(|ov| {
                                ov.region_idx == hr
                                    && ov.off > c_off
                                    && (ov.off as u64) < hi
                                    && !cached.entry_overrides.iter().any(|cov| {
                                        cov.region_idx == (r as u8) && c_off + cov.off == ov.off
                                    })
                            }) || caller_region_invs_snap.iter().any(|inv| {
                                inv.region_idx == hr
                                    && (inv.end_off as u64) > (c_off as u64)
                                    && (inv.start_off as u64) < hi
                            });
                            if has_stack_spill {
                                continue 'cand;
                            }
                        }
                    }
                    let tight_opt = if known_ro {
                        Some(0u64)
                    } else {
                        self.target_written_tight
                            .get(&(target, k_regs, r))
                            .and_then(|&o| o)
                            .or_else(|| {
                                self.target_refinements.get(&target).and_then(|list| {
                                    list.iter()
                                        .filter(|rs| rs.len() == k_regs)
                                        .filter_map(|rs| rs[r].tight_len)
                                        .min()
                                })
                            })
                    };
                    if let Some(tight) = tight_opt {
                        if c_const_len.is_none_or(|cl| cl > tight) {
                            let clobbers = if let Some(c_off) = bind.const_sub_off {
                                let lo = (c_off as u64).saturating_add(tight);
                                let hi = c_const_len
                                    .map_or(u64::MAX, |cl| (c_off as u64).saturating_add(cl));
                                caller_region_invs_snap.iter().any(|inv| {
                                    inv.region_idx == hr
                                        && (inv.end_off as u64) > lo
                                        && (inv.start_off as u64) < hi
                                }) || post_push_ovs.iter().any(|ov| {
                                    ov.region_idx == hr
                                        && (ov.off as u64) >= lo
                                        && (ov.off as u64) < hi
                                })
                            } else {
                                caller_region_invs_snap
                                    .iter()
                                    .any(|inv| inv.region_idx == hr)
                                    || post_push_ovs.iter().any(|ov| ov.region_idx == hr)
                            };
                            if clobbers {
                                continue 'cand;
                            }
                        }
                    }
                }
            }
            // Fast check that every override region in `cached` has `const_sub_off` and compatible const bytes.
            for cov in &cached.entry_overrides {
                if matches!(cov.val, AbsByte::Secret) {
                    continue;
                }
                let Some(bind) = pass1_region_binds.get(cov.region_idx as usize) else {
                    continue 'cand;
                };
                let Some(c_off) = bind.const_sub_off else {
                    continue 'cand;
                };
                let caller_b = post_push_ov_map
                    .get(&(bind.caller_region_idx, c_off + cov.off))
                    .copied()
                    .unwrap_or(AbsByte::Secret);
                match (cov.val, caller_b) {
                    (_, AbsByte::Secret) => continue 'cand,
                    (AbsByte::Const(a), AbsByte::Const(b)) if a != b => continue 'cand,
                    (AbsByte::Param(a), AbsByte::Param(b)) if a != b => continue 'cand,
                    _ => {}
                }
            }
            // Fast register byte compatibility check.
            for ri in 0..128usize {
                let cb = cached.entry_core.regs[ri];
                let hb = post_push_core.regs[ri];
                match (cb, hb) {
                    (AbsByte::Secret, _) => {}
                    (AbsByte::Param(slot), _) if (slot as usize) == ri => {}
                    (AbsByte::Param(_), _) => continue 'cand,
                    (_, AbsByte::Secret) => continue 'cand,
                    (AbsByte::Const(a), AbsByte::Const(b)) if a != b => continue 'cand,
                    _ => {}
                }
            }

            let (s0, n0) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let mut cand_binds = pass1_region_binds.to_vec();
            let mut subst: Vec<Option<u16>> = vec![None; cached.num_func_vars as usize];

            let bind_var = |subst: &mut [Option<u16>],
                            caller_dag: &mut SymDag,
                            caller_ctx: &mut ProofCtx,
                            v: u16,
                            caller_n: u16|
             -> bool {
                let idx = v as usize;
                if idx >= subst.len() {
                    return false;
                }
                match subst[idx] {
                    None => {
                        subst[idx] = Some(caller_n);
                        true
                    }
                    Some(prev) => {
                        prev == caller_n
                            || caller_ctx.prove_eq(caller_dag, prev, caller_n).is_some()
                    }
                }
            };

            let match_node = |subst: &mut [Option<u16>],
                              caller_dag: &mut SymDag,
                              caller_ctx: &mut ProofCtx,
                              cn: u16,
                              caller_n: u16|
             -> bool {
                match cached.func_nodes.get(cn as usize).copied() {
                    Some(SymNode::Var(v)) => bind_var(subst, caller_dag, caller_ctx, v, caller_n),
                    Some(SymNode::Const(c)) => {
                        if caller_dag.eval_ground_u64(caller_n) == Some(c) {
                            true
                        } else {
                            let cn_c = caller_dag.const_u64(c);
                            caller_ctx.prove_eq(caller_dag, caller_n, cn_c).is_some()
                        }
                    }
                    Some(SymNode::AddrVal {
                        base: Some(cb),
                        index: None,
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) => {
                        if let Some(&SymNode::Var(vb)) = cached.func_nodes.get(cb as usize) {
                            if disp == 0 {
                                return bind_var(subst, caller_dag, caller_ctx, vb, caller_n);
                            }
                            if let Some(&SymNode::AddrVal {
                                base: Some(hb),
                                index: None,
                                scale: 1,
                                disp: hdisp,
                                mask: u64::MAX,
                            }) = caller_dag.nodes.get(caller_n as usize)
                            {
                                if hdisp == disp {
                                    return bind_var(subst, caller_dag, caller_ctx, vb, hb);
                                }
                            }
                        }
                        true
                    }
                    _ => true,
                }
            };

            // 1. Bind `ret_addr_node` (Var 0) and stack regions 0, 1, 2.
            if !match_node(
                &mut subst,
                caller_dag,
                caller_ctx,
                cached.ret_addr_node,
                ret_addr_const_node,
            ) {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            let sb_sub_off: u32 = c_off_ret - (cached_budget as u32);
            if cached_budget != pass1_budget {
                let caller_sb_sub_node = if sb_sub_off == 0 {
                    caller_stack_reg.base_node
                } else {
                    caller_dag.addr_offset(caller_stack_reg.base_node, sb_sub_off as u64)
                };
                cand_binds[0] = CalleeRegionBind {
                    caller_region_idx: s_hr,
                    const_sub_off: Some(sb_sub_off),
                    sub_off_node: None,
                    sub_base_add_node: caller_sb_sub_node,
                    base_eq_step: None,
                    sub_end_add_node: 0,
                    end_no_ovf_step: None,
                    end_bound_step: None,
                    sub_stride_slot: None,
                };
                let caller_rsp_off_n =
                    caller_dag.addr_offset(caller_stack_reg.base_node, c_off_ret as u64);
                let rsp_base_eq = if sb_sub_off == 0 {
                    None
                } else {
                    let mapped_rsp = caller_dag.addr_offset(caller_sb_sub_node, cached_budget);
                    match caller_ctx.prove_eq(caller_dag, caller_rsp_off_n, mapped_rsp) {
                        Some(s) => Some(s),
                        None => {
                            caller_ctx.rollback_to(caller_dag, s0, n0);
                            continue 'cand;
                        }
                    }
                };
                cand_binds[1].base_eq_step = rsp_base_eq;
                cand_binds[1].sub_base_add_node = caller_rsp_off_n;
                let caller_args_off_n =
                    caller_dag.addr_offset(caller_stack_reg.base_node, c_off_args as u64);
                let args_base_eq = if sb_sub_off == 0 {
                    None
                } else {
                    let mapped_args = caller_dag.addr_offset(caller_sb_sub_node, cached_budget + 8);
                    match caller_ctx.prove_eq(caller_dag, caller_args_off_n, mapped_args) {
                        Some(s) => Some(s),
                        None => {
                            caller_ctx.rollback_to(caller_dag, s0, n0);
                            continue 'cand;
                        }
                    }
                };
                cand_binds[2].base_eq_step = args_base_eq;
                cand_binds[2].sub_base_add_node = caller_args_off_n;
            }
            if !match_node(
                &mut subst,
                caller_dag,
                caller_ctx,
                cached.regions[0].base_node,
                cand_binds[0].sub_base_add_node,
            ) {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }

            // 2. Bind regions 3..K (bases + lengths, clamping constant `cached` lens if smaller).
            let mut regions_ok = true;
            for r in 3..k_regs {
                let cr = cached.regions[r];
                let pr = pass1_c_regions[r];
                let p1_base_caller = match pass1_c_dag.nodes.get(pr.base_node as usize).copied() {
                    Some(SymNode::Var(v)) => pass1_var_subst[v as usize],
                    Some(SymNode::Const(c)) => caller_dag.const_u64(c),
                    _ => {
                        regions_ok = false;
                        break;
                    }
                };
                let p1_len_caller = match pass1_c_dag.nodes.get(pr.len_node as usize).copied() {
                    Some(SymNode::Var(v)) => pass1_var_subst[v as usize],
                    Some(SymNode::Const(c)) => caller_dag.const_u64(c),
                    _ => {
                        regions_ok = false;
                        break;
                    }
                };
                if !match_node(
                    &mut subst,
                    caller_dag,
                    caller_ctx,
                    cr.base_node,
                    p1_base_caller,
                ) {
                    regions_ok = false;
                    break;
                }
                match cached.func_nodes.get(cr.len_node as usize).copied() {
                    Some(SymNode::Var(vl)) => {
                        if !bind_var(&mut subst, caller_dag, caller_ctx, vl, p1_len_caller) {
                            regions_ok = false;
                            break;
                        }
                    }
                    Some(SymNode::Const(cl)) => {
                        if caller_dag.const_of(p1_len_caller) != Some(cl) {
                            // Never widen a cached constant region past Pass-1's safe `p1_len_caller`
                            // (which stops before neighboring sibling stack arguments / buffers).
                            let cl_fits_p1 = if let Some(p1_cl) = caller_dag.const_of(p1_len_caller)
                            {
                                cl <= p1_cl
                            } else {
                                let cl_n = caller_dag.const_u64(cl);
                                caller_ctx
                                    .prove_ule(caller_dag, cl_n, p1_len_caller)
                                    .is_some()
                            };
                            if !cl_fits_p1 {
                                regions_ok = false;
                                break;
                            }
                            let h_reg = caller_regions[cand_binds[r].caller_region_idx as usize];
                            if cand_binds[r].sub_stride_slot.is_some() {
                                regions_ok = false;
                                break;
                            } else if let Some(c_off) = cand_binds[r].const_sub_off {
                                if let Some(hl) = caller_dag.const_of(h_reg.len_node) {
                                    if (c_off as u64).checked_add(cl).is_none_or(|e| e > hl) {
                                        regions_ok = false;
                                        break;
                                    }
                                    cand_binds[r].sub_off_node = None;
                                    cand_binds[r].sub_end_add_node = 0;
                                    cand_binds[r].end_no_ovf_step = None;
                                    cand_binds[r].end_bound_step = None;
                                } else {
                                    let cl_n = caller_dag.const_u64(cl);
                                    if c_off == 0 {
                                        let Some(bs) =
                                            caller_ctx.prove_ule(caller_dag, cl_n, h_reg.len_node)
                                        else {
                                            regions_ok = false;
                                            break;
                                        };
                                        cand_binds[r].sub_off_node = None;
                                        cand_binds[r].sub_end_add_node = 0;
                                        cand_binds[r].end_no_ovf_step = None;
                                        cand_binds[r].end_bound_step = Some(bs);
                                    } else {
                                        let off_n = caller_dag.const_u64(c_off as u64);
                                        let end_add =
                                            caller_dag.alu_val(Width::W64, AluOp::Add, off_n, cl_n);
                                        let Some(nos) = caller_ctx
                                            .prove_no_overflow_add(caller_dag, off_n, cl_n)
                                        else {
                                            regions_ok = false;
                                            break;
                                        };
                                        let Some(bs) = caller_ctx.prove_ule(
                                            caller_dag,
                                            end_add,
                                            h_reg.len_node,
                                        ) else {
                                            regions_ok = false;
                                            break;
                                        };
                                        cand_binds[r].sub_off_node = Some(off_n);
                                        cand_binds[r].sub_end_add_node = end_add;
                                        cand_binds[r].end_no_ovf_step = Some(nos);
                                        cand_binds[r].end_bound_step = Some(bs);
                                    }
                                }
                            } else if let Some(dyn_off) = cand_binds[r].sub_off_node {
                                let cl_n = caller_dag.const_u64(cl);
                                let end_add =
                                    caller_dag.alu_val(Width::W64, AluOp::Add, dyn_off, cl_n);
                                let Some(nos) =
                                    caller_ctx.prove_no_overflow_add(caller_dag, dyn_off, cl_n)
                                else {
                                    regions_ok = false;
                                    break;
                                };
                                let Some(bs) =
                                    caller_ctx.prove_ule(caller_dag, end_add, h_reg.len_node)
                                else {
                                    regions_ok = false;
                                    break;
                                };
                                cand_binds[r].sub_end_add_node = end_add;
                                cand_binds[r].end_no_ovf_step = Some(nos);
                                cand_binds[r].end_bound_step = Some(bs);
                            } else {
                                regions_ok = false;
                                break;
                            }
                        }
                    }
                    _ => {
                        regions_ok = false;
                        break;
                    }
                }
            }
            if !regions_ok {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }

            // 3. Match `cached.entry_core.regs` to bind register argument & preserved-reg vars.
            let mut regs_ok = true;
            for reg in 0..16usize {
                if reg == (REG_RSP as usize) {
                    continue;
                }
                let base = reg * 8;
                if let AbsByte::PubExpr {
                    node: cn,
                    byte_idx: 0,
                } = cached.entry_core.regs[base]
                {
                    let mut wb = 1usize;
                    while wb < 8
                        && cached.entry_core.regs[base + wb]
                            == (AbsByte::PubExpr {
                                node: cn,
                                byte_idx: wb as u8,
                            })
                    {
                        wb += 1;
                    }
                    let caller_rn = if wb == 8 {
                        raw_word_node_w64(caller_dag, &post_push_core.regs, reg as u8)
                    } else if let AbsByte::PubExpr {
                        node: hn,
                        byte_idx: 0,
                    } = post_push_core.regs[base]
                    {
                        if (1..wb).all(|k| {
                            post_push_core.regs[base + k]
                                == (AbsByte::PubExpr {
                                    node: hn,
                                    byte_idx: k as u8,
                                })
                        }) {
                            Some(hn)
                        } else {
                            let mut bytes = [AbsByte::Const(0); 8];
                            bytes[..wb].copy_from_slice(&post_push_core.regs[base..(base + wb)]);
                            raw_word_node_w64_from_word(caller_dag, AbsWord { bytes })
                        }
                    } else {
                        let mut bytes = [AbsByte::Const(0); 8];
                        bytes[..wb].copy_from_slice(&post_push_core.regs[base..(base + wb)]);
                        raw_word_node_w64_from_word(caller_dag, AbsWord { bytes }).or_else(|| {
                            raw_word_node_w64(caller_dag, &post_push_core.regs, reg as u8)
                        })
                    };
                    let Some(caller_rn) = caller_rn else {
                        regs_ok = false;
                        break;
                    };
                    if !match_node(&mut subst, caller_dag, caller_ctx, cn, caller_rn) {
                        regs_ok = false;
                        break;
                    }
                    if wb < 8 {
                        if let AbsByte::PubExpr {
                            node: cn_hi,
                            byte_idx,
                        } = cached.entry_core.regs[base + wb]
                        {
                            if byte_idx == (wb as u8)
                                && (wb..8).all(|k| {
                                    cached.entry_core.regs[base + k]
                                        == AbsByte::PubExpr {
                                            node: cn_hi,
                                            byte_idx: k as u8,
                                        }
                                })
                            {
                                let caller_hi_rn = if let AbsByte::PubExpr {
                                    node: hn_hi,
                                    byte_idx: h_bi,
                                } = post_push_core.regs[base + wb]
                                {
                                    if h_bi == (wb as u8)
                                        && (wb..8).all(|k| {
                                            post_push_core.regs[base + k]
                                                == AbsByte::PubExpr {
                                                    node: hn_hi,
                                                    byte_idx: k as u8,
                                                }
                                        })
                                    {
                                        Some(hn_hi)
                                    } else {
                                        None
                                    }
                                } else if (wb..8).all(|k| {
                                    matches!(post_push_core.regs[base + k], AbsByte::Const(_))
                                }) {
                                    let mut hi_val = 0u64;
                                    for k in wb..8 {
                                        if let AbsByte::Const(c) = post_push_core.regs[base + k] {
                                            hi_val |= (c as u64) << (8 * k);
                                        }
                                    }
                                    Some(caller_dag.const_u64(hi_val))
                                } else {
                                    None
                                };
                                let Some(caller_hi_rn) = caller_hi_rn else {
                                    regs_ok = false;
                                    break;
                                };
                                if !match_node(
                                    &mut subst,
                                    caller_dag,
                                    caller_ctx,
                                    cn_hi,
                                    caller_hi_rn,
                                ) {
                                    regs_ok = false;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if !regs_ok {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }

            // 4. Match `cached.entry_overrides` to bind stack-arg & struct-field vars.
            let mut ovs_ok = true;
            let mut oi = 0usize;
            while oi < cached.entry_overrides.len() {
                let cov = cached.entry_overrides[oi];
                if let AbsByte::PubExpr {
                    node: cn,
                    byte_idx: 0,
                } = cov.val
                {
                    let mut wb = 1usize;
                    while oi + wb < cached.entry_overrides.len() && wb < 8 {
                        let nxt = cached.entry_overrides[oi + wb];
                        if nxt.region_idx == cov.region_idx
                            && nxt.off == cov.off + (wb as u32)
                            && nxt.val
                                == (AbsByte::PubExpr {
                                    node: cn,
                                    byte_idx: wb as u8,
                                })
                        {
                            wb += 1;
                        } else {
                            break;
                        }
                    }
                    let bind = cand_binds[cov.region_idx as usize];
                    let c_off = bind.const_sub_off.unwrap();
                    let mut cbytes = [AbsByte::Const(0); 8];
                    for k in 0..wb {
                        cbytes[k] = post_push_ov_map
                            .get(&(bind.caller_region_idx, c_off + cov.off + (k as u32)))
                            .copied()
                            .unwrap_or(AbsByte::Secret);
                    }
                    let caller_wn = if let AbsByte::PubExpr {
                        node: hn,
                        byte_idx: 0,
                    } = cbytes[0]
                    {
                        if (1..wb).all(|k| {
                            cbytes[k]
                                == (AbsByte::PubExpr {
                                    node: hn,
                                    byte_idx: k as u8,
                                })
                        }) {
                            Some(hn)
                        } else {
                            raw_word_node_w64_from_word(caller_dag, AbsWord { bytes: cbytes })
                        }
                    } else {
                        raw_word_node_w64_from_word(caller_dag, AbsWord { bytes: cbytes })
                    };
                    let Some(caller_wn) = caller_wn else {
                        ovs_ok = false;
                        break;
                    };
                    if !match_node(&mut subst, caller_dag, caller_ctx, cn, caller_wn) {
                        ovs_ok = false;
                        break;
                    }
                    oi += wb;
                } else {
                    oi += 1;
                }
            }
            if !ovs_ok || subst.iter().any(|o| o.is_none()) {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            let var_subst_cand: Vec<u16> = subst.into_iter().map(|o| o.unwrap()).collect();

            // 5. Embed `cached` entry DAG, prove all preconditions, and verify entry regs/flags/ovs.
            let efn = cached.entry_func_node_len as usize;
            let Ok(node_map) =
                embed_nodes_into_dag(&cached.func_nodes, efn, &var_subst_cand, caller_dag)
            else {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            };
            if !check_node_embedding(
                &cached.func_nodes,
                efn,
                cached.num_func_vars,
                &caller_dag.nodes,
                caller_dag.num_vars,
                &var_subst_cand,
                &node_map,
            ) {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            let mut all_ok = true;
            'pre: for pass in 0..3 {
                for pc in &cached.preconditions {
                    let mc = map_constraint_exec(*pc, &node_map);
                    let is_sub_node = |nodes: &[SymNode], n: u16| {
                        matches!(
                            nodes.get(n as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                ..
                            })
                        )
                    };
                    let cls = match (*pc, mc) {
                        (Constraint::Ult { .. }, _) => 1u8,
                        (Constraint::Ule { a, b }, Constraint::Ule { a: ma, b: mb })
                            if is_sub_node(&cached.func_nodes, a)
                                || is_sub_node(&cached.func_nodes, b)
                                || is_sub_node(&caller_dag.nodes, ma)
                                || is_sub_node(&caller_dag.nodes, mb) =>
                        {
                            2u8
                        }
                        _ => 0u8,
                    };
                    if cls != pass {
                        continue;
                    }
                    let ok = prove_constraint_in_ctx(caller_dag, caller_ctx, mc)
                        .or_else(|| match mc {
                            Constraint::Ule { a, b } => {
                                caller_ctx.prove_ule_depth(caller_dag, a, b, 4).or_else(|| {
                                    if matches!(
                                        caller_dag.nodes.get(b as usize),
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            ..
                                        })
                                    ) {
                                        let (nb, eq_opt) = caller_ctx.normalize_node(caller_dag, b);
                                        caller_ctx.prove_ule_depth(caller_dag, a, b, 4).or_else(
                                            || {
                                                let eq_b_nb = eq_opt?;
                                                if nb == b {
                                                    return None;
                                                }
                                                let u_nb = caller_ctx
                                                    .prove_ule_depth(caller_dag, a, nb, 4)?;
                                                let _ = eq_b_nb;
                                                let eq_nb_b =
                                                    caller_ctx.prove_eq(caller_dag, nb, b)?;
                                                caller_ctx.try_emit(
                                                    caller_dag,
                                                    Constraint::Ule { a, b },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_nb,
                                                        eq_idx: eq_nb_b,
                                                    },
                                                )
                                            },
                                        )
                                    } else {
                                        None
                                    }
                                })
                            }
                            Constraint::Ult { a, b } => {
                                if let Some(ma) = caller_ctx.tight_const_max_of(caller_dag, a) {
                                    let ma_n = caller_dag.const_u64(ma);
                                    let _ = caller_ctx.prove_ule(caller_dag, a, ma_n);
                                }
                                caller_ctx.prove_ult(caller_dag, a, b)
                            }
                            _ => None,
                        })
                        .is_some();
                    if !ok {
                        all_ok = false;
                        break 'pre;
                    }
                }
            }
            if !all_ok {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            for ri in 0..128usize {
                let cb = cached.entry_core.regs[ri];
                if matches!(cb, AbsByte::Param(slot) if slot as usize == ri) {
                    continue;
                }
                if prove_abs_byte_embed_subsumes(
                    caller_dag,
                    caller_ctx,
                    cb,
                    &node_map,
                    post_push_core.regs[ri],
                )
                .is_err()
                {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            for (cfb, hfb) in [
                (cf.cf, hf.cf),
                (cf.pf, hf.pf),
                (cf.af, hf.af),
                (cf.zf, hf.zf),
                (cf.sf, hf.sf),
                (cf.of, hf.of),
                (cf.df, hf.df),
                (cf.if_flag, hf.if_flag),
            ] {
                if prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cfb, &node_map, hfb)
                    .is_err()
                {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                continue;
            }
            for cov in &cached.entry_overrides {
                let bind = cand_binds[cov.region_idx as usize];
                let c_off = bind.const_sub_off.unwrap();
                let caller_b = post_push_ov_map
                    .get(&(bind.caller_region_idx, c_off + cov.off))
                    .copied()
                    .unwrap_or(AbsByte::Secret);
                if prove_abs_byte_embed_subsumes(
                    caller_dag, caller_ctx, cov.val, &node_map, caller_b,
                )
                .is_err()
                {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                return Some((var_subst_cand, cand_binds, cand_idx));
            }
            caller_ctx.rollback_to(caller_dag, s0, n0);
        }
        None
    }
}
